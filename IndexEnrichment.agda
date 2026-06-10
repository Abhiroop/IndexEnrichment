module IndexEnrichment where

open import Data.Product
open import Data.Sum
open import Function
open import Relation.Binary.PropositionalEquality
open import Data.List using (List; []; _∷_)
open import Data.Unit using (⊤; tt)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (ℤ; _+_; +_)
open import Data.Bool using (Bool; false)

-- Indexed container: a universe representing any I-indexed inductive type
-- by its constructors (Shapes) and recursive positions (Positions)
record ICont (I : Set) : Set₁ where
  field
    Shapes    : I → Set
    Positions : (i : I) → Shapes i → I → Set

{-

Given a constructor that lives at index i, and another index j,
how many recursive children does that constructor have at index j?

SEQ takes s to s' and s' to s'' and gives s to s''
s' is the intermediated state

Positions ([] , INT ∷ INT ∷ []) (inj₂ (inj₂ (inj₂ (INT ∷ [] , tt)))) j =
    (j ≡ ([] , INT ∷ []))           -- first child lives here
  ⊎ (j ≡ (INT ∷ [] , INT ∷ INT ∷ []))  -- second child lives here


-}

-- Interpretation: the extension of an indexed container
⟦_⟧ : ∀ {I} → ICont I → (I → Set) → I → Set
⟦ C ⟧ X i = Σ (ICont.Shapes C i) (λ s → ∀ j → ICont.Positions C i s j → X j)


record Enrichment {I : Set} (C : ICont I) (J : I → Set) : Set₁ where
  field
    -- For each shape at index i, what is the enriched shape at (i, j)?
    enrichShape : ∀ {i} → J i → ICont.Shapes C i → Set
    -- For each enriched shape, what j do the children get?
    childLabel  : ∀ {i} {ji : J i} {s : ICont.Shapes C i}
                → enrichShape ji s
                → ∀ k → ICont.Positions C i s k → J k

data μ {I : Set} (C : ICont I) : I → Set where
  inn : ∀ {i} → ⟦ C ⟧ (μ C) i → μ C i

map-positions : {I : Set} (C : ICont I) {X Y : I → Set}
              → (∀ {i} → X i → Y i)
              → ∀ {i} → ⟦ C ⟧ X i → ⟦ C ⟧ Y i
map-positions C f (s , pos) = s , λ j p → f (pos j p)



cata : {I : Set} (C : ICont I) (X : I → Set)
     → (∀ {i} → ⟦ C ⟧ X i → X i)
     → ∀ {i} → μ C i → X i
cata C X alg (inn (s , pos)) =
  alg (s , λ j p → cata C X alg (pos j p))

enrich : {I : Set} (C : ICont I) (J : I → Set)
       → Enrichment C J → ICont (Σ I J)
enrich C J E = record
  { Shapes    = λ { (i , ji) →
      Σ (ICont.Shapes C i) (Enrichment.enrichShape E ji) }
  ; Positions = λ { (i , ji) (s , es) (k , jk) →
      Σ (ICont.Positions C i s k)
        (λ p → Enrichment.childLabel E es k p ≡ jk) }
  }

-- Strip the enrichment: recursively discard certificates and evidence
-- the resulting term is a valid term of the original type
forget : {I : Set} {C : ICont I} {J : I → Set}
       → (E : Enrichment C J)
       → ∀ {i} {ji : J i}
       → μ (enrich C J E) (i , ji) → μ C i
forget {C = C} E (inn ((s , es) , f)) =
  inn (s , λ k p → forget E (f (k , Enrichment.childLabel E es k p)
                               (p , refl)))


-- The proof obligation: the user must show that
-- certificate ji actually implies property P
-- this is where the noninterference argument lives for IFC
-- our framework does not prove this; it only isolates it
record Certification {I : Set} (C : ICont I) (J : I → Set)
                     (E : Enrichment C J)
                     (P : ∀ i → μ C i → Set) : Set where
  field
       -- The certificate J i actually witnesses P
       certificate : ∀ {i} (ji : J i) (t' : μ (enrich C J E) (i , ji))
                   → P i (forget E t')

{-
Example of property
P : ∀ i → μ C i → Set

P (s, s') t = ∀ (stack₁ stack₂ : Stack s)
            → publicEq stack₁ stack₂
            → publicEq (eval t stack₁) (eval t stack₂)

-}


IndexEnrichmentTheorem :
  {I : Set}
  (C : ICont I)           -- the original data type
  (J : I → Set)           -- enriched with certificate family J
  (E : Enrichment C J)    -- the enriched data type
  (P : ∀ i → μ C i → Set) -- a safety property
  → Certification C J E P -- a proof obligation on the user
  → ∀ {i} (ji : J i) (t' : μ (enrich C J E) (i , ji)) -- t' is the richer well-typed term
  → Σ (μ C i) (P i)
IndexEnrichmentTheorem C J E P cert ji t' =
  forget E t' , Certification.certificate cert ji t'

{-

Given a GADT indexed by I enforcing property P_1, and a second property P_2
that can be expressed as a certificate family J propagating through
constructors in the same way I does — then enriching the index from I to
Σ I J gives a new GADT where every inhabitant simultaneously witnesses P_1
and P_2, with the proof obligation reduced to a per-constructor local
argument — the global property follows automatically by induction on the term structure.

-}




------------------------------------------------------
--                 INSTANTIATION                    --
------------------------------------------------------

data StackTy : Set where
  INT  : StackTy
  BOOL : StackTy

StackShape : Set
StackShape = List StackTy

Shapes : StackShape × StackShape → Set
Shapes (pre , post)
  =   (Σ StackShape (λ s → pre ≡ s × post ≡ INT  ∷ s))  -- PUSH_INT
  ⊎   (Σ StackShape (λ s → pre ≡ s × post ≡ BOOL ∷ s))  -- PUSH_BOOL
  ⊎   (Σ StackShape (λ s → pre ≡ INT ∷ INT ∷ s × post ≡ INT ∷ s))  -- ADD
  ⊎   (Σ StackShape (λ s' → ⊤))                          -- SEQ, storing intermediate s'

Positions : (i : StackShape × StackShape) → Shapes i → StackShape × StackShape → Set
Positions (pre , post) (inj₁ _) j = ⊥
Positions (pre , post) (inj₂ (inj₁ _)) j = ⊥
Positions (pre , post) (inj₂ (inj₂ (inj₁ _))) j = ⊥
Positions (pre , post) (inj₂ (inj₂ (inj₂ (s' , tt)))) j =
    (j ≡ (pre , s'))
  ⊎ (j ≡ (s' , post))

StackMachine : ICont (StackShape × StackShape)
StackMachine = record
  { Shapes    = Shapes
  ; Positions = Positions
  }

push42 : μ StackMachine ([] , INT ∷ [])
push42 = inn (inj₁ ([] , refl , refl) , λ j p → ⊥-elim p)

add : μ StackMachine (INT ∷ INT ∷ [] , INT ∷ [])
add = inn (inj₂ (inj₂ (inj₁ ([] , refl , refl))) , λ j p → ⊥-elim p)

twoPushes : μ StackMachine ([] , INT ∷ INT ∷ [])
twoPushes = inn (inj₂ (inj₂ (inj₂ (INT ∷ [] , tt))) , λ j p → case p of λ
  { (inj₁ refl) → push42
  ; (inj₂ refl) → inn (inj₁ (INT ∷ [] , refl , refl) , λ j p → ⊥-elim p)
  })

data Val : StackTy → Set where
  VInt  : ℤ → Val INT
  VBool : Bool → Val BOOL

Stack : StackShape → Set
Stack []       = ⊤
Stack (t ∷ ts) = Val t × Stack ts

evalAlg : ∀ {i} → ⟦ StackMachine ⟧ (λ i → Stack (proj₁ i) → Stack (proj₂ i)) i
  → Stack (proj₁ i) → Stack (proj₂ i)
evalAlg (inj₁ (s , refl , refl) , _) stack =
  VInt (+ 0) , stack
evalAlg (inj₂ (inj₁ (s , refl , refl)) , _) stack =
  VBool false , stack
evalAlg (inj₂ (inj₂ (inj₁ (s , refl , refl))) , _) (VInt a , VInt b , rest) =
  VInt (a + b) , rest
evalAlg (inj₂ (inj₂ (inj₂ (s' , tt))) , children) stack =
  let first  = children (_ , s') (inj₁ refl)
      second = children (s' , _) (inj₂ refl)
  in second (first stack)

eval : ∀ {pre post} → μ StackMachine (pre , post) → Stack pre → Stack post
eval = cata StackMachine (λ i → Stack (proj₁ i) → Stack (proj₂ i)) evalAlg


-- Enrichment with security levels

data SecLevel : Set where
  LOW  : SecLevel
  HIGH : SecLevel

_≤_ : SecLevel → SecLevel → Set
LOW  ≤ _    = ⊤
HIGH ≤ LOW  = ⊥
HIGH ≤ HIGH = ⊤

enrichShape : ∀ {i} → (SecLevel × SecLevel) → Shapes i → Set
enrichShape (pc-in , pc-out) (inj₁ _)                    = pc-in ≡ pc-out  -- PUSH_INT
enrichShape (pc-in , pc-out) (inj₂ (inj₁ _))             = pc-in ≡ pc-out  -- PUSH_BOOL
enrichShape (pc-in , pc-out) (inj₂ (inj₂ (inj₁ _)))     = pc-in ≡ pc-out  -- ADD
enrichShape (pc-in , pc-out) (inj₂ (inj₂ (inj₂ _)))     = Σ SecLevel (λ _ → ⊤)  -- SEQ


childLabel : ∀ {i} {ji : SecLevel × SecLevel} {s : Shapes i}
           → enrichShape ji s
           → ∀ k → Positions i s k → SecLevel × SecLevel
childLabel {s = inj₁ _}                    _           k p = ⊥-elim p
childLabel {s = inj₂ (inj₁ _)}             _           k p = ⊥-elim p
childLabel {s = inj₂ (inj₂ (inj₁ _))}     _           k p = ⊥-elim p
childLabel {ji = pc-in , pc-out} {s = inj₂ (inj₂ (inj₂ _))} (pc-mid , tt) k (inj₁ refl) =
  pc-in , pc-mid
childLabel {ji = pc-in , pc-out} {s = inj₂ (inj₂ (inj₂ _))} (pc-mid , tt) k (inj₂ refl) =
  pc-mid , pc-out

IFCEnrichment : Enrichment StackMachine (λ _ → SecLevel × SecLevel)
IFCEnrichment = record
  { enrichShape = enrichShape
  ; childLabel  = childLabel
  }

SecStackMachine : ICont (Σ (StackShape × StackShape) (λ _ → SecLevel × SecLevel))
SecStackMachine = enrich StackMachine (λ _ → SecLevel × SecLevel) IFCEnrichment

securePush : μ SecStackMachine (([] , INT ∷ []) , LOW , LOW)
securePush = inn ((inj₁ ([] , refl , refl) , refl) , λ j p → ⊥-elim (proj₁ p))

-- the hole represents an impossible term where LOW ≡ HIGH
-- badPush : μ SecStackMachine (([] , INT ∷ []) , LOW , HIGH)
-- badPush = inn ((inj₁ ([] , refl , refl) , {!!}) , λ j p → ⊥-elim (proj₁ p))

valEq : ∀ {t} → SecLevel → Val t → Val t → Set
valEq LOW  v₁ v₂ = v₁ ≡ v₂
valEq HIGH v₁ v₂ = ⊤

SecStackShape : Set
SecStackShape = List (StackTy × SecLevel)

stackEq : ∀ {s} → SecLevel → Stack s → Stack s → Set
stackEq {[]}    pc tt          tt          = ⊤
stackEq {_ ∷ _} pc (v₁ , s₁) (v₂ , s₂)  = valEq pc v₁ v₂ × stackEq pc s₁ s₂

NI : (i : StackShape × StackShape) → μ StackMachine i → Set
NI (pre , post) t =
  ∀ (stack₁ stack₂ : Stack pre)
  → stackEq LOW stack₁ stack₂
  → stackEq LOW (eval t stack₁) (eval t stack₂)

niLemma : ∀ {pre post} {pc-in pc-out : SecLevel}
        → (t' : μ SecStackMachine ((pre , post) , pc-in , pc-out))
        → NI (pre , post) (forget IFCEnrichment t')
niLemma (inn ((inj₁ (s , refl , refl) , refl) , _)) stack₁ stack₂ eq = refl , eq
niLemma (inn ((inj₂ (inj₁ (s , refl , refl)) , refl) , _)) stack₁ stack₂ eq = refl , eq
niLemma (inn ((inj₂ (inj₂ (inj₁ (s , refl , refl))) , refl) , _))
        (VInt a , VInt b , rest₁) (VInt a' , VInt b' , rest₂)
        (refl , refl , eq) = refl , eq
niLemma {pre} {post} {pc-in} {pc-out}
        (inn ((inj₂ (inj₂ (inj₂ (s' , tt))) , (pc-mid , tt)) , children))
        stack₁ stack₂ eq =
        let firstChild  = children ((pre , s') , pc-in , pc-mid) (inj₁ refl , refl)
            secondChild = children ((s' , post) , pc-mid , pc-out) (inj₂ refl , refl)
            ih₁ = niLemma firstChild
            ih₂ = niLemma secondChild
            midEq = ih₁ stack₁ stack₂ eq
        in ih₂ (eval (forget IFCEnrichment firstChild) stack₁)
                 (eval (forget IFCEnrichment firstChild) stack₂)
               midEq

IFCCertification : Certification StackMachine (λ _ → SecLevel × SecLevel) IFCEnrichment (λ i t → NI i t)
IFCCertification = record
  { certificate = λ { (pc-in , pc-out) t' → niLemma t' } }

StackMachineTheorem : ∀ {pre post} (pc-in pc-out : SecLevel)
  → μ SecStackMachine ((pre , post) , pc-in , pc-out)
  → Σ (μ StackMachine (pre , post)) (NI (pre , post))
StackMachineTheorem pc-in pc-out t' =
  IndexEnrichmentTheorem
    StackMachine
    (λ _ → SecLevel × SecLevel)
    IFCEnrichment
    (λ i t → NI i t)
    IFCCertification
    (pc-in , pc-out)
    t'





-- ADEQUACY

data Instruction : StackShape → StackShape → Set where
  PUSH-INT  : ∀ {s} → Instruction s (INT ∷ s)
  PUSH-BOOL : ∀ {s} → Instruction s (BOOL ∷ s)
  ADD       : ∀ {s} → Instruction (INT ∷ INT ∷ s) (INT ∷ s)
  SEQ       : ∀ {s s' s''} → Instruction s s' → Instruction s' s'' → Instruction s s''

to : ∀ {pre post} → Instruction pre post → μ StackMachine (pre , post)
to PUSH-INT        = inn (inj₁ (_ , refl , refl) , λ j p → ⊥-elim p)
to PUSH-BOOL       = inn (inj₂ (inj₁ (_ , refl , refl)) , λ j p → ⊥-elim p)
to ADD             = inn (inj₂ (inj₂ (inj₁ (_ , refl , refl))) , λ j p → ⊥-elim p)
to (SEQ {s' = s'} t₁ t₂) = inn (inj₂ (inj₂ (inj₂ (s' , tt))) , λ j p → case p of λ
  { (inj₁ refl) → to t₁
  ; (inj₂ refl) → to t₂
  })

from : ∀ {pre post} → μ StackMachine (pre , post) → Instruction pre post
from (inn (inj₁ (_ , refl , refl) , _))                     = PUSH-INT
from (inn (inj₂ (inj₁ (_ , refl , refl)) , _))              = PUSH-BOOL
from (inn (inj₂ (inj₂ (inj₁ (_ , refl , refl))) , _))       = ADD
from (inn (inj₂ (inj₂ (inj₂ (s' , tt))) , children))        =
  SEQ (from (children (_ , s') (inj₁ refl)))
      (from (children (s' , _) (inj₂ refl)))

from-to : ∀ {pre post} (t : Instruction pre post) → from (to t) ≡ t
from-to PUSH-INT  = refl
from-to PUSH-BOOL = refl
from-to ADD       = refl
from-to (SEQ t₁ t₂) = cong₂ SEQ (from-to t₁) (from-to t₂)

postulate funext : ∀ {A : Set} {B : A → Set} {f g : (x : A) → B x} → (∀ x → f x ≡ g x) → f ≡ g

to-from : ∀ {pre post} (t : μ StackMachine (pre , post)) → to (from t) ≡ t
to-from (inn (inj₁ (_ , refl , refl) , children)) =
  cong (λ f → inn (inj₁ (_ , refl , refl) , f))
       (funext λ j → funext λ p → ⊥-elim p)
to-from (inn (inj₂ (inj₁ (_ , refl , refl)) , children)) =
  cong (λ f → inn (inj₂ (inj₁ (_ , refl , refl)) , f))
       (funext λ j → funext λ p → ⊥-elim p)
to-from (inn (inj₂ (inj₂ (inj₁ (_ , refl , refl))) , children)) =
  cong (λ f → inn (inj₂ (inj₂ (inj₁ (_ , refl , refl))) , f))
       (funext λ j → funext λ p → ⊥-elim p)
to-from (inn (inj₂ (inj₂ (inj₂ (s' , tt))) , children)) =
  cong (λ f → inn (inj₂ (inj₂ (inj₂ (s' , tt))) , f))
       (funext λ { (pre , s'') → funext λ
         { (inj₁ refl) → to-from (children (pre , s') (inj₁ refl))
         ; (inj₂ refl) → to-from (children (s' , s'') (inj₂ refl))
         }})

record _≅_ {I : Set} (A B : I → Set) : Set where
  field
    forth    : ∀ {i} → A i → B i
    back     : ∀ {i} → B i → A i
    back-forth : ∀ {i} (t : A i) → back (forth t) ≡ t
    forth-back : ∀ {i} (t : B i) → forth (back t) ≡ t

Instruction≅StackMachine : (λ i → Instruction (proj₁ i) (proj₂ i)) ≅ μ StackMachine
Instruction≅StackMachine = record
  { forth      = to
  ; back       = from
  ; back-forth = from-to
  ; forth-back = to-from
  }
