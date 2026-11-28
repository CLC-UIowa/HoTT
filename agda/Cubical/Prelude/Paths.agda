{-# OPTIONS --allow-unsolved-metas #-} 
module Prelude.Paths where 

open import Prelude.Base public 
open GVars 

--------------------------------------------------------------------------------
-- Cubical Agda
-- 
-- We will be using the standard cubical agda library. 
--   - https://github.com/agda/cubical
--   - https://agda.readthedocs.io/en/latest/language/cubical.html

open import Cubical.Foundations.Prelude 
  renaming (I to 𝕀 ; i0 to i₀ ; i1 to i₁ ; _∙_ to _○_)
  hiding (fst ; snd) public
open import Cubical.Foundations.Univalence public 
open import Cubical.Foundations.Equiv public 
open import Cubical.Foundations.Isomorphism public 
open import Cubical.Foundations.GroupoidLaws public

{- -----------------------------------------------------------------------------
# Definitions and notation from Rijke 

Some definitions we have grown accustomed to are not in the Cubical library,
and so will have to be redefined with respect to path equality.

----------------------------------------------------------------------------- -}
-- ap and transport, other notations

module _ where 
  private 
    variable
      x y z w : A

  -- infixr 30 _⁻¹
  -- _⁻¹ : x ≡ y → y ≡ x
  -- _⁻¹ = sym 

  -- infixr 29 _○_
  -- _○_ : x ≡ y → y ≡ z → x ≡ z 
  -- (p ○ q) = refl ∙∙ p ∙∙ q

  ap : {B : A → Set ℓ} (f : (a : A) → B a) (p : x ≡ y) →
       PathP (λ i → B (p i)) (f x) (f y)
  ap = cong 

  -- Left whiskering
  infixl 25 _⋆ₗ_
  _⋆ₗ_ : {p₁ p₂ : x ≡ y} (H : p₁ ≡ p₂) (q : y ≡ z) → 
         p₁ ○ q ≡ p₂ ○ q
  H ⋆ₗ q = ap (_○ q) H 

  -- Right whiskering
  -- infixl 25 _·ᵣ_
  _⋆ᵣ_ : (p : x ≡ y) {q₁ q₂ : y ≡ z} (H : q₁ ≡ q₂) → 
         p ○ q₁ ≡ p ○ q₂
  p ⋆ᵣ H = ap (p ○_) H

  tr : (P : A → Set ℓ) → x ≡ y → P x → P y
  tr P e = transp (λ i → P (e i)) i₀ 
 
  -- transports 
  -- syntactic sugar for transports (\tb2)
  infixr 5 _▸_ 
  _▸_ : A ≡ B → A → B
  p ▸ x = tr _ p x 

  coerce : A ≡ B → A → B 
  coerce = _▸_

  -- Transport with explicit motive 
  infixr 5 _⟨_⟩▸_
  _⟨_⟩▸_ :  ∀ (P : A → Set ℓ) → x ≡ y → P x → P y
  _⟨_⟩▸_ = tr

--------------------------------------------------------------------------------
-- Homotopies 

infixr 5 _∼_
_∼_ : ∀ {A : Set ℓ₁} {B : A → Set ℓ₂} → ((x : A) → B x) → ((x : A) → B x) → Set _
_∼_ {A = A} f g = (x : A) → f x ≡ g x

--------------------------------------------------------------------------------
-- Decidability 

-- squashing 
∣_∣  : Dec A → Set
∣ yes _ ∣ = ⊤ 
∣ no  _ ∣ = ⊥


module HedbergProof {ℓ} {A : Type ℓ} (_≡?_ : (a b : A) → Dec (a ≡ b)) where

  -- We can canonicalize any path p to instead the path
  -- produced by the decision procedure.
  collapse : {x y : A} → x ≡ y → x ≡ y
  collapse {x = x} {y = y} p with x ≡? y
  ... | yes p = p 
  ... | no ¬p = ⊥-elim (¬p p) 

  -- Naturally, this function is a constant... We map 
  -- both p and q to instead the decision procedure's path.
  collapse-const : {x y : A} (p q : x ≡ y) → 
                   collapse p ≡ collapse q
  collapse-const {x = x} {y} p q with x ≡? y
  ... | yes e = refl 
  ... | no ¬e = ⊥-elim (¬e p) 
                
  -- Hedberg's theorem states that every path p
  -- can be described as a composition of collapsed paths.
  Hedberg : {x y : A} (p : x ≡ y) →
              p ≡ collapse refl ⁻¹ ○ collapse p
  Hedberg {x = x} {y} = J 
      (λ z e → e ≡ collapse refl ⁻¹ ○ collapse e) 
      (lCancel (collapse refl) ⁻¹) 

  -- It follows from Hedberg that decidable equality ("Discreet" types)
  -- implies Set-hood.
  Discrete⇒isSet : isSet A 
  Discrete⇒isSet x y p q = 
    p 
      ≡⟨ Hedberg p ⟩ 
    collapse refl ⁻¹ ○ collapse p 
      ≡⟨ collapse refl ⁻¹ ⋆ᵣ collapse-const p q ⟩ 
    collapse refl ⁻¹ ○ collapse q 
      ≡⟨ Hedberg q ⁻¹ ⟩ 
    q ∎ 
open HedbergProof public
      