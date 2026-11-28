module Prelude.Base where

open import Agda.Primitive public

-- Data
open import Cubical.Data.Maybe using (Maybe ; just ; nothing)
open import Cubical.Data.Bool using 
  (true ; false ; Bool ; not) public
open import Cubical.Data.Sigma
  using (Σ ; Σ-syntax ; _,_ ; _×_ ; fst ; snd) public 
    -- using ( Σ ; Σ-syntax ; _,_ ; <_,_> ; curry ; uncurry ; map₂ ; assocˡ ; assocʳ) public
-- open import Cubical.Data.Product.Properties using (Σ-≡,≡→≡) public
open import Cubical.Data.Sum
    renaming (inl to left ; inr to right)
    using (_⊎_) public
open import Cubical.Data.Unit 
  renaming (Unit to ⊤ ; Unit* to ⊤⋆) 
  using (tt) public
open import Cubical.Data.Empty using (⊥ ; elim) public 
-- open import Cubical.Data.Unit.Polymorphic renaming (⊤ to ⊤ₚ ; tt to ttₚ) hiding (_≟_) public
-- open import Cubical.Data.Empty.Polymorphic renaming (⊥ to ⊥ₚ ; ⊥-elim to ⊥ₚ-elim) public
open import Cubical.Data.Fin
  using (Fin)
  renaming (fromℕ≤ to fromℕ) public
open import Cubical.Data.Nat 
  using (ℕ ; suc ; zero ; znots ; snotz ; sucn≠n ; injSuc) renaming (discreteℕ to _≡ℕ?_) public
open import Data.String using (String)

-- Relation 
open import Cubical.Relation.Nullary public   

-- Function 
open import Function hiding (_↔_ ; _↪_ ; Surjective ; _⇔_) public

-----------------------------------------------------------------------------
module GVars where 
  variable
    ℓ ℓ₁ ℓ₂ ℓ₃ : Level
    A B C : Set ℓ

-----------------------------------------------------------------------------
-- I like this def better 

  ⊥-elim : ⊥ → A
  ⊥-elim {A = A} = elim {A = const A}

-----------------------------------------------------------------------------
-- Rewriting  

open import Agda.Builtin.Equality.Rewrite public 

-----------------------------------------------------------------------------
-- set comprehensions

comprehension-syntax₁ : ∀ {ℓ₁ ℓ₂} → {A : Set ℓ₁} (P : A → Set ℓ₂) → Set _ 
comprehension-syntax₁ {A = A} P = Σ A P  

syntax comprehension-syntax₁ (λ x → P) = ⟨ x ∣ P ⟩

comprehension-syntax₂ : ∀ {ℓ₁ ℓ₂} → (A : Set ℓ₁) (P : A → Set ℓ₂) → Set _ 
comprehension-syntax₂ = Σ 

syntax comprehension-syntax₂ A (λ x → P) = ⟨ x ∈ A ∣ P ⟩


-----------------------------------------------------------------------------
-- Bi-implication
-- (the std. library defines _↔_ instead as isomorphism.)

record _↔_ {ℓ₁} {ℓ₂} (A : Set ℓ₁) (B : Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor _,_
  field
    to : A → B
    from : B → A

sym-↔ : {ℓ₁ : Level} {ℓ₂ : Level} → {A : Set ℓ₁} {B : Set ℓ₂} → (A ↔ B) → (B ↔ A)
sym-↔ ( to , from ) = from , to
