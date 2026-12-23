/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Left actions on preadditive categories

Let a monoidal category `C` act on the left on a preadditive category `D`, with each action
functor `actionLeft D c : d ↦ c ⊙ₗ d` additive (resp. `R`-linear). This file records that
`c ⊴ₗ -` then commutes with sums, negatives and scalar multiples of morphisms, as `simp` lemmas
in the action notation; natural-number and integer multiples are the scalar multiples for the
canonical `ℕ`- and `ℤ`-linear structures.

As a consequence, for lax left-linear functors `F₁ F₂ : D ⥤ D'` into a preadditive category `D'`
on which `C` acts additively (resp. `R`-linearly), the left-linear (equivariant) natural
transformations `τ : F₁ ⟶ F₂`, those with `μₗ F₁ c d ≫ τ.app (c ⊙ₗ d) = c ⊴ₗ τ.app d ≫ μₗ F₂ c d`,
are closed under the additive (resp. `R`-linear) operations of the functor category. This is what
makes categories of module functors preadditive and linear.

## Main declarations

* `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionHomRight_add`,
  `actionHomRight_smul` and their relatives;
* the instances `CategoryTheory.NatTrans.IsLeftLinear.add`, `IsLeftLinear.zero`,
  `IsLeftLinear.neg`, `IsLeftLinear.sub`, `IsLeftLinear.nsmul`, `IsLeftLinear.zsmul` and
  `IsLeftLinear.smul`.
-/

public section

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [Preadditive D] [MonoidalLeftAction C D]

section Additive

variable [∀ c : C, (actionLeft D c).Additive] (c : C) {x y : D}

@[simp]
theorem actionHomRight_zero : c ⊴ₗ (0 : x ⟶ y) = 0 :=
  (actionLeft D c).map_zero x y

@[simp]
theorem actionHomRight_add (f g : x ⟶ y) : c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g :=
  (actionLeft D c).map_add

@[simp]
theorem actionHomRight_neg (f : x ⟶ y) : c ⊴ₗ (-f) = -(c ⊴ₗ f) :=
  (actionLeft D c).map_neg

@[simp]
theorem actionHomRight_sub (f g : x ⟶ y) : c ⊴ₗ (f - g) = c ⊴ₗ f - c ⊴ₗ g :=
  (actionLeft D c).map_sub

@[simp]
theorem actionHomRight_sum {ι : Type*} (s : Finset ι) (f : ι → (x ⟶ y)) :
    c ⊴ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, c ⊴ₗ f i :=
  (actionLeft D c).map_sum f s

end Additive

@[simp]
theorem actionHomRight_smul {R : Type*} [Semiring R] [Linear R D] (c : C)
    [(actionLeft D c).Linear R] {x y : D} (r : R) (f : x ⟶ y) :
    c ⊴ₗ (r • f) = r • c ⊴ₗ f :=
  (actionLeft D c).map_smul r f

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.NatTrans.IsLeftLinear

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [Preadditive D'] [MonoidalLeftAction C D']
  {F₁ F₂ : D ⥤ D'} [F₁.LaxLeftLinear C] [F₂.LaxLeftLinear C]

section Additive

variable [∀ c : C, (actionLeft D' c).Additive]

/-- The zero natural transformation is left-linear. -/
instance zero : IsLeftLinear (0 : F₁ ⟶ F₂) C where
  μₗ_comp_app c d := by simp

/-- A sum of left-linear natural transformations is left-linear. -/
instance add (τ σ : F₁ ⟶ F₂) [IsLeftLinear τ C] [IsLeftLinear σ C] :
    IsLeftLinear (τ + σ) C where
  μₗ_comp_app c d := by simp

/-- The negative of a left-linear natural transformation is left-linear. -/
instance neg (τ : F₁ ⟶ F₂) [IsLeftLinear τ C] : IsLeftLinear (-τ) C where
  μₗ_comp_app c d := by simp

/-- A difference of left-linear natural transformations is left-linear. -/
instance sub (τ σ : F₁ ⟶ F₂) [IsLeftLinear τ C] [IsLeftLinear σ C] :
    IsLeftLinear (τ - σ) C where
  μₗ_comp_app c d := by simp

/-- A natural-number multiple of a left-linear natural transformation is left-linear. -/
instance nsmul (n : ℕ) (τ : F₁ ⟶ F₂) [IsLeftLinear τ C] : IsLeftLinear (n • τ) C where
  μₗ_comp_app c d := by simp

/-- An integer multiple of a left-linear natural transformation is left-linear. -/
instance zsmul (n : ℤ) (τ : F₁ ⟶ F₂) [IsLeftLinear τ C] : IsLeftLinear (n • τ) C where
  μₗ_comp_app c d := by simp

end Additive

/-- A scalar multiple of a left-linear natural transformation is left-linear. -/
instance smul {R : Type*} [Semiring R] [Linear R D'] [∀ c : C, (actionLeft D' c).Linear R]
    (r : R) (τ : F₁ ⟶ F₂) [IsLeftLinear τ C] : IsLeftLinear (r • τ) C where
  μₗ_comp_app c d := by simp

end CategoryTheory.NatTrans.IsLeftLinear
