/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Dagger.QSystem.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The Q-system of a dual pair

Let `X` and `Y` be dual objects of a dagger monoidal category, with coevaluation
`coev : 𝟙_ C ⟶ X ⊗ Y` and evaluation `ev : Y ⊗ X ⟶ 𝟙_ C`. The monoid object `X ⊗ Y`, with unit
`coev` and multiplication `1 ⊗ ev ⊗ 1`, is always a dagger Frobenius object, and it is a Q-system
when `ev ev† = 1`. If `ev ev†` is a scalar `r` then so is `m m†`, and the rescalings of
`TauCeti.CategoryTheory.Dagger.QSystem.Rescale` apply. In the notation of
the conjugate equations, where `Y` is the conjugate of `X`, this is the Q-system of `X` tensored with
its conjugate.

## Main declarations

* `CategoryTheory.ExactPairing.daggerFrobeniusObj_monObj`: `X ⊗ Y` is a dagger Frobenius object.
* `CategoryTheory.ExactPairing.isQSystem_monObj`: it is a Q-system when `ev ev† = 1`.
* `CategoryTheory.ExactPairing.dagger_monObj_mul_comp_monObj_mul_of_eq_smul`: `m m† = r` when
  `ev ev† = r`.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1, the example after Definition 3.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {X Y : C} (P : ExactPairing X Y)

/-- The dagger of the multiplication of the monoid object of an exact pairing creates a pair of
inner factors with the dagger of the evaluation. -/
theorem dagger_monObj_mul : dagger P.monObj.mul =
    X ◁ ((λ_ Y).inv ≫ dagger (ε_ X Y) ▷ Y ≫ (α_ Y X Y).hom) ≫ (α_ X Y (X ⊗ Y)).inv := by
  simp [monObj_mul]

/-- The composite `m m†` for the monoid object `X ⊗ Y` of an exact pairing is `1 ⊗ ev ev† ⊗ 1`. -/
theorem dagger_monObj_mul_comp_monObj_mul : dagger P.monObj.mul ≫ P.monObj.mul =
    X ◁ ((λ_ Y).inv ≫ (dagger (ε_ X Y) ≫ ε_ X Y) ▷ Y ≫ (λ_ Y).hom) := by
  rw [dagger_monObj_mul, monObj_mul]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- The monoid object `X ⊗ Y` of an exact pairing in a dagger monoidal category is a dagger
Frobenius object. -/
theorem daggerFrobeniusObj_monObj : @DaggerFrobeniusObj _ _ _ _ (X ⊗ Y) P.monObj := by
  refine @DaggerFrobeniusObj.mk _ _ _ _ (X ⊗ Y) P.monObj ?_
  rw [dagger_monObj_mul, monObj_mul]
  generalize dagger (ε_ X Y) = e
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ 𝟙_ C ≫ 𝟙_ C ◁ e) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- If `ev ev† = 1`, the monoid object `X ⊗ Y` of an exact pairing in a dagger monoidal category is
a Q-system. -/
theorem isQSystem_monObj (h : dagger (ε_ X Y) ≫ ε_ X Y = 𝟙 (𝟙_ C)) :
    @IsQSystem _ _ _ _ (X ⊗ Y) P.monObj := by
  refine @IsQSystem.mk _ _ _ _ (X ⊗ Y) P.monObj P.daggerFrobeniusObj_monObj ?_
  rw [dagger_monObj_mul_comp_monObj_mul, h]
  simp

/-- If `ev ev†` is the scalar `r`, then `m m†` is the scalar `r` for the monoid object `X ⊗ Y` of an
exact pairing. -/
theorem dagger_monObj_mul_comp_monObj_mul_of_eq_smul [Preadditive C] [MonoidalPreadditive C]
    {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] {r : R}
    (h : dagger (ε_ X Y) ≫ ε_ X Y = r • 𝟙 (𝟙_ C)) :
    dagger P.monObj.mul ≫ P.monObj.mul = r • 𝟙 (X ⊗ Y) := by
  simp [dagger_monObj_mul_comp_monObj_mul, h]

end CategoryTheory.ExactPairing
