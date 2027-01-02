/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Dagger.Frobenius.Category
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The Q-system of a dual pair

Let `X` and `Y` be dual objects of a dagger monoidal category, with coevaluation
`coev : 𝟙_ C ⟶ X ⊗ Y` and evaluation `ev : Y ⊗ X ⟶ 𝟙_ C`. The monoid object `X ⊗ Y`, with unit
`coev` and multiplication `1 ⊗ ev ⊗ 1`, is always a dagger Frobenius object, and it is a Q-system
when `ev ev† = 1`. If `ev ev†` is a scalar `r` then so is `m m†`, and the rescalings of
`TauCeti.CategoryTheory.Dagger.QSystem.Rescale` apply. In the setting of
the conjugate equations `Y` is the conjugate of `X`, and this is the Q-system of `X` tensored with
its conjugate.

## Main declarations

* `CategoryTheory.ExactPairing.daggerFrobeniusObj_monObj`: `X ⊗ Y` is a dagger Frobenius object,
  with `CategoryTheory.ExactPairing.daggerFrobeniusObj_mon` for the bundled monoid object.
* `CategoryTheory.ExactPairing.daggerFrobenius`: the bundled dagger Frobenius object `X ⊗ Y`.
* `CategoryTheory.ExactPairing.isQSystem_monObj`: it is a Q-system when `ev ev† = 1`.
* `CategoryTheory.ExactPairing.dagger_monObj_mul_comp_monObj_mul_of_eq_smul`: `m m† = r` when
  `ev ev† = r`.
* `CategoryTheory.ExactPairing.one_comp_dagger_one_daggerFrobenius_rescale_inv`,
  `CategoryTheory.ExactPairing.dagger_mul_comp_mul_daggerFrobenius_rescale_inv`: if both loop values
  are `r = c* c`, then rescaling by `c⁻¹` gives `i†i = 1` and `m m† = r ^ 2`.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1, the example after Definition 3.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj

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

/-- The bundled monoid object `CategoryTheory.ExactPairing.mon` of an exact pairing in a dagger
monoidal category is a dagger Frobenius object. -/
instance daggerFrobeniusObj_mon : DaggerFrobeniusObj P.mon.X :=
  -- The object and its structure are those of `mon_X` and `mon_mon`.
  P.daggerFrobeniusObj_monObj

/-- The dagger Frobenius object `X ⊗ Y` of an exact pairing of `X` with `Y`, with unit the
coevaluation and multiplication the evaluation of the two inner factors. It is exposed because the
types of morphisms into and out of it mention its underlying object. -/
@[expose, implicit_reducible, simps X monObj]
noncomputable def daggerFrobenius : DaggerFrobenius C where
  X := X ⊗ Y
  monObj := P.monObj
  daggerFrobeniusObj := P.daggerFrobeniusObj_monObj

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

section Rescale

variable [Preadditive C] [MonoidalPreadditive C] {R : Type*} [CommSemiring R] [StarRing R]
  [Linear R C] [DaggerLinear R C] [MonoidalLinear R C] {r : R} {c : Rˣ}

/-- If `coev† coev` is the scalar `r = c* c`, then the dagger Frobenius object `X ⊗ Y` of an exact
pairing, rescaled by `c⁻¹`, has an isometric unit, `i†i = 1`. -/
theorem one_comp_dagger_one_daggerFrobenius_rescale_inv
    (h : η_ X Y ≫ dagger (η_ X Y) = r • 𝟙 (𝟙_ C)) (hc : star (c : R) * c = r) :
    η[(P.daggerFrobenius.rescale c⁻¹).X] ≫ dagger η[(P.daggerFrobenius.rescale c⁻¹).X] =
      𝟙 (𝟙_ C) :=
  rescale_inv_one_comp_dagger_eq_id P.daggerFrobenius.X c
    (by rw [daggerFrobenius_monObj, monObj_one, h, hc])

/-- If `ev ev†` is the scalar `r = c* c`, then the dagger Frobenius object `X ⊗ Y` of an exact
pairing, rescaled by `c⁻¹`, satisfies `m m† = r ^ 2`. -/
theorem dagger_mul_comp_mul_daggerFrobenius_rescale_inv
    (h : dagger (ε_ X Y) ≫ ε_ X Y = r • 𝟙 (𝟙_ C)) (hc : star (c : R) * c = r) :
    dagger μ[(P.daggerFrobenius.rescale c⁻¹).X] ≫ μ[(P.daggerFrobenius.rescale c⁻¹).X] =
      r ^ 2 • 𝟙 (P.daggerFrobenius.rescale c⁻¹).X := by
  refine (dagger_rescale_mul_comp_rescale_mul (Q := P.daggerFrobenius.X) _).trans ?_
  refine (congrArg _ (P.dagger_monObj_mul_comp_monObj_mul_of_eq_smul h)).trans ?_
  rw [inv_inv, hc, smul_smul, ← sq]
  -- The object of the rescaled dagger Frobenius object is `X ⊗ Y`, by `DaggerFrobenius.rescale_X`
  -- and `daggerFrobenius_X`. They do not rewrite here, because types depend on the object.
  rfl

end Rescale

end CategoryTheory.ExactPairing
