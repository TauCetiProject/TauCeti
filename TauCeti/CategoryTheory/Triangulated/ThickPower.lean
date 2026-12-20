/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Membership in a thick subcategory up to a power of an integer

Let `P` be a thick subcategory of a triangulated category: it is closed under shifts, cones and
retracts. Let `f : X ⟶ Y` be a morphism with cone in `P`. By
`CategoryTheory.ObjectProperty.factorsThrough_iff_of_trW`, `X` is in `P` if and only if `f` factors
through an object of `P`.

This file applies it to the morphism `ℓ ^ n • 𝟙 X` for an integer `ℓ`. Suppose that the cone of
`ℓ • 𝟙 X` is in `P`, and that `X` is a retract of an object of `P` up to a power of `ℓ`. Then `X` is
in `P`. This reduces the generation of a category of perfect complexes over `ℤ_ℓ` to a statement
after inversion of `ℓ` and a statement modulo `ℓ`.

## Main results

* `CategoryTheory.MorphismProperty.zsmul_pow_id_mem`: a multiplicative class of morphisms that
  contains `ℓ • 𝟙 X` contains `ℓ ^ n • 𝟙 X`.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow_zsmul_id`: the statement for the
  powers of an integer.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1, reduction at the start of the proof](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory

/-- If a class `W` of morphisms is closed under composition and contains the multiplication by an
integer `ℓ` on `X`, then it contains the multiplication by each power of `ℓ` on `X`. -/
theorem MorphismProperty.zsmul_pow_id_mem {C : Type*} [Category* C] [Preadditive C]
    (W : MorphismProperty C) [W.IsMultiplicative] {X : C} {ℓ : ℤ} (hℓ : W (ℓ • 𝟙 X)) (n : ℕ) :
    W (ℓ ^ n • 𝟙 X) := by
  induction n with
  | zero => simpa using W.id_mem X
  | succ n ih =>
    have h : ℓ ^ (n + 1) • 𝟙 X = (ℓ ^ n • 𝟙 X) ≫ (ℓ • 𝟙 X) := by
      rw [Preadditive.comp_zsmul, Category.comp_id, smul_smul, pow_succ']
    exact h ▸ W.comp_mem _ _ ih hℓ

namespace ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated]

/-- **Membership up to a power of an integer.** Let `X` be an object such that the cone of an
integer `ℓ` on `X` is in a thick subcategory `P`. Then `X` is in `P` if and only if some power of
`ℓ` on `X` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow_zsmul_id [P.IsStableUnderRetracts] {X : C} {ℓ : ℤ}
    (hℓ : P.trW (ℓ • 𝟙 X)) : P X ↔ ∃ n : ℕ, P.FactorsThrough (ℓ ^ n • 𝟙 X) :=
  ⟨fun h ↦ ⟨0, (P.factorsThrough_iff_of_trW (P.trW.zsmul_pow_id_mem hℓ 0)).mpr h⟩,
    fun ⟨n, h⟩ ↦ (P.factorsThrough_iff_of_trW (P.trW.zsmul_pow_id_mem hℓ n)).mp h⟩

end ObjectProperty

end CategoryTheory
