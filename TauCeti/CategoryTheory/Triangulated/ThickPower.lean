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
retracts. Let `f : X ⟶ Y` be a morphism with cone in `P`. This file proves that `X` is in `P` if
and only if `f` factors through an object of `P`.

The main application is to the morphism `ℓ ^ n • 𝟙 X` for an integer `ℓ`. Suppose that the cone of
`ℓ • 𝟙 X` is in `P`, and that `X` is a retract of an object of `P` up to a power of `ℓ`. Then `X` is
in `P`. This reduces the generation of a category of perfect complexes over `ℤ_ℓ` to a statement
after inversion of `ℓ` and a statement modulo `ℓ`.

## Main results

* `CategoryTheory.ObjectProperty.factorsThrough_iff_of_trW`: the statement for a morphism with cone
  in `P`.
* `CategoryTheory.ObjectProperty.trW_pow_zsmul_id`: if the cone of `ℓ • 𝟙 X` is in `P`, then the
  cone of `ℓ ^ n • 𝟙 X` is in `P`.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow_zsmul_id`: the statement for the
  powers of an integer.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1, reduction at the start of the proof](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated]

/-- Let `f : X ⟶ Y` be a morphism with cone in a thick subcategory `P`. Then `f` factors through an
object of `P` if and only if `X` is in `P`. -/
theorem factorsThrough_iff_of_trW [P.IsStableUnderRetracts] {X Y : C} {f : X ⟶ Y}
    (hf : P.trW f) : P.FactorsThrough f ↔ P X := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ (P.factorsThrough_iff f).mpr ⟨X, h, 𝟙 X, f, (Category.id_comp f).symm⟩⟩
  -- In the Verdier quotient, `f` is an isomorphism and it is zero, so its source is zero.
  have hiso : IsIso (P.trW.Q.map f) := Localization.inverts P.trW.Q P.trW f hf
  have hzero : P.trW.Q.map f = 0 :=
    (TrWLocalization.map_eq_zero_iff_factorsThrough P P.trW.Q f).mpr h
  exact (TrWLocalization.isZero_obj_iff P P.trW.Q X).mp (IsZero.of_mono_eq_zero _ hzero)

/-- If the cone of an integer `ℓ` on `X` is in a triangulated subcategory `P`, then the cone of each
power of `ℓ` on `X` is in `P`. -/
theorem trW_pow_zsmul_id {X : C} {ℓ : ℤ} (hℓ : P.trW (ℓ • 𝟙 X)) (n : ℕ) :
    P.trW (ℓ ^ n • 𝟙 X) := by
  induction n with
  | zero => simpa using P.trW.id_mem X
  | succ n ih =>
    have h : ℓ ^ (n + 1) • 𝟙 X = (ℓ ^ n • 𝟙 X) ≫ (ℓ • 𝟙 X) := by
      rw [Preadditive.comp_zsmul, Category.comp_id, smul_smul, pow_succ']
    exact h ▸ P.trW.comp_mem _ _ ih hℓ

/-- **Membership up to a power of an integer.** Let `X` be an object such that the cone of an
integer `ℓ` on `X` is in a thick subcategory `P`. Then `X` is in `P` if and only if some power of
`ℓ` on `X` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow_zsmul_id [P.IsStableUnderRetracts] {X : C} {ℓ : ℤ}
    (hℓ : P.trW (ℓ • 𝟙 X)) : P X ↔ ∃ n : ℕ, P.FactorsThrough (ℓ ^ n • 𝟙 X) :=
  ⟨fun h ↦ ⟨0, (P.factorsThrough_iff_of_trW (P.trW_pow_zsmul_id hℓ 0)).mpr h⟩,
    fun ⟨n, h⟩ ↦ (P.factorsThrough_iff_of_trW (P.trW_pow_zsmul_id hℓ n)).mp h⟩

end CategoryTheory.ObjectProperty
