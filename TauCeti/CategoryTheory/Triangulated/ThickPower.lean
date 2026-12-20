/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Membership in a thick subcategory up to a power of an endomorphism

Let `P` be a class of objects of a pretriangulated category that is closed under extensions, under
retracts and under the shift by `-1`. For example, `P` is a thick subcategory. Let `f` be an
endomorphism of `X` with cone in `P`. This file proves that `X` is in `P` if and only if some power
of `f` factors through an object of `P`.

The main case is the multiplication by an integer `ℓ`. Suppose that the cone of `ℓ • 𝟙 X` is in `P`,
and that `X` is a retract of an object of `P` up to a power of `ℓ`. Then `X` is in `P`. This reduces
the generation of a category of perfect complexes over `ℤ_ℓ` to a statement after inversion of `ℓ`
and a statement modulo `ℓ`.

## Main results

* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow`: the statement for the powers
  of an endomorphism.
* `CategoryTheory.ObjectProperty.prop_iff_exists_factorsThrough_pow_zsmul_id`: the statement for the
  powers of an integer.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1, reduction at the start of the proof](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory

namespace ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
  [P.IsTriangulatedClosed₂] [P.IsStableUnderShiftBy (-1 : ℤ)]
  [P.IsStableUnderRetracts]

/-- **Membership up to a power of an endomorphism.** Let `f` be an endomorphism of `X` with cone in
`P`, where `P` is closed under extensions, retracts and the shift by `-1`. Then `X` is in `P` if and
only if some power of `f` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow {X : C} {f : End X} (hf : P.trW f.asHom) :
    P X ↔ ∃ n : ℕ, P.FactorsThrough (f ^ n).asHom := by
  refine ⟨fun h ↦ ⟨0, (P.factorsThrough_id_iff X).2 h⟩, fun ⟨n, h⟩ ↦ ?_⟩
  induction n with
  | zero => exact (P.factorsThrough_id_iff X).1 h
  | succ n ih =>
    rw [pow_succ', End.mul_asHom] at h
    exact ih (h.of_comp_of_trW P hf)

/-- **Membership up to a power of an integer.** Let `X` be an object such that the cone of an
integer `ℓ` on `X` is in `P`, where `P` is closed under extensions, retracts and the shift by `-1`.
Then `X` is in `P` if and only if some power of `ℓ` on `X` factors through an object of `P`. -/
theorem prop_iff_exists_factorsThrough_pow_zsmul_id {X : C} {ℓ : ℤ} (hℓ : P.trW (ℓ • 𝟙 X)) :
    P X ↔ ∃ n : ℕ, P.FactorsThrough (ℓ ^ n • 𝟙 X) := by
  have h (n : ℕ) : ((ℓ • 1 : End X) ^ n).asHom = ℓ ^ n • 𝟙 X := by
    rw [smul_pow, one_pow]; rfl
  simpa only [h] using P.prop_iff_exists_factorsThrough_pow (f := ℓ • 1) hℓ

end ObjectProperty

end CategoryTheory
