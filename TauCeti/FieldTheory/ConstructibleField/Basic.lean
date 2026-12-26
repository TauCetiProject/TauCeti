/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The field of constructible numbers

`TauCeti.constructibleField` is the smallest subfield of `ℂ` that contains a square root of each
of its elements, called the Pythagorean closure of `ℚ` by Stewart. Its elements are the points of
the plane that can be constructed with ruler and compass from `0` and `1`; that geometric
description is `TauCeti.isRulerCompassConstructible_iff`, in
`TauCeti.Geometry.Euclidean.RulerAndCompass`.

This file proves the algebraic facts that the geometric description rests on. The field contains
the roots of the quadratic polynomials with coefficients in it, and it is stable under complex
conjugation, so that a complex number lies in it exactly when its real and imaginary parts do.
Its elements are algebraic over `ℚ`. Their description by towers of square roots, and the degrees
of their minimal polynomials, are in `TauCeti.FieldTheory.ConstructibleField.SquareRootTower`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Definition 7.6.
* J.-P. Escofier, *Galois Theory*, Graduate Texts in Mathematics 204, Springer, 2001, §5.5.
-/

public section

open Complex ComplexConjugate

namespace TauCeti

/-- The field of **constructible numbers**, the smallest subfield of `ℂ` that contains a square
root of each of its elements. -/
noncomputable def constructibleField : Subfield ℂ :=
  sInf {K : Subfield ℂ | ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K}

variable {z : ℂ}

/-- A complex number is in `constructibleField` exactly when it is in every subfield of `ℂ` that is
closed under square roots. -/
theorem mem_constructibleField_iff :
    z ∈ constructibleField ↔ ∀ K : Subfield ℂ, (∀ w : ℂ, w ^ 2 ∈ K → w ∈ K) → z ∈ K :=
  Subfield.mem_sInf

/-- `constructibleField` is contained in every subfield of `ℂ` that is closed under square roots. -/
theorem constructibleField_le {K : Subfield ℂ} (hK : ∀ w : ℂ, w ^ 2 ∈ K → w ∈ K) :
    constructibleField ≤ K :=
  sInf_le hK

/-- `constructibleField` is closed under square roots. -/
@[simp]
theorem sq_mem_constructibleField_iff : z ^ 2 ∈ constructibleField ↔ z ∈ constructibleField :=
  ⟨fun h ↦ mem_constructibleField_iff.2 fun K hK ↦ hK z (mem_constructibleField_iff.1 h K hK),
    fun h ↦ pow_mem h 2⟩

/-- The roots of a quadratic polynomial with coefficients in `constructibleField` are in
`constructibleField`. -/
theorem mem_constructibleField_of_quadratic_eq_zero {a b c : ℂ} (ha : a ∈ constructibleField)
    (hb : b ∈ constructibleField) (hc : c ∈ constructibleField) (ha0 : a ≠ 0)
    (h : a * (z * z) + b * z + c = 0) : z ∈ constructibleField := by
  have h2 : (2 : ℂ) ∈ constructibleField := ofNat_mem _ 2
  have hs : 2 * a * z + b ∈ constructibleField := by
    rw [← sq_mem_constructibleField_iff, ← discrim_eq_sq_of_quadratic_eq_zero h, discrim]
    exact sub_mem (pow_mem hb 2) (mul_mem (mul_mem (ofNat_mem _ 4) ha) hc)
  have hz : z = (2 * a * z + b - b) / (2 * a) := by field_simp; ring
  rw [hz]
  exact div_mem (sub_mem hs hb) (mul_mem h2 ha)

/-- The imaginary unit is constructible. -/
@[simp]
theorem I_mem_constructibleField : I ∈ constructibleField := by
  rw [← sq_mem_constructibleField_iff, I_sq]
  exact neg_mem (one_mem _)

/-- `constructibleField` is stable under complex conjugation. -/
@[simp]
theorem conj_mem_constructibleField_iff : conj z ∈ constructibleField ↔ z ∈ constructibleField := by
  have key : constructibleField ≤ constructibleField.comap (starRingEnd ℂ) :=
    constructibleField_le fun w hw ↦ by
      rw [Subfield.mem_comap, map_pow] at hw
      exact Subfield.mem_comap.2 (sq_mem_constructibleField_iff.1 hw)
  exact ⟨fun h ↦ by simpa using key h, fun h ↦ key h⟩

/-- A complex number is constructible exactly when its real and imaginary parts are. -/
theorem mem_constructibleField_iff_re_im :
    z ∈ constructibleField ↔
      (z.re : ℂ) ∈ constructibleField ∧ (z.im : ℂ) ∈ constructibleField := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := conj_mem_constructibleField_iff.2 h
    have h2 : (2 : ℂ) ∈ constructibleField := ofNat_mem _ 2
    rw [re_eq_add_conj, im_eq_sub_conj]
    exact ⟨div_mem (add_mem h hc) h2,
      div_mem (sub_mem h hc) (mul_mem h2 I_mem_constructibleField)⟩
  · rw [← re_add_im z]
    exact add_mem h.1 (mul_mem h.2 I_mem_constructibleField)

/-- Constructible numbers are algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_constructibleField (hz : z ∈ constructibleField) : IsAlgebraic ℚ z := by
  have h : constructibleField ≤ (algebraicClosure ℚ ℂ).toSubfield :=
    constructibleField_le fun w hw ↦ by
      rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff] at hw ⊢
      exact hw.of_pow two_pos
  exact mem_algebraicClosure_iff.1 (h hz)

end TauCeti
