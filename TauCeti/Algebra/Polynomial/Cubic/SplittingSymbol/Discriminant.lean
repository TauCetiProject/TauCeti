/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.RepeatedFactor
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot

/-!
# Singular binary cubics over a perfect field

A binary cubic has zero discriminant precisely when a determinant-one substitution
puts a multiple zero at `(1 : 0)`. Using determinant one allows the substitution over
a finite prime field `𝔽_p` to lift to an integral change of variables. For a nonzero form in
these coordinates, the coefficient of `u v²` distinguishes a triple zero from a double zero
accompanied by a simple zero.

The affine calculation uses `TauCeti.Polynomial.cubic_discr_eq_zero_iff`. Perfectness
matters, for example, for inseparable cubics in characteristic three.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Cubic

variable {K : Type*} [Field K] [PerfectField K] {P : Cubic K}

private theorem exists_smul_of_discr_eq_zero_of_a_ne_zero (h : P.discr = 0) (ha : P.a ≠ 0) :
    ∃ g : SL(2, K), (SpecialLinearGroup.toGL g • P).a = 0 ∧
      (SpecialLinearGroup.toGL g • P).b = 0 := by
  have hmonic : (⟨1, P.b / P.a, P.c / P.a, P.d / P.a⟩ : Cubic K).discr = 0 := by
    simp only [discr] at h ⊢
    field_simp
    linear_combination h
  obtain ⟨r, t, ht⟩ := TauCeti.Polynomial.cubic_discr_eq_zero_iff.mp hmonic
  obtain ⟨hb, hc, hd⟩ := TauCeti.Polynomial.cubic_eq_X_sub_C_sq_mul_X_sub_C_iff.mp ht
  refine ⟨⟨!![r, 1; -1, 0], by simp [det_fin_two]⟩, ?_⟩
  simp [SpecialLinearGroup.toGL, det_fin_two, (div_eq_iff ha).mp hb,
    (div_eq_iff ha).mp hc, (div_eq_iff ha).mp hd]
  constructor <;> ring

/-- Over a perfect field, vanishing of the discriminant is equivalent to having a
multiple zero at infinity after a determinant-one substitution. Includes the zero form. -/
theorem discr_eq_zero_iff_exists_specialLinearGroup_smul :
    P.discr = 0 ↔ ∃ g : SL(2, K), (SpecialLinearGroup.toGL g • P).a = 0 ∧
      (SpecialLinearGroup.toGL g • P).b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨g, ha, hb⟩ ↦ ?_⟩
  · by_cases ha : P.a = 0
    · let s : SL(2, K) := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
      by_cases hd : P.d = 0
      · have hbc : P.b = 0 ∨ P.c = 0 := by simpa [discr, ha, hd] using h
        rcases hbc with hb | hc
        · exact ⟨1, by simp [ha, hb]⟩
        · exact ⟨s, by simp [s, SpecialLinearGroup.toGL, det_fin_two, hd, hc]⟩
      obtain ⟨g, hg⟩ := exists_smul_of_discr_eq_zero_of_a_ne_zero
        ((discr_smul_eq_zero_iff (SpecialLinearGroup.toGL s) P).mpr h)
        (by simp [s, SpecialLinearGroup.toGL, det_fin_two, hd])
      exact ⟨g * s, by rw [map_mul, mul_smul]; exact hg⟩
    exact exists_smul_of_discr_eq_zero_of_a_ne_zero h ha
  · rw [← discr_smul_eq_zero_iff (SpecialLinearGroup.toGL g)]
    simp [discr, ha, hb]

/-- The singular nonzero binary cubics over a perfect field have precisely the
splitting symbols `(1²1)` and `(1³)`. -/
theorem discr_eq_zero_iff_splittingSymbol (hP : P ≠ 0) :
    P.discr = 0 ↔ P.splittingSymbol = {(1, 2), (1, 1)} ∨ P.splittingSymbol = {(1, 3)} := by
  rw [← exists_smul_a_eq_zero_and_smul_b_eq_zero_iff hP]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := discr_eq_zero_iff_exists_specialLinearGroup_smul.mp h
    exact ⟨_, hg⟩
  · rintro ⟨g, ha, hb⟩
    rw [← discr_smul_eq_zero_iff g]
    simp [discr, ha, hb]

end Cubic
