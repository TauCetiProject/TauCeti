/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Translation along hyperbolic axes

A hyperbolic projective element has a frame in which it is a dilation by its positive
translation length (`exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace`).
An element in conjugate-dilation form acts on the framed axis by adding the corresponding
shift to the parameter (`geodesicLine_add_eq_smul_of_eq_conj_dilation`).
-/

public section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- A hyperbolic matrix has a projective frame in which it dilates by a positive shift
equal to its translation length. -/
theorem exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace {A : SL(2, ℝ)}
    (hA : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ p : PSL(2, ℝ), 0 < translationLength ℍ (A : PSL(2, ℝ)) ∧
      (A : PSL(2, ℝ)) = p * ↑(dilation (translationLength ℍ (A : PSL(2, ℝ)))) * p⁻¹ := by
  obtain ⟨p, s, hs, h⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace hA
  have hlength : translationLength ℍ (A : PSL(2, ℝ)) = |s| := by
    rw [h, translationLength_conj, translationLength_dilation]
  rw [hlength]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨p * pslS, abs_pos.mpr hs, ?_⟩
    rw [abs_of_neg hneg, mul_inv_rev, pslS_inv, ← pslS_mul_dilation_mul_pslS, h]
    simp only [mul_assoc]
    simp only [← mul_assoc pslS pslS, pslS_mul_self, one_mul]
  · exact ⟨p, abs_pos.mpr hs, by simpa only [abs_of_pos hpos] using h⟩

/-- In a frame that expresses an element as a conjugate dilation, its action on the
parametrized axis adds the dilation shift. -/
theorem geodesicLine_add_eq_smul_of_eq_conj_dilation {g p : PSL(2, ℝ)} {L : ℝ}
    (h : g = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    geodesicLine p (t + L) = g • geodesicLine p t := by
  have hmul : g * p = p * ↑(dilation L) := by
    rw [h, mul_assoc, inv_mul_cancel, mul_one]
  rw [smul_geodesicLine, hmul, geodesicLine_mul_dilation, add_comm]

end TauCeti.UpperHalfPlane
