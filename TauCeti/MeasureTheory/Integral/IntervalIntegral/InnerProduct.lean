/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Inner-product tests for interval integrals

A vector integration-by-parts identity follows from pairing against all constant vectors.
-/

public section
noncomputable section

open MeasureTheory
open scoped intervalIntegral ContDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Scalar stationarity against every constant vector implies the vector weak momentum identity. -/
theorem integral_deriv_smul_eq_neg_integral_smul_of_forall_inner {a b : ℝ}
    (P Q : ℝ → F) (hP : IntervalIntegrable P volume a b)
    (hQ : IntervalIntegrable Q volume a b) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hstationary : ∀ z : F,
      (∫ s in a..b, deriv φ s * inner ℝ z (P s) + φ s * inner ℝ z (Q s)) = 0) :
    (∫ s in a..b, deriv φ s • P s) = -(∫ s in a..b, φ s • Q s) := by
  have hDP : IntervalIntegrable (fun s ↦ deriv φ s • P s) volume a b :=
    hP.continuousOn_smul (hφ.continuous_deriv (by norm_num)).continuousOn
  have hφQ : IntervalIntegrable (fun s ↦ φ s • Q s) volume a b :=
    hQ.continuousOn_smul hφ.continuous.continuousOn
  apply ext_inner_left ℝ
  intro z
  let l : F →L[ℝ] ℝ := innerSL ℝ z
  have hDPscalar : IntervalIntegrable (fun s ↦ l (deriv φ s • P s)) volume a b :=
    ⟨l.integrable_comp hDP.1, l.integrable_comp hDP.2⟩
  have hQscalar : IntervalIntegrable (fun s ↦ l (φ s • Q s)) volume a b :=
    ⟨l.integrable_comp hφQ.1, l.integrable_comp hφQ.2⟩
  have hzero : (∫ s in a..b, l (deriv φ s • P s)) +
      (∫ s in a..b, l (φ s • Q s)) = 0 := by
    rw [← intervalIntegral.integral_add hDPscalar hQscalar]
    simpa only [l, innerSL_apply_apply, inner_smul_right] using hstationary z
  rw [← innerSL_apply_apply, ← innerSL_apply_apply, map_neg,
    ← l.intervalIntegral_comp_comm hDP, ← l.intervalIntegral_comp_comm hφQ]
  linarith

end TauCeti
