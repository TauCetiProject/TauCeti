/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Laplace integrals of functions with a Mellin transform

If the Mellin transform of `φ` converges absolutely at a point `s` with `Re s ≤ 1`, that is, if
`t^{s-1} φ(t)` is integrable on `(0, ∞)`, then so is `e^{-zt} φ(t)` for `Re z > 0`, since
`t^{1-s} e^{-zt}` is bounded.

## Main results

* `MellinConvergent.integrableOn_cexp_neg_mul_smul`: the absolute convergence of the Laplace
  integral.
-/

public section

open Complex MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If the Mellin transform of `φ` converges absolutely at some `s` with `Re s ≤ 1`, the Laplace
integral `∫₀^∞ e^{-zt} φ(t) dt` converges absolutely for `Re z > 0`. -/
theorem MellinConvergent.integrableOn_cexp_neg_mul_smul {φ : ℝ → E} {s : ℂ}
    (hφ : MellinConvergent φ s) (hs : s.re ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) • φ t) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le (sub_nonneg.mpr hs) hz
  -- `e^{-zt} φ(t)` is `t^{s-1} φ(t)` times the bounded factor `t^{1-s} e^{-zt}`
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) * cexp (-(z * t))) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ ((continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).mul
      (by fun_prop)).continuousWithinAt
  refine IntegrableOn.congr_fun (hφ.bdd_smul M (hcont.aestronglyMeasurable measurableSet_Ioi)
    ?_) (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simpa [norm_cpow_eq_rpow_re_of_pos ht, norm_exp] using hM t ht.le
  · have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1 : (t : ℂ) ^ (1 - s) * (t : ℂ) ^ (s - 1) = 1 := by
      rw [← cpow_add _ _ ht0, sub_add_sub_cancel, sub_self, cpow_zero]
    simp only [Pi.smul_apply', smul_smul]
    rw [mul_right_comm, h1, one_mul]
