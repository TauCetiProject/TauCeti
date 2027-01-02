/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse

/-!
# Laplace exponent of a Gaussian law

The Laplace exponent of `N(m, v)` is `ψ(s) = v s² / 2 - m s` for every real `s`
(`TauCeti.logLaplace_gaussianReal`). In the centered case its right inverse is
`Φ(q) = √(2 q / v)` for every real `q` (`TauCeti.logLaplaceRightInv_gaussianReal_zero_mean`). This
includes the convention `Φ(q) = 0` when `q < 0` or `v = 0`.

The Dirac mass at `-c` is the case `v = 0`. For `c, q ≥ 0`, it has `Φ(q) = q / c`
(`TauCeti.logLaplaceRightInv_dirac_neg`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

/-- The Laplace exponent of the Gaussian law `N(m, v)` is `v s² / 2 - m s` for every real `s`. -/
theorem logLaplace_gaussianReal (m : ℝ) (v : ℝ≥0) (s : ℝ) :
    logLaplace (gaussianReal m v) s = v * s ^ 2 / 2 - m * s := by
  rw [logLaplace_def, cgf_gaussianReal (HasLaw.id (μ := gaussianReal m v))]
  ring

/-- The right inverse of the Laplace exponent of the centered Gaussian law `N(0, v)` is
`√(2 q / v)`. Both sides are zero for `q < 0` or `v = 0`. -/
theorem logLaplaceRightInv_gaussianReal_zero_mean (v : ℝ≥0) (q : ℝ) :
    logLaplaceRightInv (gaussianReal 0 v) q = √(2 * q / v) := by
  simp only [logLaplaceRightInv_def, logLaplace_gaussianReal, zero_mul, sub_zero]
  rcases eq_or_ne v 0 with rfl | hv
  · by_cases hq : q = 0
    · have hroots : {s : ℝ | 0 ≤ s ∧ ((0 : ℝ≥0) : ℝ) * s ^ 2 / 2 = 0} = Set.Ici 0 := by
        ext s
        simp
      rw [hq, hroots, Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)]
      simp
    · have hroots : {s : ℝ | 0 ≤ s ∧ ((0 : ℝ≥0) : ℝ) * s ^ 2 / 2 = q} = ∅ := by
        ext s
        simp [Ne.symm hq]
      rw [hroots, Real.sSup_empty]
      simp
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  by_cases hq : 0 ≤ q
  · have harg : 0 ≤ 2 * q / v := by positivity
    have hroots : {s : ℝ | 0 ≤ s ∧ v * s ^ 2 / 2 = q} = {√(2 * q / v)} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, he⟩
        refine ((Real.sqrt_eq_iff_eq_sq harg hs).2 ?_).symm
        exact (div_eq_iff hv'.ne').2 (by linarith)
      · rintro rfl
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sq_sqrt harg]
        have he := div_mul_cancel₀ (2 * q) hv'.ne'
        linarith
    rw [hroots, csSup_singleton]
  · have hroots : {s : ℝ | 0 ≤ s ∧ v * s ^ 2 / 2 = q} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro s ⟨_, hs⟩
      exact hq (hs ▸ by positivity)
    rw [hroots, Real.sSup_empty, Real.sqrt_eq_zero_of_nonpos (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hv'.le)]

/-- For `c, q ≥ 0`, the right inverse of the Laplace exponent `s ↦ c s` of the Dirac mass at `-c` is
`q / c`. For `c = 0` both sides are `0` by convention. -/
theorem logLaplaceRightInv_dirac_neg {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    logLaplaceRightInv (Measure.dirac (-c)) q = q / c := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [neg_zero, ← gaussianReal_zero_var, logLaplaceRightInv_gaussianReal_zero_mean]
    simp
  have hroots : {s : ℝ | 0 ≤ s ∧ logLaplace (Measure.dirac (-c)) s = q} = {q / c} := by
    ext s
    have hψ : logLaplace (Measure.dirac (-c)) s = s * c := by
      rw [← gaussianReal_zero_var, logLaplace_gaussianReal, NNReal.coe_zero]
      ring
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hψ, ← eq_div_iff hc.ne']
    exact and_iff_right_of_imp fun h ↦ h ▸ div_nonneg hq hc.le
  rw [logLaplaceRightInv_def, hroots, csSup_singleton]

end TauCeti
