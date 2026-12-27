/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.SingleValued
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries

/-!
# Continuity of Zagier's polylogarithms on the Riemann sphere

In weights at least two the Bernoulli sum is continuous at both punctures. At zero each
principal polylogarithm vanishes fast enough to absorb any fixed power of the logarithm.
At one the only singular term contains the weight-one polylogarithm, paired with at least
one vanishing logarithm. Inversion then gives decay at infinity. The same conclusions
hold in weight zero, where the sum is empty.

* `TauCeti.Polylog.continuous_singleValued` gives continuity throughout the complex plane.
* `TauCeti.Polylog.continuous_singleValuedSphere` extends this to the compact sphere,
  so limits along paths can be computed by evaluating at their endpoints.

See J. Oesterlé, *Polylogarithmes*, §3.2, (23)–(24), and D. Zagier,
*Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*, §7.
-/

open Filter Topology Asymptotics

namespace TauCeti.Polylog

private lemma continuousAt_polylog_mul_log_pow_zero (j : ℤ) (k : ℕ) :
    ContinuousAt (fun z : ℂ ↦ polylog j z * (Real.log ‖z‖ : ℂ) ^ k) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  simp only [polylog_zero, zero_mul]
  have hLi : polylog j =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ := by
    simpa using (hasDerivAt_polylog_zero j).isBigO_sub.norm_right
  have hlog : (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) =O[𝓝 (0 : ℂ)]
      fun z ↦ 1 + |Real.log ‖z‖| := by
    apply isBigO_of_le
    intro z
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 1 + |Real.log ‖z‖|)]
    exact le_add_of_nonneg_left zero_le_one
  apply ((hLi.mul (hlog.pow k)).mono nhdsWithin_le_nhds).trans_tendsto
  simpa [Function.comp_def] using
    (Real.tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero one_pos k).comp
      (tendsto_norm_nhdsNE_zero (E := ℂ))

private lemma continuousAt_polylog_one_mul_log_one :
    ContinuousAt (fun z : ℂ ↦ polylog 1 z * (Real.log ‖z‖ : ℂ)) 1 := by
  have hlog : (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) =O[𝓝 1] fun z ↦ 1 - z := by
    apply IsBigO.of_norm_left
    apply IsBigO.of_norm_right
    simpa [norm_sub_rev (1 : ℂ)] using
      (hasFDerivAt_log_norm_of_ne (one_ne_zero : (1 : ℂ) ≠ 0)).isBigO_sub.norm_left.norm_right
  have h := Complex.tendsto_mul_log_nhds_zero.comp
    (show Tendsto (fun z : ℂ ↦ 1 - z) (𝓝 1) (𝓝 0) by
      simpa using (show Continuous (fun z : ℂ ↦ 1 - z) by fun_prop).tendsto 1)
  rw [ContinuousAt]
  simp only [polylog_one, norm_one, Real.log_one, Complex.ofReal_zero, mul_zero, neg_mul]
  apply ((isBigO_refl (fun z : ℂ ↦ Complex.log (1 - z)) _).mul hlog).neg_left.trans_tendsto
  simpa [Function.comp_def, mul_comm] using h

public section

/-- The Bernoulli sum is continuous at the origin in every weight. -/
theorem continuousAt_bernoulliSum_zero (n : ℕ) : ContinuousAt (bernoulliSum n) 0 := by
  simp_rw [funext (bernoulliSum_def n), mul_assoc]
  exact tendsto_finsetSum _ fun k _ ↦
    tendsto_const_nhds.mul (continuousAt_polylog_mul_log_pow_zero _ k).tendsto

/-- The Bernoulli sum is continuous at one in every weight other than one. -/
theorem continuousAt_bernoulliSum_one {n : ℕ} (hn : n ≠ 1) :
    ContinuousAt (bernoulliSum n) 1 := by
  have hc : ContinuousAt (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) 1 := by fun_prop (disch := simp)
  simp_rw [funext (bernoulliSum_def n), mul_assoc]
  refine tendsto_finsetSum _ fun k hk ↦ tendsto_const_nhds.mul ?_
  have hkn := Finset.mem_range.mp hk
  by_cases hj : (n : ℤ) - k = 1
  · rw [hj]
    obtain _ | k := k
    · omega
    simp_rw [pow_succ', ← mul_assoc]
    exact (continuousAt_polylog_one_mul_log_one.mul (hc.pow k)).tendsto
  exact ((continuousAt_polylog (.inr (by omega)) (by simp)).mul (hc.pow k)).tendsto

/-- Zagier's single-valued polylogarithms are continuous on the plane for every n ≠ 1. -/
theorem continuous_singleValued {n : ℕ} (hn : n ≠ 1) : Continuous (singleValued n) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have proj : ∀ w, ContinuousAt (bernoulliSum n) w → ContinuousAt (singleValued n) w := by
    intro w hw
    rw [funext (singleValued_eq_parityProj n)]
    exact (parityProj n).continuous.continuousAt.comp hw
  rcases eq_or_ne z 0 with rfl | hz
  · exact proj _ (continuousAt_bernoulliSum_zero n)
  rcases eq_or_ne z 1 with rfl | hz'
  · exact proj _ (continuousAt_bernoulliSum_one hn)
  exact (analyticAt_singleValued n hz hz').continuousAt

/-- For n ≠ 1 the planar single-valued polylogarithm vanishes at infinity. -/
theorem tendsto_singleValued_cocompact {n : ℕ} (hn : n ≠ 1) :
    Tendsto (singleValued n) (cocompact ℂ) (𝓝 0) := by
  have h := (continuous_singleValued hn).tendsto' 0 0 (singleValued_zero n)
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def, ← mul_assoc, ← mul_pow, singleValued_inv_eq hn] using
    (h.comp tendsto_inv₀_cobounded).const_mul ((-1 : ℝ) ^ (n - 1))

/-- For n ≠ 1 the extension by zero at infinity is continuous on the Riemann sphere. -/
theorem continuous_singleValuedSphere {n : ℕ} (hn : n ≠ 1) :
    Continuous (singleValuedSphere n) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  simp only [singleValuedSphere_coe, singleValuedSphere_infty]
  exact ⟨tendsto_singleValued_cocompact hn, continuous_singleValued hn⟩

end
end TauCeti.Polylog
