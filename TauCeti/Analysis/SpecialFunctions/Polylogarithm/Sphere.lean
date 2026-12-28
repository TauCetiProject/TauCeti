/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.SingleValued
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity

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

open Filter Topology

namespace TauCeti.Polylog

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
@[fun_prop]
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
@[fun_prop]
theorem continuous_singleValuedSphere {n : ℕ} (hn : n ≠ 1) :
    Continuous (singleValuedSphere n) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  simp only [singleValuedSphere_coe, singleValuedSphere_infty]
  exact ⟨tendsto_singleValued_cocompact hn, continuous_singleValued hn⟩

end
end TauCeti.Polylog
