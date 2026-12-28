/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.Unit.Complete
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.J1LogEDist
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Checks: Billingsley's complete metric on the unit interval

These examples check `TauCeti.Probability.Process.SkorokhodSpace.Unit.J1LogEDist`.

* On `D([0,1]; ℝ)`, Billingsley's two distances define the same topology, but only `j1LogEDist` is
  complete. So completeness is a property of the distance and not of the topology.
* The paths `1_{[0, 2⁻ⁿ)}`, which are Cauchy for the J1 metric and do not converge, are not Cauchy
  for `j1LogEDist`: any two distinct ones are at distance at least `log 2`. For large
  `m < n`, a time change that sends `2⁻ᵐ` to `2⁻ⁿ` can move all times very little, but it has a
  chord of slope `2ᵐ⁻ⁿ`.
* `D([0,1]; ℚ)` is not complete for `j1LogEDist`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  pp. 125–128, Example 12.2 and Theorems 12.1 and 12.2.
-/

open Set TauCeti.Cadlag TauCeti.CadlagUnit unitInterval
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SkorokhodUnitComplete

/-- Two distances with the same topology on `D([0,1]; ℝ)`, of which only the first is complete. -/
example :
    (j1LogPseudoEMetricSpace (E := ℝ)).toUniformSpace.toTopologicalSpace =
        UniformSpace.toTopologicalSpace ∧
      @CompleteSpace (CadlagUnit ℝ) j1LogPseudoEMetricSpace.toUniformSpace ∧
      ¬CompleteSpace (CadlagUnit ℝ) :=
  ⟨j1LogPseudoEMetricSpace_toTopologicalSpace,
    completeSpace_j1LogPseudoEMetricSpace_iff.2 inferInstance,
    fun h ↦ not_subsingleton ℝ (completeSpace_iff_subsingleton.1 h)⟩

/-- For `m ≠ n`, the paths `1_{[0, 2⁻ᵐ)}` and `1_{[0, 2⁻ⁿ)}` are at distance at least `log 2`. -/
theorem log_two_le_j1LogEDist_initialStep {m n : ℕ} (hmn : m ≠ n) :
    ENNReal.ofReal (Real.log 2) ≤
      j1LogEDist (restrictUnit 1 (initialStep m)) (restrictUnit 1 (initialStep n)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr, hfg⟩ := j1LogEDist_lt_iff.1 hc
  have hlog : ENNReal.ofReal (Real.log 2) ≤ 1 := ENNReal.ofReal_le_one.2 Real.log_two_le_one
  rcases le_total 1 c with h1 | h1
  · exact hlog.trans h1
  obtain ⟨u, hu⟩ := mem_range_toNNReal.2 (pow_le_one₀ zero_le (by norm_num) : (2⁻¹ : ℝ≥0) ^ m ≤ 1)
  obtain ⟨v, hv⟩ := mem_range_toNNReal.2 (pow_le_one₀ zero_le (by norm_num) : (2⁻¹ : ℝ≥0) ^ n ≤ 1)
  -- Below distance `1`, the time change sends one jump to the other.
  have hruv : r u = v := by
    refine (r.symm_apply_eq.1 (eq_of_forall_lt_iff fun t ↦ ?_)).symm
    have h : edist (if t < u then (1 : ℝ) else 0) (if r t < v then 1 else 0) < 1 := by
      simpa [← hu, ← hv] using (le_iSup _ t).trans_lt (hfg.trans_le h1)
    rw [r.lt_symm_apply]
    split_ifs at h with ht hrt hrt
    · exact iff_of_true hrt ht
    · simp at h
    · simp at h
    · exact iff_of_false hrt ht
  -- Its chord from `0` to that jump has slope `2ᵐ⁻ⁿ`.
  have hu0 : 0 < u := toNNReal_lt_toNNReal.1 (by rw [hu, toNNReal_zero]; positivity)
  have hr0 : r 0 = 0 := r.map_bot
  have hlogu : Real.log u = -(m * Real.log 2) := by
    rw [← coe_toNNReal, hu]
    simp
  have hlogv : Real.log v = -(n * Real.log 2) := by
    rw [← coe_toNNReal, hv]
    simp
  have hv0 : 0 < v := hruv ▸ hr0 ▸ r.strictMono hu0
  have hchord : Real.log (((r u : ℝ) - r 0) / ((u : ℝ) - (0 : I))) = -((n - m) * Real.log 2) := by
    rw [hruv, hr0, Icc.coe_zero, sub_zero, sub_zero, Real.log_div (Subtype.coe_ne_coe.2 hv0.ne')
      (Subtype.coe_ne_coe.2 hu0.ne'), hlogu, hlogv]
    ring
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((r.ofReal_abs_log_le_unitLogSlope 0 u).trans hr.le)
  have hmn' : (1 : ℝ) ≤ |(n : ℝ) - m| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.ofNat_inj.not.2 hmn.symm))
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hchord, abs_neg, abs_mul, abs_of_pos h2]
  exact le_mul_of_one_le_left h2.le hmn'

/-- The paths `1_{[0, 2⁻ⁿ)}` are not Cauchy for `j1LogEDist`. -/
example : ¬@CauchySeq _ _ j1LogPseudoEMetricSpace.toUniformSpace _
    fun n ↦ restrictUnit 1 (initialStep n) := by
  let := j1LogPseudoEMetricSpace (E := ℝ)
  intro h
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 h _ (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two))
  have hlt := hN N le_rfl _ N.le_succ
  rw [edist_j1LogPseudoEMetricSpace] at hlt
  exact (log_two_le_j1LogEDist_initialStep N.lt_succ_self.ne).not_gt hlt

/-- `D([0,1]; ℚ)` is not complete for `j1LogEDist`. -/
example : ¬@CompleteSpace (CadlagUnit ℚ) j1LogPseudoEMetricSpace.toUniformSpace := by
  rw [completeSpace_j1LogPseudoEMetricSpace_iff]
  intro h
  have hr := (completeSpace_iff_isComplete_range
    Rat.isUniformEmbedding_coe_real.isUniformInducing).1 h |>.isClosed.closure_eq
  rw [Rat.denseRange_cast.closure_range] at hr
  exact irrational_sqrt_two (hr ▸ mem_univ √2)

end TauCeti.Examples.SkorokhodUnitComplete
