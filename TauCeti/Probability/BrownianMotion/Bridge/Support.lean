/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.Distributions.Gaussian.Support
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.ContinuousMap.Interpolate

/-!
# Full support of the standard Brownian bridge

The law `TauCeti.standardBrownianBridgeMeasure` of the standard Brownian bridge on the continuous
paths `C(unitInterval, ℝ)` is a centred Gaussian measure on this Banach space, and its topological
support is the closed subspace of all paths vanishing at both ends. So every open set of paths
that contains one path vanishing at both ends has positive probability.

The support of a centred Gaussian measure is a closed linear subspace containing the covariance
vectors of the measure, here the paths `t ↦ min s t - s t`. Second differences of these paths in
`s` along the grid `k / n` are the tent functions `t ↦ max 0 (1 - |n t - k|)`, and linear
interpolation (`TauCeti.interpolate`), a combination of tent functions, approximates every
continuous path uniformly.

## Main results

* `TauCeti.support_standardBrownianBridgeMeasure`: the support of the law is
  `{x | x 0 = 0 ∧ x 1 = 0}`.
* `TauCeti.standardBrownianBridgeMeasure_pos_of_isOpen`: open sets that meet the support have
  positive measure.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped Topology

namespace TauCeti

/-- The path `t ↦ min s t - s t`, the covariance vector of the evaluation at `s` under the standard
Brownian bridge law. -/
private def covPath (s : I) : C(I, ℝ) := ⟨fun t ↦ min (s : ℝ) t - s * t, by fun_prop⟩

private lemma covPath_mem_support (s : I) :
    covPath s ∈ IsGaussian.supportSubmodule integral_id_standardBrownianBridgeMeasure := by
  rw [IsGaussian.mem_supportSubmodule]
  have h := IsGaussian.integral_dual_smul_id_mem_support
    (μ := standardBrownianBridgeMeasure) integral_id_standardBrownianBridgeMeasure
    (ContinuousMap.evalCLM ℝ s)
  convert h using 1
  ext t
  rw [← ContinuousMap.evalCLM_apply ℝ t (∫ x, _ ∂standardBrownianBridgeMeasure),
    ← ContinuousLinearMap.integral_comp_comm _ (IsGaussian.integrable_dual_smul_id _ _)]
  have hL2 (u : I) : MemLp (fun x : C(I, ℝ) ↦ x u) 2 standardBrownianBridgeMeasure :=
    (isGaussianProcess_eval_standardBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two
  have hcov := covariance_eval_standardBrownianBridgeMeasure s t
  rw [covariance_eq_sub (hL2 s) (hL2 t)] at hcov
  simpa [covPath] using hcov.symm

/-- A tent function at an interior grid point is a second difference of covariance vectors. -/
private lemma hatFunction_mem_support {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (⟨fun t ↦ hatFunction (n * t - k), by fun_prop⟩ : C(I, ℝ)) ∈
      IsGaussian.supportSubmodule integral_id_standardBrownianBridgeMeasure := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  let S := IsGaussian.supportSubmodule integral_id_standardBrownianBridgeMeasure
  let s (j : ℝ) (h0 : 0 ≤ j) (h1 : j ≤ n) : I := ⟨j / n, by positivity, (div_le_one hn).2 h1⟩
  have hmem : (n : ℝ) • ((2 : ℝ) • covPath (s k (by linarith) (by linarith)) -
      covPath (s (k - 1) (by linarith) (by linarith)) -
      covPath (s (k + 1) (by linarith) (by linarith))) ∈ S :=
    S.smul_mem _ (S.sub_mem (S.sub_mem (S.smul_mem _ (covPath_mem_support _))
      (covPath_mem_support _)) (covPath_mem_support _))
  convert hmem using 1
  ext t
  have hmin (j : ℝ) : (n : ℝ) * min (j / n) t = min j (n * t) := by
    rw [mul_min_of_nonneg _ _ hn.le, mul_div_cancel₀ j hn.ne']
  rw [ContinuousMap.coe_mk, hatFunction_sub_eq_min, ← hmin, ← hmin, ← hmin]
  simp only [covPath, s, smul_apply, sub_apply, ContinuousMap.coe_mk, smul_eq_mul]
  ring

/-- The linear interpolation of values that vanish at both ends lies in the support: it is a
combination of interior tent functions. -/
private lemma interpolate_mem_support {n : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) (hn : f n = 0) :
    interpolate n f ∈ standardBrownianBridgeMeasure.support := by
  have hsum : interpolate n f = ∑ k ∈ Finset.range (n + 1),
      f k • (⟨fun t ↦ hatFunction (n * t - k), by fun_prop⟩ : C(I, ℝ)) := by
    ext t
    simp [interpolate_apply]
  rw [← IsGaussian.mem_supportSubmodule integral_id_standardBrownianBridgeMeasure, hsum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [h0]
  rcases (Finset.mem_range_succ_iff.1 hk).eq_or_lt with rfl | hkn
  · simp [hn]
  · exact Submodule.smul_mem _ _ (hatFunction_mem_support hk0 hkn)

/-- **Full support of the standard Brownian bridge.** The topological support of the standard
Brownian bridge law on `C(unitInterval, ℝ)` is the closed subspace of paths that vanish at both
ends. -/
@[simp]
theorem support_standardBrownianBridgeMeasure :
    standardBrownianBridgeMeasure.support = {x : C(I, ℝ) | x 0 = 0 ∧ x 1 = 0} := by
  refine Subset.antisymm (fun x hx ↦
    ⟨Measure.eqOn_support_of_ae_eq (by fun_prop) continuous_zero
      ae_eval_zero_standardBrownianBridgeMeasure hx,
    Measure.eqOn_support_of_ae_eq (by fun_prop) continuous_zero
      ae_eval_one_standardBrownianBridgeMeasure hx⟩) fun x ⟨hx0, hx1⟩ ↦ ?_
  rw [← Measure.isClosed_support.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hdist, hn⟩ := (((Metric.tendsto_nhds.1 (tendsto_interpolate x)) ε hε).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨_, interpolate_mem_support ?_ ?_, by rwa [dist_comm]⟩
  · simpa using hx0
  · simpa [hn.ne'] using hx1

/-- Every open set of paths containing a path that vanishes at both ends has positive probability
under the standard Brownian bridge law. -/
theorem standardBrownianBridgeMeasure_pos_of_isOpen {U : Set C(I, ℝ)} (hU : IsOpen U)
    {x : C(I, ℝ)} (hx : x ∈ U) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    0 < standardBrownianBridgeMeasure U :=
  (Measure.mem_support_iff_forall x).1
    (support_standardBrownianBridgeMeasure.symm ▸ ⟨hx0, hx1⟩) U (hU.mem_nhds hx)

end TauCeti
