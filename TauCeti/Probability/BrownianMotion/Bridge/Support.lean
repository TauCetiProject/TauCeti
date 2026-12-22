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
import TauCeti.Probability.Distributions.Gaussian.ContinuousMap

/-!
# Full support of the standard Brownian bridge

The law `TauCeti.standardBrownianBridgeMeasure` of the standard Brownian bridge on the continuous
paths `C(unitInterval, ℝ)` is a centred Gaussian measure on this Banach space, and its topological
support is the closed subspace of all paths vanishing at both ends. So every open set of paths
that contains one path vanishing at both ends has positive probability.

The support of a centred Gaussian measure is a closed linear subspace containing the covariance
vectors of the measure, here the paths `t ↦ min s t - s t`. Second differences of these paths in
`s` along the grid `k / n` are the tent functions `t ↦ max 0 (1 - |n t - k|)`, and interpolation
by tent functions approximates every continuous path uniformly.

## Main results

* `TauCeti.isGaussian_standardBrownianBridgeMeasure`: the law is a Gaussian measure on
  `C(unitInterval, ℝ)`.
* `TauCeti.support_standardBrownianBridgeMeasure`: its support is `{x | x 0 = 0 ∧ x 1 = 0}`.
* `TauCeti.standardBrownianBridgeMeasure_pos_of_isOpen`: open sets that meet the support have
  positive measure.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped Topology

namespace TauCeti

/-- The standard Brownian bridge law is a Gaussian measure on the Banach space of continuous
paths. -/
instance isGaussian_standardBrownianBridgeMeasure : IsGaussian standardBrownianBridgeMeasure := by
  have h := (isGaussianProcess_eval_standardBrownianBridgeMeasure.hasGaussianLaw_continuousMap
    (X := fun x : C(I, ℝ) ↦ x)).isGaussian_map
  rwa [Measure.map_id'] at h

/-- The standard Brownian bridge law has mean zero, as a measure on the Banach space of continuous
paths. -/
@[simp]
theorem integral_id_standardBrownianBridgeMeasure :
    ∫ x, x ∂standardBrownianBridgeMeasure = 0 := by
  ext t
  rw [← ContinuousMap.evalCLM_apply ℝ t (∫ x, x ∂standardBrownianBridgeMeasure),
    ← ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
  simp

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

/-- The tent function of height `1` at the point `k / n` of the grid with mesh `1 / n`. -/
private def tent (n k : ℕ) : C(I, ℝ) := ⟨fun t ↦ max 0 (1 - |n * (t : ℝ) - k|), by fun_prop⟩

private lemma tent_apply (n k : ℕ) (t : I) : tent n k t = max 0 (1 - |n * (t : ℝ) - k|) := rfl

private lemma tent_nonneg (n k : ℕ) (t : I) : 0 ≤ tent n k t := le_max_left _ _

/-- A tent function is a second difference of the function `k ↦ min k u`. -/
private lemma tent_eq_second_difference (u k : ℝ) :
    max 0 (1 - |u - k|) = 2 * min k u - min (k - 1) u - min (k + 1) u := by
  grind

/-- The tent functions of a grid sum to one. -/
private lemma sum_tent (n : ℕ) (t : I) : ∑ k ∈ Finset.range (n + 1), tent n k t = 1 := by
  have h (m : ℕ) : ∑ k ∈ Finset.range m, tent n k t =
      min ((m : ℝ) - 1) (n * t) - min (m : ℝ) (n * t) + 1 := by
    have ht : 0 ≤ (n : ℝ) * t := mul_nonneg n.cast_nonneg t.property.1
    induction m with
    | zero => simp [ht]; grind
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, tent_apply, tent_eq_second_difference]
      push_cast
      grind
  have hn : (n : ℝ) * t ≤ n := mul_le_of_le_one_right n.cast_nonneg t.property.2
  rw [h]
  push_cast
  grind

/-- A tent function at an interior grid point is a second difference of covariance vectors. -/
private lemma tent_mem_support {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    tent n k ∈ IsGaussian.supportSubmodule integral_id_standardBrownianBridgeMeasure := by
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
  rw [tent_apply, tent_eq_second_difference, ← hmin, ← hmin, ← hmin]
  simp only [covPath, s, smul_apply, sub_apply, ContinuousMap.coe_mk,
    smul_eq_mul]
  ring

/-- The point `k / n` of `[0, 1]`, clamped when `n < k`. -/
private noncomputable def gridPoint (n k : ℕ) : I := projIcc 0 1 zero_le_one ((k : ℝ) / n)

private lemma coe_gridPoint {n k : ℕ} (hk : k ≤ n) : (gridPoint n k : ℝ) = k / n :=
  congrArg Subtype.val (projIcc_of_mem _
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) n.cast_nonneg⟩)

/-- Interpolation by tent functions on a fine grid approximates a continuous path uniformly. -/
private lemma exists_dist_sum_tent_lt (x : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      dist x (∑ k ∈ Finset.range (n + 1), x (gridPoint n k) • tent n k) < ε := by
  obtain ⟨δ, hδ, hx⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hnδ⟩ := Real.exists_nat_pos_inv_lt hδ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hn, ((ContinuousMap.dist_le (half_pos hε).le).2 fun t ↦ ?_).trans_lt
    (half_lt_self hε)⟩
  -- At each time the interpolation is an average of values of `x` at nearby times.
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |tent n k t * (x t - x (gridPoint n k))| ≤ tent n k t * (ε / 2) := fun k hk ↦ by
    rw [abs_mul, abs_of_nonneg (tent_nonneg n k t)]
    rcases (tent_nonneg n k t).eq_or_lt with h0 | h0
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left (hx ?_).le h0.le
    have h1 : |n * (t : ℝ) - k| < 1 := by
      rw [tent_apply] at h0
      grind
    have h2 : (t : ℝ) - k / n = (n * (t : ℝ) - k) / n := by field_simp
    rw [Subtype.dist_eq, Real.dist_eq, coe_gridPoint (Finset.mem_range_succ_iff.1 hk), h2,
      abs_div, abs_of_pos hn0]
    exact (div_lt_div_of_pos_right h1 hn0).trans (by rwa [one_div])
  have hxt : x t = ∑ k ∈ Finset.range (n + 1), tent n k t * x t := by
    rw [← Finset.sum_mul, sum_tent, one_mul]
  calc dist (x t) ((∑ k ∈ Finset.range (n + 1), x (gridPoint n k) • tent n k) t)
      = |∑ k ∈ Finset.range (n + 1), tent n k t * (x t - x (gridPoint n k))| := by
        rw [Real.dist_eq]
        nth_rw 1 [hxt]
        simp [mul_sub, Finset.sum_sub_distrib, mul_comm]
    _ ≤ ∑ k ∈ Finset.range (n + 1), tent n k t * (ε / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε / 2 := by rw [← Finset.sum_mul, sum_tent, one_mul]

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
  let S := IsGaussian.supportSubmodule integral_id_standardBrownianBridgeMeasure
  rw [← Measure.isClosed_support.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn, hdist⟩ := exists_dist_sum_tent_lt x hε
  refine ⟨_, (IsGaussian.mem_supportSubmodule integral_id_standardBrownianBridgeMeasure).1
    (S.sum_mem fun k hk ↦ ?_), hdist⟩
  -- The end terms vanish and the others are multiples of interior tents.
  have hkn := Finset.mem_range_succ_iff.1 hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : gridPoint n 0 = 0 := Subtype.ext (by simp [coe_gridPoint])
    simp [this, hx0]
  rcases hkn.eq_or_lt with rfl | hkn
  · have : gridPoint k k = 1 := Subtype.ext (by simp [coe_gridPoint, hn.ne'])
    simp [this, hx1]
  · exact S.smul_mem _ (tent_mem_support hk0 hkn)

/-- Every open set of paths containing a path that vanishes at both ends has positive probability
under the standard Brownian bridge law. -/
theorem standardBrownianBridgeMeasure_pos_of_isOpen {U : Set C(I, ℝ)} (hU : IsOpen U)
    {x : C(I, ℝ)} (hx : x ∈ U) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    0 < standardBrownianBridgeMeasure U :=
  (Measure.mem_support_iff_forall x).1
    (support_standardBrownianBridgeMeasure.symm ▸ ⟨hx0, hx1⟩) U (hU.mem_nhds hx)

end TauCeti
