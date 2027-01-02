/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SherringtonKirkpatrick.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gaussian.SupLipschitz

/-!
# Concentration of the free energy of mixed `p`-spin models

Let `Z_N` be the partition function of a mixed `p`-spin model on `N` sites with covariance function
`ξ`, whose external fields are independent with law `κ`. This file bounds the fluctuations of
`log Z_N` about its mean `N F_N`.

## Main results

* `TauCeti.SherringtonKirkpatrick.abs_log_partitionFunction_sub_le`: `log Z` changes by at most
  `∑ i, |h i - h' i|` when the external fields `h` are replaced by `h'`.
* `TauCeti.SherringtonKirkpatrick.memLp_log_partitionFunction_iff`: on a nonempty set of sites, for
  `p < ∞`, `log Z` is in `Lᵖ` if and only if the external fields are.
* `TauCeti.SherringtonKirkpatrick.evariance_log_partitionFunction_le`:
  `Var (log Z_N) ≤ N (ξ(1) + Var κ)`, and
  `TauCeti.SherringtonKirkpatrick.variance_log_partitionFunction_le`, the same with real variances.
* `TauCeti.SherringtonKirkpatrick.tendsto_eLpNorm_log_partitionFunction_div_sub_freeEnergy`:
  if the external fields have a finite first moment, then `E |(1/N) log Z_N - F_N| → 0`.

## Implementation notes

The variance bound is the Efron–Stein inequality for the energies and the `N` external fields.
Given the external fields, `log Z_N` has variance at most `N ξ(1)`, the variance of each energy.
Given everything but the field `h i`, it is a `1`-Lipschitz function of `h i`.

If the external fields only have a first moment, replace `h i` by `0` unless `-K < h i ≤ K`. This
changes `(1/N) log Z_N` by at most the mean over `i` of the changes of `h i`, and the new fields are
bounded.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 1.2, Theorem 1.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.SherringtonKirkpatrick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing the external fields `h` by `h'` changes `log Z` by at most `∑ i, |h i - h' i|`. -/
theorem abs_log_partitionFunction_sub_le (H : EuclideanSpace ℝ (ι → Bool)) (h h' : ι → ℝ) :
    |Real.log (partitionFunction (H, h)) - Real.log (partitionFunction (H, h'))| ≤
      ∑ i, |h i - h' i| := by
  simp only [partitionFunction_def]
  refine abs_le.2 (Finset.log_sum_exp_sub_log_sum_exp_mem_Icc _ Finset.univ_nonempty
    fun x _ ↦ abs_le.1 ?_)
  have hx : exponent (H, h) x - exponent (H, h') x = ∑ i, (h i - h' i) * spin x i := by
    simp only [exponent_def, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_spin, mul_one]

/-- `log Z` is at most its value without external fields, up to `∑ i, |h i|`. -/
private theorem abs_log_partitionFunction_le (H : EuclideanSpace ℝ (ι → Bool)) (h : ι → ℝ) :
    |Real.log (partitionFunction (H, h))| ≤
      |Real.log (partitionFunction (H, 0))| + ∑ i, |h i| := by
  have h1 := (abs_sub_abs_le_abs_sub _ _).trans (abs_log_partitionFunction_sub_le H h 0)
  simp only [Pi.zero_apply, sub_zero] at h1
  linarith

/-- `log Z` as the logarithm of a weighted sum of exponentials of the energies. -/
private theorem log_partitionFunction_eq (h : ι → ℝ) (H : EuclideanSpace ℝ (ι → Bool)) :
    Real.log (partitionFunction (H, h)) =
      Real.log (∑ x, Real.exp (∑ i, h i * spin x i) * Real.exp (H x)) := by
  simp only [partitionFunction_def, exponent_def, Real.exp_add, mul_comm]

omit [DecidableEq ι] in
/-- Each energy has variance at most `N ξ(1)`. -/
private theorem energyCovariance_self_le (ξ : Mixture) (x : ι → Bool) :
    energyCovariance ξ ι x x ≤ (Fintype.card ι * ξ.covarianceFunction 1).toNNReal := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · simp

/-- For fixed external fields, `log Z` is in every `Lᵖ`, `p < ∞`. -/
private theorem memLp_log_partitionFunction_left (ξ : Mixture) (h : ι → ℝ) (p : ℝ≥0) :
    MemLp (fun H ↦ Real.log (partitionFunction (H, h))) p
      (multivariateGaussian 0 (energyCovariance ξ ι)) := by
  have hlip := Finset.univ.lipschitzWith_log_sum_mul_exp fun x _ ↦
    (Real.exp_pos (∑ i, h i * spin x i)).le
  have hH : MemLp id p (multivariateGaussian 0 (energyCovariance ξ ι)) :=
    IsGaussian.memLp_id _ p ENNReal.coe_ne_top
  simpa only [log_partitionFunction_eq, id_eq] using
    hlip.comp_memLp_of_isFiniteMeasure (memLp_pi_iff.2 fun x ↦ hH.eval_piLp x)

omit [DecidableEq ι] in
private theorem memLp_sum_abs {κ : Measure ℝ} [IsFiniteMeasure κ] {p : ℝ≥0∞} (hκ : MemLp id p κ) :
    MemLp (fun h : ι → ℝ ↦ ∑ i, |h i|) p (Measure.pi fun _ ↦ κ) :=
  memLp_finsetSum _ fun _ _ ↦
    memLp_comp_eval (f := fun x : ℝ ↦ |x|) (fun _ ↦ κ) (fun _ _ ↦ inferInstance) hκ.abs

/-- `log Z` is in `Lᵖ` under the disorder law if the external fields are, for `p < ∞`. -/
theorem memLp_log_partitionFunction (ξ : Mixture) {κ : Measure ℝ} [IsFiniteMeasure κ]
    {p : ℝ≥0} (hκ : MemLp id p κ) :
    MemLp (fun ω ↦ Real.log (partitionFunction ω)) p (disorderLaw ξ κ ι) := by
  rw [disorderLaw_def]
  exact (((memLp_log_partitionFunction_left ξ 0 p).abs.comp_fst _).add
    ((memLp_sum_abs hκ).comp_snd _)).mono continuous_log_partitionFunction.aestronglyMeasurable
    (.of_forall fun ω ↦ (abs_log_partitionFunction_le ω.1 ω.2).trans (le_abs_self _))

/-- Each external field is at most `|log Z|`, up to the energies. -/
private theorem abs_le_abs_log_partitionFunction_add (ω : Disorder ι) (i : ι) :
    |ω.2 i| ≤ |Real.log (partitionFunction ω)| + ∑ x, |ω.1 x| := by
  -- the spins with the signs of the external fields
  let x (j : ι) : Bool := decide (ω.2 j < 0)
  have hx (j : ι) : ω.2 j * spin x j = |ω.2 j| := by
    by_cases h : ω.2 j < 0
    · simp [x, h, abs_of_neg h]
    · simp [x, h, abs_of_nonneg (not_lt.1 h)]
  have h1 : exponent ω x ≤ Real.log (partitionFunction ω) := by
    rw [Real.le_log_iff_exp_le (partitionFunction_pos ω), partitionFunction_def]
    exact Finset.single_le_sum (f := fun x ↦ Real.exp (exponent ω x))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ x)
  have h2 := Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω.2 j)) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum (fun x _ ↦ abs_nonneg (ω.1 x)) (Finset.mem_univ x)
  simp only [exponent_def, hx] at h1
  linarith [neg_abs_le (ω.1 x), le_abs_self (Real.log (partitionFunction ω))]

/-- **The moments of `log Z`.** On a nonempty set of sites, `log Z` is in `Lᵖ` under the disorder
law if and only if the external fields are, for `p < ∞`. -/
theorem memLp_log_partitionFunction_iff [Nonempty ι] (ξ : Mixture) {κ : Measure ℝ}
    [IsFiniteMeasure κ] {p : ℝ≥0} :
    MemLp (fun ω ↦ Real.log (partitionFunction ω)) p (disorderLaw ξ κ ι) ↔ MemLp id p κ := by
  refine ⟨fun h ↦ ?_, memLp_log_partitionFunction ξ⟩
  rcases eq_or_ne κ 0 with rfl | hκ0
  · simp
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [disorderLaw_def] at h
  have hE : MemLp (fun ω : Disorder ι ↦ ∑ x, |ω.1 x|) p
      ((multivariateGaussian 0 (energyCovariance ξ ι)).prod (Measure.pi fun _ ↦ κ)) := by
    have hH : MemLp id p (multivariateGaussian 0 (energyCovariance ξ ι)) :=
      IsGaussian.memLp_id _ p ENNReal.coe_ne_top
    exact memLp_finsetSum _ fun x _ ↦ ((hH.eval_piLp x).comp_fst _).abs
  have hi : MemLp (fun ω : Disorder ι ↦ ω.2 i) p
      ((multivariateGaussian 0 (energyCovariance ξ ι)).prod (Measure.pi fun _ ↦ κ)) :=
    (h.abs.add hE).mono (by fun_prop) (.of_forall fun ω ↦
      (abs_le_abs_log_partitionFunction_add ω i).trans (le_abs_self _))
  exact memLp_of_memLp_comp_eval (fun _ ↦ κ) (fun _ _ ↦ hκ0)
    (hi.of_comp_snd (f := fun h : ι → ℝ ↦ h i) (IsProbabilityMeasure.ne_zero _))

/-- For fixed energies, the variance of `log Z` over the external fields is at most `N Var κ`. -/
private theorem variance_log_partitionFunction_right_le {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (hκ : MemLp id 2 κ) (H : EuclideanSpace ℝ (ι → Bool)) :
    MemLp (fun h ↦ Real.log (partitionFunction (H, h))) 2 (Measure.pi fun _ : ι ↦ κ) ∧
      Var[fun h ↦ Real.log (partitionFunction (H, h)); Measure.pi fun _ : ι ↦ κ] ≤
        Fintype.card ι * Var[id; κ] := by
  have hcont : Continuous fun h : ι → ℝ ↦ Real.log (partitionFunction (H, h)) :=
    continuous_log_partitionFunction.comp (continuous_const.prodMk continuous_id)
  have hL : MemLp (fun h ↦ Real.log (partitionFunction (H, h))) 2 (Measure.pi fun _ : ι ↦ κ) := by
    refine ((memLp_const |Real.log (partitionFunction (H, 0))|).add (memLp_sum_abs hκ)).mono
      hcont.aestronglyMeasurable (.of_forall fun h ↦
        (abs_log_partitionFunction_le H h).trans (le_abs_self _))
  refine ⟨hL, (Probability.variance_pi_le_sum_integral_variance (fun _ ↦ κ) hcont.measurable
    hL).trans ?_⟩
  have hi (i : ι) : ∫ h, Var[fun t ↦ Real.log (partitionFunction (H, Function.update h i t)); κ]
      ∂(Measure.pi fun _ : ι ↦ κ) ≤ Var[id; κ] := by
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ variance_nonneg _ _)
      (integrable_const Var[id; κ]) (.of_forall fun h ↦ ?_)).trans_eq (by simp)
    have hlip : LipschitzWith 1 fun t ↦ Real.log (partitionFunction (H, Function.update h i t)) :=
      .of_dist_le_mul fun s t ↦ by
        refine (abs_log_partitionFunction_sub_le H _ _).trans_eq ?_
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp [Real.dist_eq]
    simpa using hlip.variance_comp_le hκ
  exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by simp)

/-- **The variance of the free energy.** The variance of `log Z` is at most `N (ξ(1) + Var κ)`,
where `N` is the number of sites. Here the variances are in `[0, ∞]`. -/
theorem evariance_log_partitionFunction_le (ξ : Mixture) (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    evariance (fun ω ↦ Real.log (partitionFunction ω)) (disorderLaw ξ κ ι) ≤
      Fintype.card ι * (ENNReal.ofReal (ξ.covarianceFunction 1) + evariance id κ) := by
  have hξ : 0 ≤ ξ.covarianceFunction 1 := ξ.covarianceFunction_nonneg zero_le_one
  have h1 (h : ι → ℝ) : evariance (fun H ↦ Real.log (partitionFunction (H, h)))
      (multivariateGaussian 0 (energyCovariance ξ ι)) ≤
        Fintype.card ι * ENNReal.ofReal (ξ.covarianceFunction 1) := by
    rw [← (memLp_log_partitionFunction_left ξ h 2).ofReal_variance_eq,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [log_partitionFunction_eq]
    exact (Probability.variance_log_sum_mul_exp_multivariateGaussian_le 0
      (energyCovariance_self_le ξ) fun x ↦ (Real.exp_pos _).le).trans_eq
      (Real.coe_toNNReal _ (by positivity))
  have h2 (H : EuclideanSpace ℝ (ι → Bool)) :
      evariance (fun h ↦ Real.log (partitionFunction (H, h))) (Measure.pi fun _ : ι ↦ κ) ≤
        Fintype.card ι * evariance id κ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [evariance, Measure.pi_of_empty _ (0 : ι → ℝ)]
    by_cases hκ : MemLp id 2 κ; swap
    · rw [evariance_eq_top aestronglyMeasurable_id hκ, ENNReal.mul_top (by simp)]
      exact le_top
    obtain ⟨hL, hV⟩ := variance_log_partitionFunction_right_le hκ H
    rw [← hL.ofReal_variance_eq, ← hκ.ofReal_variance_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hV
  rw [disorderLaw_def]
  refine (Probability.evariance_prod_le
    (continuous_log_partitionFunction (ι := ι)).aestronglyMeasurable).trans ?_
  refine (add_le_add (lintegral_mono h2) (lintegral_mono h1)).trans_eq ?_
  simp only [lintegral_const, measure_univ, mul_one]
  rw [mul_add, add_comm]

/-- **The variance of the free energy**, with real variances: `Var (log Z) ≤ N (ξ(1) + Var κ)`. If
the external fields have no second moment, both variances are `∞`, hence `0` as real numbers. -/
theorem variance_log_partitionFunction_le (ξ : Mixture) (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    Var[fun ω ↦ Real.log (partitionFunction ω); disorderLaw ξ κ ι] ≤
      Fintype.card ι * (ξ.covarianceFunction 1 + Var[id; κ]) := by
  have hξ : 0 ≤ ξ.covarianceFunction 1 := ξ.covarianceFunction_nonneg zero_le_one
  have hV := variance_nonneg id κ
  have h := evariance_log_partitionFunction_le (ι := ι) ξ κ
  by_cases hκ : MemLp id 2 κ
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rwa [← hκ.ofReal_variance_eq, ← ENNReal.ofReal_add hξ hV, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using h)
  · rw [variance_of_not_memLp continuous_log_partitionFunction.aestronglyMeasurable
      (mt (memLp_log_partitionFunction_iff ξ (p := 2)).1 hκ)]
    positivity

/-- The mean of a sum over the sites of a function of the external field. -/
private theorem integrable_and_integral_sum_field (ξ : Mixture) {κ : Measure ℝ}
    [IsProbabilityMeasure κ] {g : ℝ → ℝ} (hg : Integrable g κ) :
    Integrable (fun ω : Disorder ι ↦ ∑ i, g (ω.2 i)) (disorderLaw ξ κ ι) ∧
      ∫ ω : Disorder ι, ∑ i, g (ω.2 i) ∂disorderLaw ξ κ ι = Fintype.card ι * ∫ x, g x ∂κ := by
  have hi (i : ι) : Integrable (fun ω : Disorder ι ↦ g (ω.2 i)) (disorderLaw ξ κ ι) := by
    rw [disorderLaw_def]
    exact (integrable_comp_eval (i := i) hg).comp_snd _
  refine ⟨integrable_finsetSum _ fun i _ ↦ hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  have e (i : ι) : ∫ ω : Disorder ι, g (ω.2 i) ∂disorderLaw ξ κ ι = ∫ x, g x ∂κ := by
    rw [disorderLaw_def, integral_fun_snd fun h : ι → ℝ ↦ g (h i),
      integral_comp_eval hg.aestronglyMeasurable]
    simp
  simp [e]

/-- The variance bound for truncated external fields: `h i` is replaced by `0` unless
`-K < h i ≤ K`. -/
private theorem memLp_and_variance_log_partitionFunction_truncation_le (ξ : Mixture)
    (κ : Measure ℝ) [IsProbabilityMeasure κ] (K : ℝ) :
    MemLp (fun ω : Disorder ι ↦ Real.log (partitionFunction
      (ω.1, fun i ↦ (Set.Ioc (-K) K).indicator id (ω.2 i)))) 2 (disorderLaw ξ κ ι) ∧
    Var[fun ω : Disorder ι ↦ Real.log (partitionFunction
      (ω.1, fun i ↦ (Set.Ioc (-K) K).indicator id (ω.2 i))); disorderLaw ξ κ ι] ≤
      Fintype.card ι * (ξ.covarianceFunction 1 + K ^ 2) := by
  let c : ℝ → ℝ := (Set.Ioc (-K) K).indicator id
  have hc : Measurable c := measurable_id.indicator measurableSet_Ioc
  let κ' := κ.map c
  have : IsProbabilityMeasure κ' :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hκ' : ∀ᵐ x ∂κ', id x ∈ Set.Icc (-|K|) |K| := by
    refine (ae_map_iff hc.aemeasurable measurableSet_Icc).2 (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioc (-K) K
    · simpa [c, hx] using ⟨(neg_le_neg (le_abs_self K)).trans hx.1.le, hx.2.trans (le_abs_self K)⟩
    · simp [c, hx]
  let T (ω : Disorder ι) : Disorder ι := (ω.1, fun i ↦ c (ω.2 i))
  have hT : MeasurePreserving T (disorderLaw ξ κ ι) (disorderLaw ξ κ' ι) := by
    simp only [disorderLaw_def]
    exact (MeasurePreserving.id _).prod
      (measurePreserving_pi _ _ fun _ ↦ hc.measurePreserving κ)
  refine ⟨(memLp_log_partitionFunction ξ (p := 2)
    (memLp_of_bounded hκ' (by fun_prop) 2)).comp_measurePreserving hT, ?_⟩
  refine (hT.variance_fun_comp continuous_log_partitionFunction.measurable.aemeasurable).trans_le
    ((variance_log_partitionFunction_le ξ κ').trans ?_)
  have hv := variance_le_sq_of_bounded hκ' aemeasurable_id
  rw [show (|K| - -|K|) / 2 = |K| by ring, sq_abs] at hv
  gcongr

/-- A bound for the fluctuations of `log Z` that uses no second moment of the external fields. -/
private theorem integral_abs_log_partitionFunction_sub_le (ξ : Mixture) (κ : Measure ℝ)
    [IsProbabilityMeasure κ] (K : ℝ) :
    ∫ ω, |Real.log (partitionFunction ω) - ∫ ω', Real.log (partitionFunction ω') ∂disorderLaw ξ κ ι|
        ∂disorderLaw ξ κ ι ≤
      2 * (Fintype.card ι * ∫ x, ‖(Set.Ioc (-K) K).indicator id x - id x‖ ∂κ) +
        2 * √(Fintype.card ι * (ξ.covarianceFunction 1 + K ^ 2)) := by
  let X (ω : Disorder ι) : ℝ := Real.log (partitionFunction ω)
  obtain ⟨hY, hV⟩ := memLp_and_variance_log_partitionFunction_truncation_le (ι := ι) ξ κ K
  have h3 := (integral_abs_sub_integral_le_sqrt_variance hY).trans (Real.sqrt_le_sqrt hV)
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- without sites there is no field to truncate
    have e (ω : Disorder ι) : (ω.1, fun i ↦ (Set.Ioc (-K) K).indicator id (ω.2 i)) = ω :=
      Prod.ext rfl (Subsingleton.elim _ _)
    simpa [e] using h3
  by_cases hκ : Integrable id κ; swap
  · -- then `log Z` is not integrable, and the left side is `0`
    have hX : ¬ Integrable X (disorderLaw ξ κ ι) := fun h ↦ hκ (memLp_one_iff_integrable.1
      ((memLp_log_partitionFunction_iff ξ (p := 1)).1 (memLp_one_iff_integrable.2 h)))
    have hX' : ¬ Integrable (fun ω ↦ |X ω|) (disorderLaw ξ κ ι) := by
      simpa only [← Real.norm_eq_abs, X,
        integrable_norm_iff continuous_log_partitionFunction.aestronglyMeasurable] using hX
    simp only [integral_undef hX, X, sub_zero, integral_undef hX']
    positivity
  have hX : Integrable X (disorderLaw ξ κ ι) :=
    memLp_one_iff_integrable.1 (memLp_log_partitionFunction ξ (p := 1)
      (memLp_one_iff_integrable.2 hκ))
  let Y (ω : Disorder ι) : ℝ :=
    Real.log (partitionFunction (ω.1, fun i ↦ (Set.Ioc (-K) K).indicator id (ω.2 i)))
  have hY1 : Integrable Y (disorderLaw ξ κ ι) := hY.integrable one_le_two
  obtain ⟨hDi, hD⟩ := integrable_and_integral_sum_field (ι := ι) ξ
    ((hκ.indicator measurableSet_Ioc).sub hκ).norm
  have h1 : ∫ ω, |X ω - Y ω| ∂disorderLaw ξ κ ι ≤
      Fintype.card ι * ∫ x, ‖(Set.Ioc (-K) K).indicator id x - id x‖ ∂κ :=
    (integral_mono (hX.sub hY1).abs hDi fun ω ↦ (abs_log_partitionFunction_sub_le _ _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _)).trans_eq hD
  -- the mean deviation of `X` from its mean is at most twice that from the mean of `Y`
  let m : ℝ := ∫ ω, Y ω ∂disorderLaw ξ κ ι
  have h4 := setIntegral_norm_sub_setAverage_le_two_mul (measure_ne_top (disorderLaw ξ κ ι) .univ)
    hX.integrableOn m
  have h5 := (hX.sub hY1).integral_norm_add_le (hY1.sub (integrable_const m))
  simp only [Measure.restrict_univ, average_eq_integral, Real.norm_eq_abs] at h4
  simp only [Pi.sub_apply, sub_add_sub_cancel, Real.norm_eq_abs] at h5
  linarith

/-- The bound `integral_abs_log_partitionFunction_sub_le`, divided by the number of sites. -/
private theorem integral_norm_log_partitionFunction_div_sub_freeEnergy_le (ξ : Mixture)
    (κ : Measure ℝ) [IsProbabilityMeasure κ] (K : ℝ) (N : ℕ) :
    ∫ ω, ‖Real.log (partitionFunction ω) / N - freeEnergy ξ κ N‖ ∂disorderLaw ξ κ (Fin N) ≤
      2 * ∫ x, ‖(Set.Ioc (-K) K).indicator id x - id x‖ ∂κ +
        2 * √((ξ.covarianceFunction 1 + K ^ 2) / N) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [freeEnergy_def] using integral_nonneg fun _ ↦ abs_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := integral_abs_log_partitionFunction_sub_le (ι := Fin N) ξ κ K
  have e (ω : Disorder (Fin N)) : ‖Real.log (partitionFunction ω) / N - freeEnergy ξ κ N‖ =
      |Real.log (partitionFunction ω) -
        ∫ ω', Real.log (partitionFunction ω') ∂disorderLaw ξ κ (Fin N)| / N := by
    rw [freeEnergy_def, ← sub_div, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  simp only [e, integral_div, Fintype.card_fin] at h ⊢
  rw [div_le_iff₀ hN']
  refine h.trans_eq ?_
  have hs : √((ξ.covarianceFunction 1 + K ^ 2) / N) * N =
      √(N * (ξ.covarianceFunction 1 + K ^ 2)) := by
    rw [← Real.sqrt_sq hN'.le, ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN'.le]
    congr 1
    field_simp
  rw [add_mul, mul_assoc 2 (√_), hs]
  ring

/-- **The free energy concentrates.** If the external fields have a finite first moment, then
`(1/N) log Z_N - F_N` tends to `0` in `L¹`, that is, `E |(1/N) log Z_N - F_N| → 0`. -/
theorem tendsto_eLpNorm_log_partitionFunction_div_sub_freeEnergy (ξ : Mixture) {κ : Measure ℝ}
    [IsProbabilityMeasure κ] (hκ : Integrable id κ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ Real.log (partitionFunction ω) / N - freeEnergy ξ κ N) 1
      (disorderLaw ξ κ (Fin N))) atTop (𝓝 0) := by
  have hint : Tendsto (fun N : ℕ ↦ ∫ ω, ‖Real.log (partitionFunction ω) / N - freeEnergy ξ κ N‖
      ∂disorderLaw ξ κ (Fin N)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun N ↦
      ha.trans_le (integral_nonneg fun _ ↦ norm_nonneg _), fun ε hε ↦ ?_⟩
    have hcov : AECover κ atTop fun K : ℝ ↦ Set.Ioc (-K) K :=
      aecover_Ioc tendsto_neg_atTop_atBot tendsto_id
    obtain ⟨K, hK⟩ := ((hcov.tendsto_integral_norm_indicator_sub hκ).eventually_lt_const
      (by positivity : (0 : ℝ) < ε / 4)).exists
    have hlim : Tendsto (fun N : ℕ ↦ √((ξ.covarianceFunction 1 + K ^ 2) / N)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (ξ.covarianceFunction 1 + K ^ 2)).sqrt
    filter_upwards [hlim.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)] with N hN
    linarith [integral_norm_log_partitionFunction_div_sub_freeEnergy_le ξ κ K N]
  have h := ENNReal.tendsto_ofReal hint
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun N ↦ ?_
  have hX : Integrable (fun ω ↦ Real.log (partitionFunction ω)) (disorderLaw ξ κ (Fin N)) :=
    memLp_one_iff_integrable.1 (memLp_log_partitionFunction ξ (p := 1)
      (memLp_one_iff_integrable.2 hκ))
  have hY : Integrable (fun ω ↦ Real.log (partitionFunction ω) / N - freeEnergy ξ κ N)
      (disorderLaw ξ κ (Fin N)) := (hX.div_const _).sub (integrable_const _)
  rw [hY.eLpNorm_one_eq_ofReal_integral_norm]

end TauCeti.SherringtonKirkpatrick
