/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic normality of studentized statistics and normal confidence intervals

Let `X i` be real random variables on probability spaces `(Ω i, μ i)` converging in distribution
along an arbitrary filter `l` to a centred Gaussian law `N(0, v)` with `v > 0`, and let `V i` be
estimators of the variance converging in probability to `v`.

* **Studentization** (`MeasureTheory.TendstoInDistribution.div_sqrt_of_tendstoInProbability`): when
  each `V i` is almost everywhere measurable, `X i / √(V i)` converges in distribution to the
  standard normal law `N(0, 1)`.
* **Asymptotic normal confidence intervals**
  (`MeasureTheory.TendstoInDistribution.tendsto_measure_abs_le_mul_sqrt_of_tendstoInProbability`
  and its rescaled estimator form
  `MeasureTheory.TendstoInDistribution.tendsto_measure_abs_sub_le_mul_sqrt_div_of_tendstoInProbability`):
  for every real `z`, the coverage probability `μ i {|X i| ≤ z √(V i)}` tends to the standard
  normal mass `N(0, 1)([-z, z])`, with no measurability assumption on `V i` and no countability
  assumption on `l`. For rescaled estimators `√(s i) (A i - θ) → N(0, v)`, eventual positivity
  `0 < s i` follows automatically from convergence to a nondegenerate Gaussian law, giving
  `μ i {|A i - θ| ≤ z √(V i / s i)} → N(0, 1)([-z, z])`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §2.2,
  Theorem 2.7 and Lemma 2.8.
-/

public section

open Filter ProbabilityTheory TauCeti TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}

/-- **Asymptotic normality of a studentized variable.** If `X i → Z` in distribution where `Z` has
a nondegenerate centred Gaussian law `N(0, v)` (`v ≠ 0`), and `V i → v` in probability with each
`V i` almost everywhere measurable, then `X i / √(V i)` converges in distribution to any standard
normal variable `Y`, along any filter and on varying probability spaces. -/
theorem TendstoInDistribution.div_sqrt_of_tendstoInProbability
    {Ω'' : Type*} [MeasurableSpace Ω''] {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {X V : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {Y : Ω'' → ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X l Z μ μ') (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV_meas : ∀ i, AEMeasurable (V i) (μ i))
    (hV : TendstoInProbability μ V l (v : ℝ))
    (hY : HasLaw Y (gaussianReal 0 1) μ'') :
    TendstoInDistribution (fun i ω ↦ X i ω / √(V i ω)) l Y μ μ'' := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hdiv := hX.div_of_tendstoInProbability
    (fun i ↦ Real.continuous_sqrt.measurable.comp_aemeasurable (hV_meas i))
    (hV.continuousAt_comp Real.continuous_sqrt.continuousAt) hs.ne'
  have hmap : μ'.map (fun ω ↦ Z ω / √(v : ℝ)) = μ''.map Y := by
    have hdiv_eq : (fun ω ↦ Z ω / √(v : ℝ)) = (fun x ↦ (√(v : ℝ))⁻¹ * x) ∘ Z := by
      ext ω
      rw [Function.comp_apply, div_eq_inv_mul]
    rw [hdiv_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq,
      gaussianReal_map_const_mul, mul_zero, hY.map_eq]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt v.coe_nonneg]
    exact inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hv)
  exact hdiv.congr_map hdiv.forall_aemeasurable hY.aemeasurable (.of_forall fun _ ↦ rfl) hmap

/-- **Asymptotic coverage of a plug-in normal confidence interval.** If `X i → Z` in distribution
where `Z` has a nondegenerate centred Gaussian law `N(0, v)` (`v ≠ 0`), and `V i → v` in
probability, then for every real `z` the probability `μ i {|X i| ≤ z √(V i)}` converges to
`N(0, 1)([-z, z])`, along any filter and on varying probability spaces. No measurability of `V i`
is required. For `z < 0` the limit is `0`. -/
theorem TendstoInDistribution.tendsto_measure_abs_le_mul_sqrt_of_tendstoInProbability
    {X V : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X l Z μ μ') (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV : TendstoInProbability μ V l (v : ℝ)) (z : ℝ) :
    Tendsto (fun i ↦ μ i {ω | |X i ω| ≤ z * √(V i ω)}) l
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hzero : μ' {ω | |Z ω| = z * √(v : ℝ)} = 0 := by
    have hsub : {ω | |Z ω| = z * √(v : ℝ)} ⊆ Z ⁻¹' {-(z * √(v : ℝ)), z * √(v : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases eq_or_eq_neg_of_abs_eq hω with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable (Set.toFinite _).measurableSet,
      hZ.map_eq]
    exact (Set.toFinite _).measure_zero _
  have hW : TendstoInProbability μ (fun i ω ↦ z * √(V i ω)) l (z * √(v : ℝ)) :=
    hV.continuousAt_comp (g := fun x : ℝ ↦ z * √x) (by fun_prop)
  have hlim := (hX.continuous_comp continuous_abs).tendsto_measure_le_of_tendstoInProbability hW
    hzero
  have hmass : μ' {ω | |Z ω| ≤ z * √(v : ℝ)} = gaussianReal 0 1 (Set.Icc (-z) z) := by
    have hpre : {ω | |Z ω| ≤ z * √(v : ℝ)} = Z ⁻¹' Set.Icc (-(z * √(v : ℝ))) (z * √(v : ℝ)) := by
      ext ω
      simp [abs_le]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, hZ.map_eq,
      ← gaussianReal_zero_one_map_const_mul √(v : ℝ) (Real.sq_sqrt v.coe_nonneg),
      Measure.map_apply (by fun_prop) measurableSet_Icc]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    rw [mul_comm √(v : ℝ) x, ← neg_mul, mul_le_mul_iff_left₀ hs, mul_le_mul_iff_left₀ hs]
  simpa only [Function.comp_def, hmass] using hlim

/-- Real-valued form of
`MeasureTheory.TendstoInDistribution.tendsto_measure_abs_le_mul_sqrt_of_tendstoInProbability`. -/
theorem TendstoInDistribution.tendsto_measureReal_abs_le_mul_sqrt_of_tendstoInProbability
    {X V : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X l Z μ μ') (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV : TendstoInProbability μ V l (v : ℝ)) (z : ℝ) :
    Tendsto (fun i ↦ (μ i).real {ω | |X i ω| ≤ z * √(V i ω)}) l
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (hX.tendsto_measure_abs_le_mul_sqrt_of_tendstoInProbability hZ hv hV z)

/-- **Asymptotic coverage of a confidence interval for an asymptotically normal estimator.**
If `√(s i) * (A i - θ) → Z` in distribution where `Z` has a nondegenerate centred Gaussian law
`N(0, v)` (`v ≠ 0`), and `V i → v` in probability, then for every real `z` the probability
`μ i {|A i - θ| ≤ z √(V i / s i)}` converges to `N(0, 1)([-z, z])`, along any filter and on
varying probability spaces. Eventual positivity `0 < s i` follows from nondegeneracy of the
limit law, and no measurability of `V i` is required. -/
theorem TendstoInDistribution.tendsto_measure_abs_sub_le_mul_sqrt_div_of_tendstoInProbability
    {A V : ∀ i, Ω i → ℝ} {s : ι → ℝ} {θ : ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hA : TendstoInDistribution (fun i ω ↦ √(s i) * (A i ω - θ)) l Z μ μ')
    (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV : TendstoInProbability μ V l (v : ℝ)) (z : ℝ) :
    Tendsto (fun i ↦ μ i {ω | |A i ω - θ| ≤ z * √(V i ω / s i)}) l
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hzero0 : μ' (Z ⁻¹' ({0} : Set ℝ)) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0), hZ.map_eq,
      measure_singleton]
  have hlim0 := hA.tendsto_measure_preimage_of_null_frontier
    (measure_mono_null (Set.preimage_mono isClosed_singleton.frontier_subset) hzero0)
  rw [hzero0] at hlim0
  have hs_pos : ∀ᶠ i in l, 0 < s i := by
    filter_upwards [hlim0.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with i hi
    by_contra hle
    have hsqrt : √(s i) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hle)
    have huniv : (fun ω ↦ √(s i) * (A i ω - θ)) ⁻¹' {0} = Set.univ := by
      ext ω
      simp [hsqrt]
    rw [huniv, measure_univ] at hi
    exact hi.false
  refine (hA.tendsto_measure_abs_le_mul_sqrt_of_tendstoInProbability hZ hv hV z).congr' ?_
  filter_upwards [hs_pos] with i hi
  have hri : 0 < √(s i) := Real.sqrt_pos.2 hi
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos hri]
  rw [Real.sqrt_div' _ hi.le, ← mul_div_assoc, le_div_iff₀' hri]

/-- Real-valued form of
`MeasureTheory.TendstoInDistribution.tendsto_measure_abs_sub_le_mul_sqrt_div_of_tendstoInProbability`. -/
theorem TendstoInDistribution.tendsto_measureReal_abs_sub_le_mul_sqrt_div_of_tendstoInProbability
    {A V : ∀ i, Ω i → ℝ} {s : ι → ℝ} {θ : ℝ} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hA : TendstoInDistribution (fun i ω ↦ √(s i) * (A i ω - θ)) l Z μ μ')
    (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV : TendstoInProbability μ V l (v : ℝ)) (z : ℝ) :
    Tendsto (fun i ↦ (μ i).real {ω | |A i ω - θ| ≤ z * √(V i ω / s i)}) l
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (hA.tendsto_measure_abs_sub_le_mul_sqrt_div_of_tendstoInProbability hZ hv hV z)

end MeasureTheory
