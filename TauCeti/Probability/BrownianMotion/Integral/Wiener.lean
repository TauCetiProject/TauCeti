/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Probability.Distributions.Gaussian.ClosedSpan
import TauCeti.Probability.Distributions.Gaussian.Continuity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.MeasurableSpace.Pi.EventuallyEq
import TauCeti.Probability.Independence.Filtration

/-!
# The deterministic Wiener integral

For a real pre-Brownian motion and a finite horizon `T`, `wienerIntegral` constructs
an isometric real linear map from `L²((0,T],dt)` to `L²(P)`. It sends the indicator of
an initial interval to the Brownian evaluation at its clipped endpoint. Thus the
construction needs only the finite-dimensional Brownian laws, not path regularity
or a filtration. It is an integral of deterministic integrands, not a construction
of integration for random predictable integrands.

The integrals form a jointly Gaussian family (`isGaussianProcess_wienerIntegral`),
with mean zero, covariance equal to the time-`L²` inner product, and variance equal to
the squared time-`L²` norm. Interval formulas and uniqueness among continuous linear
maps characterize the construction. Extension by zero to longer horizons
(`wienerIntegral_timeMeasureExtendLp`, or `wienerIntegral_toLp_indicator_Iic` for functions)
and changes of Brownian version almost surely at each time preserve the integral. Linearity,
isometry and preservation of inner products are provided by its bundled type.

For a function `f` square integrable on `(0,T]`, the integral is centered Gaussian with
variance `∫₀ᵀ f²` (`hasLaw_wienerIntegral_toLp`), so `E[exp (q ∫₀ᵀ f dB)] = exp (q² ∫₀ᵀ f² / 2)`
(`integral_exp_mul_wienerIntegral_toLp`), and the increment of the integrals of `f`
from horizon `s` to horizon `T` has variance `∫ₛᵀ f²`. A Wiener integral is almost everywhere
measurable for every sigma-algebra making the Brownian values up to the horizon measurable; it is
almost everywhere equal to a measurable function of the path up to the horizon
(`exists_measurable_wienerIntegral_ae_eq`). The increment of the integrals from `s` to `T` is
almost everywhere measurable for the Brownian increments after `s`;
hence, for a Brownian motion relative to a filtration, it is independent of the past at `s`
(`TauCeti.Probability.IsFilteredPreBrownianReal.indep_wienerIntegral_sub`). These are the
facts needed to treat `t ↦ ∫₀ᵗ f dB` as a process with independent Gaussian increments.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second
  edition, Springer, 1991, §3.2, deterministic integrands and the Wiener integral.
* Central formal ingredients: `IsPreBrownianReal.toL2`,
  `TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem`, and
  `LinearMap.extendOfIsometry`.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace Topology

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private def timeIndicator (T t : ℝ≥0) : Lp ℝ 2 (TauCeti.Probability.timeMeasure T) :=
  indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) 1

private def timeStep (T : ℝ≥0) :
    (ℝ≥0 →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (TauCeti.Probability.timeMeasure T) :=
  Finsupp.linearCombination ℝ (timeIndicator T)

private theorem denseRange_timeStep (T : ℝ≥0) : DenseRange (timeStep T) := by
  have hdense : (Submodule.span ℝ (range (timeIndicator T))).topologicalClosure = ⊤ :=
    TauCeti.topologicalClosure_span_indicatorConstLp_Iic_eq_top (fun _ ↦ measure_ne_top _ _)
  rw [denseRange_iff_closure_range, ← LinearMap.coe_range, timeStep,
    Finsupp.range_linearCombination, ← Submodule.topologicalClosure_coe, hdense]
  rfl

private def brownianStep (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    (ℝ≥0 →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ (fun t ↦ hB.toL2 (min t T))

private theorem norm_brownianStep (hB : IsPreBrownianReal B P) (T : ℝ≥0) (v : ℝ≥0 →₀ ℝ) :
    ‖brownianStep hB T v‖ = ‖timeStep T v‖ := by
  have hinner (s t : ℝ≥0) :
      ⟪hB.toL2 (min s T), hB.toL2 (min t T)⟫_ℝ =
        ⟪timeIndicator T s, timeIndicator T t⟫_ℝ := by
    rw [hB.inner_toL2, timeIndicator, timeIndicator,
      TauCeti.Probability.inner_indicatorConstLp_Iic_indicatorConstLp_Iic_timeMeasure,
      RCLike.ofReal_real_eq_id, id_eq]
    congr 1
    exact min_min_min_comm s T t T |>.trans (by simp [min_assoc])
  exact v.norm_linearCombination_eq_of_inner_eq hinner

/-- The deterministic Wiener integral on `(0,T]`, as an isometric real linear map.
No filtration or sample-path regularity is needed. -/
def wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    Lp ℝ 2 (TauCeti.Probability.timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (brownianStep hB T).extendOfIsometry (denseRange_timeStep T) (norm_brownianStep hB T)

/-- Integrating an initial-interval indicator gives the Brownian evaluation at its
endpoint clipped to the horizon, scaled by the indicator height. -/
@[simp]
theorem wienerIntegral_indicatorConstLp_Iic (hB : IsPreBrownianReal B P) (T t : ℝ≥0)
    (c : ℝ) :
    hB.wienerIntegral T
        (indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) c) =
      c • hB.toL2 (min t T) := by
  have h := LinearMap.extendOfIsometry_eq (brownianStep hB T) (denseRange_timeStep T)
    (norm_brownianStep hB T) (Finsupp.single t c)
  simpa [wienerIntegral, timeStep, timeIndicator, brownianStep,
    ← TauCeti.indicatorConstLp_smul, smul_eq_mul] using h

/-- The Wiener integral on `(0, T]` of a step function `∑ i ∈ I, c i • 1_{[0, t i]}` is the linear
combination `∑ i ∈ I, c i * B (min (t i) T)` of Brownian values. -/
theorem coeFn_wienerIntegral_sum_smul_indicatorConstLp_Iic (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {ι : Type*} (I : Finset ι) (t : ι → ℝ≥0) (c : ι → ℝ) :
    hB.wienerIntegral T (∑ i ∈ I, c i • indicatorConstLp 2 (measurableSet_Iic (a := t i))
      (measure_ne_top (TauCeti.Probability.timeMeasure T) _) (1 : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ i ∈ I, c i * B (min (t i) T) ω := by
  simp only [map_sum, map_smul, wienerIntegral_indicatorConstLp_Iic, one_smul]
  have hsum : MemLp (fun ω ↦ ∑ i ∈ I, c i * B (min (t i) T) ω) 2 P :=
    memLp_finsetSum I fun i _ ↦
      ((hB.hasLaw_eval _).memLp (memLp_id_gaussianReal 2)).const_mul (c i)
  rw [← hB.toLp_sum_mul_eval I (fun i ↦ min (t i) T) c hsum]
  exact hsum.coeFn_toLp

/-- The deterministic Wiener integral is uniquely determined among continuous real
linear maps by its values on initial-interval indicators with endpoints up to the horizon. -/
theorem eq_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (A : Lp ℝ 2 (TauCeti.Probability.timeMeasure T) →L[ℝ] Lp ℝ 2 P)
    (hA : ∀ t ≤ T,
      A (indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) 1) =
        hB.toL2 t) : A = (hB.wienerIntegral T).toContinuousLinearMap := by
  have hA' (t : ℝ≥0) :
      A (indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) 1) =
        hB.toL2 (min t T) := by
    rw [← TauCeti.Probability.indicatorConstLp_Iic_min_timeMeasure,
      hA _ (min_le_right _ _)]
  rw [wienerIntegral, LinearMap.toContinuousLinearMap_extendOfIsometry]
  exact (LinearMap.extendOfNorm_unique (denseRange_timeStep T) 1
    (by simp [norm_brownianStep]) A (by
      ext v
      simp [timeStep, brownianStep, Finsupp.linearCombination_apply, Finsupp.sum,
        timeIndicator, hA'])).symm

/-- Extending a deterministic integrand by zero to a longer horizon does not change
its Wiener integral. -/
@[simp]
theorem wienerIntegral_timeMeasureExtendLp (hB : IsPreBrownianReal B P)
    {S T : ℝ≥0} (hST : S ≤ T) (f : Lp ℝ 2 (TauCeti.Probability.timeMeasure S)) :
    hB.wienerIntegral T (TauCeti.Probability.timeMeasureExtendLp ℝ hST f) =
      hB.wienerIntegral S f := by
  have hmap : (hB.wienerIntegral T).toContinuousLinearMap.comp
      (TauCeti.Probability.timeMeasureExtendLp ℝ hST).toContinuousLinearMap =
      (hB.wienerIntegral S).toContinuousLinearMap := by
    apply hB.eq_wienerIntegral S
    intro t ht
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      TauCeti.Probability.timeMeasureExtendLp_indicatorConstLp_Iic, min_eq_left ht,
      wienerIntegral_indicatorConstLp_Iic, min_eq_left (ht.trans hST), one_smul]
  exact congrArg (fun A : Lp ℝ 2 (TauCeti.Probability.timeMeasure S) →L[ℝ] Lp ℝ 2 P ↦ A f) hmap

/-- Cutting off a square integrable function after `T` and integrating it on a longer horizon gives
its Wiener integral on `[0, T]`. -/
theorem wienerIntegral_toLp_indicator_Iic (hB : IsPreBrownianReal B P) {S T : ℝ≥0} (hTS : T ≤ S)
    {f : ℝ≥0 → ℝ} (hf : MemLp f 2 (TauCeti.Probability.timeMeasure T)) :
    hB.wienerIntegral S ((hf.indicator_Iic_timeMeasure S).toLp _) =
      hB.wienerIntegral T (hf.toLp f) := by
  rw [← hB.wienerIntegral_timeMeasureExtendLp hTS]
  congr 1
  refine Lp.ext ?_
  filter_upwards [(hf.indicator_Iic_timeMeasure S).coeFn_toLp,
    TauCeti.Probability.coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hTS hf.coeFn_toLp,
    TauCeti.Probability.ae_mem_Ioc_timeMeasure S] with s h₁ h₂ hs
  rw [h₁, h₂]
  by_cases hsT : s ≤ T <;> simp [hsT, hs.1]

/-- Changing the Brownian version almost surely at each time up to the horizon does
not change the deterministic Wiener integral. -/
theorem wienerIntegral_congr (hB : IsPreBrownianReal B P) {B' : ℝ≥0 → Ω → ℝ}
    (hB' : IsPreBrownianReal B' P) (T : ℝ≥0)
    (h : ∀ t ≤ T, B t =ᵐ[P] B' t) : hB.wienerIntegral T = hB'.wienerIntegral T := by
  apply LinearIsometry.toContinuousLinearMap_injective
  apply hB'.eq_wienerIntegral T
  intro t ht
  simp only [LinearIsometry.coe_toContinuousLinearMap, wienerIntegral_indicatorConstLp_Iic,
    min_eq_left ht, one_smul]
  exact Lp.ext ((hB.coeFn_toL2 t).trans ((h t ht).trans (hB'.coeFn_toL2 t).symm))

/-- For `s ≤ t`, integrating a constant-height indicator of `(s,t]` gives the Brownian
increment with both endpoints clipped to the horizon, scaled by the height `c`. -/
@[simp]
theorem wienerIntegral_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    hB.wienerIntegral T
        (indicatorConstLp 2 (measurableSet_Ioc (a := s) (b := t)) (measure_ne_top _ _) c) =
      c • (hB.toL2 (min t T) - hB.toL2 (min s T)) := by
  have h := indicatorConstLp_disjoint_union (μ := TauCeti.Probability.timeMeasure T)
    (p := 2) (c := c) (s := Iic s) (t := Ioc s t)
    measurableSet_Iic measurableSet_Ioc
    (measure_ne_top _ _) (measure_ne_top _ _) (Iic_disjoint_Ioc le_rfl)
  simp only [Iic_union_Ioc_eq_Iic hst] at h
  have hh := congrArg (hB.wienerIntegral T) h
  rw [map_add, wienerIntegral_indicatorConstLp_Iic, wienerIntegral_indicatorConstLp_Iic] at hh
  rw [smul_sub]
  exact (eq_sub_iff_add_eq').2 hh.symm

/-- **The Wiener integral of a step function.** For `s i ≤ t i` the integral on `(0, T]` of the sum
of the indicators of the intervals `(s i, t i]` with heights `c i` is the sum of `c i` times the
Brownian increment from `s i` to `t i`, with both endpoints clipped to the horizon. -/
theorem coeFn_wienerIntegral_sum_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {ι : Type*} (I : Finset ι) {s t : ι → ℝ≥0} (hst : ∀ i ∈ I, s i ≤ t i) (c : ι → ℝ) :
    hB.wienerIntegral T (∑ i ∈ I, indicatorConstLp 2 (measurableSet_Ioc (a := s i) (b := t i))
      (measure_ne_top _ _) (c i)) =ᵐ[P]
      fun ω ↦ ∑ i ∈ I, c i * (B (min (t i) T) ω - B (min (s i) T) ω) := by
  rw [map_sum, Finset.sum_congr rfl fun i hi ↦
    wienerIntegral_indicatorConstLp_Ioc hB T (hst i hi) (c i)]
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum fun i _ ↦
    Lp.coeFn_smul_ae_eq_of_ae_eq (c i) (Lp.coeFn_sub_ae_eq_of_ae_eq (hB.coeFn_toL2 (min (t i) T))
      (hB.coeFn_toL2 (min (s i) T)))).trans (.of_forall fun ω ↦ ?_))
  simp

/-- Integrating a constant gives the terminal Brownian evaluation scaled by that constant. -/
@[simp]
theorem wienerIntegral_const (hB : IsPreBrownianReal B P) (T : ℝ≥0) (c : ℝ) :
    hB.wienerIntegral T (Lp.const 2 (TauCeti.Probability.timeMeasure T) c) =
      c • hB.toL2 T := by
  have hconst : Lp.const 2 (TauCeti.Probability.timeMeasure T) c =
      indicatorConstLp 2 (measurableSet_Iic (a := T)) (measure_ne_top _ _) c := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (TauCeti.Probability.timeMeasure T) c,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Iic (a := T))
        (hμs := measure_ne_top _ _) (c := c),
      TauCeti.Probability.ae_mem_Ioc_timeMeasure T] with t hc hi ht
    rw [hc, hi, indicator_of_mem ht.2]
    rfl
  simp [hconst]

/-- On a zero-length horizon every deterministic Wiener integral is zero. -/
@[simp]
theorem wienerIntegral_zero (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (TauCeti.Probability.timeMeasure 0)) : hB.wienerIntegral 0 f = 0 := by
  have hf : f = 0 := Lp.eq_zero_iff_ae_eq_zero.2 (by
    simp only [TauCeti.Probability.timeMeasure_zero, ae_zero]
    exact Filter.eventually_bot)
  simp [hf]

/-- Every deterministic Wiener integral has mean zero. -/
@[simp]
theorem integral_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    ∫ ω, hB.wienerIntegral T f ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let one : Lp ℝ 2 P := Lp.const 2 P 1
  have hexpect (g : Lp ℝ 2 P) : ⟪one, g⟫_ℝ = ∫ ω, g ω ∂P := L2.inner_const_one g
  have hz : ∀ t : ℝ≥0, ⟪one, hB.toL2 t⟫_ℝ = 0 := by
    intro t
    rw [hexpect, integral_congr_ae (hB.coeFn_toL2 t), hB.integral_eval]
  rw [← hexpect]
  refine (denseRange_timeStep T).induction_on f (isClosed_eq
    (continuous_const.inner (hB.wienerIntegral T).continuous) continuous_const) (fun v ↦ ?_)
  simp only [wienerIntegral, LinearMap.extendOfIsometry_eq, brownianStep,
    Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right, hz,
    mul_zero, Finset.sum_const_zero]

/-- Covariance of deterministic Wiener integrals is their time-`L²` inner product. -/
@[simp]
theorem covariance_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    cov[hB.wienerIntegral T f, hB.wienerIntegral T g; P] = ⟪f, g⟫_ℝ := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), integral_wienerIntegral,
    integral_wienerIntegral, zero_mul, sub_zero]
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, Pi.mul_apply, mul_comm] using
    (hB.wienerIntegral T).inner_map_map f g

/-- The Wiener integrals of two functions `k` and `l` up to the horizons `S` and `T` have covariance
`∫₀^{S ∧ T} k l`. -/
theorem covariance_wienerIntegral_of_ae_eq (hB : IsPreBrownianReal B P) {k l : ℝ≥0 → ℝ}
    {S T : ℝ≥0}
    {f : Lp ℝ 2 (TauCeti.Probability.timeMeasure S)}
    {g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)}
    (hf : f =ᵐ[TauCeti.Probability.timeMeasure S] k)
    (hg : g =ᵐ[TauCeti.Probability.timeMeasure T] l) :
    cov[hB.wienerIntegral S f, hB.wienerIntegral T g; P] =
      ∫ r, k r * l r ∂TauCeti.Probability.timeMeasure (min S T) := by
  rw [← hB.wienerIntegral_timeMeasureExtendLp (le_max_left S T),
    ← hB.wienerIntegral_timeMeasureExtendLp (le_max_right S T), hB.covariance_wienerIntegral,
    TauCeti.Probability.inner_timeMeasureExtendLp _ _ hf hg]

/-- The variance of a deterministic Wiener integral is its squared time-`L²` norm. -/
@[simp]
theorem variance_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    Var[hB.wienerIntegral T f; P] = ‖f‖ ^ 2 := by
  rw [← covariance_self (Lp.memLp _).aemeasurable, covariance_wienerIntegral,
    real_inner_self_eq_norm_sq]

private theorem hasLaw_brownianStep (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : ℝ≥0 →₀ ℝ) :
    HasLaw (brownianStep hB T v) (gaussianReal 0 (‖timeStep T v‖₊ ^ 2)) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hg : IsGaussianProcess (fun t ↦ ⇑(hB.toL2 (min t T))) P :=
    (hB.isGaussianProcess.comp_right (fun t ↦ min t T)).congr
      (fun t ↦ (hB.coeFn_toL2 _).symm)
  have hgauss : HasGaussianLaw (brownianStep hB T v) P := by
    apply ((hg.smul v).hasGaussianLaw_fun_sum (I := v.support)).congr
    filter_upwards [(Lp.coeFn_linearCombination v (fun t ↦ hB.toL2 (min t T))).symm]
      with ω hω
    simpa [brownianStep, Finsupp.linearCombination_apply, Finsupp.sum] using hω
  have hmean : ∫ ω, brownianStep hB T v ω ∂P = 0 := by
    simpa only [wienerIntegral, LinearMap.extendOfIsometry_eq] using
      hB.integral_wienerIntegral T (timeStep T v)
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hmean]
  congr 1
  have hvar : Var[brownianStep hB T v; P] = ‖timeStep T v‖ ^ 2 := by
    simpa only [wienerIntegral, LinearMap.extendOfIsometry_eq] using
      hB.variance_wienerIntegral T (timeStep T v)
  rw [hvar]
  exact (Real.toNNReal_pow (norm_nonneg _) 2).trans (by simp)

/-- The deterministic Wiener integral is centered Gaussian with variance equal to
the squared time-`L²` norm. This includes the Dirac law for the zero integrand. -/
theorem hasLaw_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    HasLaw (hB.wienerIntegral T f) (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨u, hu, huf⟩ := mem_closure_iff_seq_limit.mp (denseRange_timeStep T f)
  choose v hv using hu
  have hvlim : Tendsto (fun n ↦ timeStep T (v n)) atTop (𝓝 f) := by
    simpa only [hv] using huf
  have hw : Tendsto (fun n ↦ brownianStep hB T (v n)) atTop (𝓝 (hB.wienerIntegral T f)) := by
    simpa only [Function.comp_def, wienerIntegral, LinearMap.extendOfIsometry_eq] using
      (hB.wienerIntegral T).continuous.tendsto f |>.comp hvlim
  have hd := (tendstoInMeasure_of_tendsto_Lp hw).tendstoInDistribution
    (fun n ↦ (Lp.memLp (brownianStep hB T (v n))).aemeasurable)
  refine ⟨(Lp.memLp _).aemeasurable, ?_⟩
  have hlim := hd.tendsto
  have hlaw (n : ℕ) :
      (P.map (brownianStep hB T (v n))).toProbabilityMeasure =
        (gaussianReal 0 (‖timeStep T (v n)‖₊ ^ 2)).toProbabilityMeasure :=
    Subtype.ext (hasLaw_brownianStep hB T (v n)).map_eq
  simp only [hlaw] at hlim
  have hc : Continuous (fun g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T) ↦
      (gaussianReal 0 (‖g‖₊ ^ 2)).toProbabilityMeasure) :=
    Continuous.gaussianReal continuous_const (continuous_nnNorm.pow 2)
  exact congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ))
    (tendsto_nhds_unique hlim (hc.tendsto f |>.comp hvlim))

/-- The Wiener integrals form a jointly Gaussian family indexed by deterministic
`L²` integrands. -/
theorem isGaussianProcess_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess (fun f ↦ ⇑(hB.wienerIntegral T f)) P :=
  -- The integrals are the elements of a linear subspace of `L²(P)`, each of them Gaussian.
  (isGaussianProcess_coe_submodule (S := LinearMap.range (hB.wienerIntegral T).toLinearMap) <| by
    rintro _ ⟨f, rfl⟩
    exact (hB.hasLaw_wienerIntegral T f).hasGaussianLaw).comp_right
      fun f ↦ ⟨_, LinearMap.mem_range_self _ f⟩

end ProbabilityTheory.IsPreBrownianReal

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A deterministic Wiener integral on `(0,T]` is almost everywhere measurable for every
sub-sigma-algebra for which the Brownian values up to the horizon are. -/
theorem aestronglyMeasurable_wienerIntegral (hB : IsPreBrownianReal B P)
    (hm : m ≤ mΩ) {T : ℝ≥0}
    (hBm : ∀ t ≤ T, AEStronglyMeasurable[m] (B t) P) (f : Lp ℝ 2 (timeMeasure T)) :
    AEStronglyMeasurable[m] (hB.wienerIntegral T f) P := by
  refine TauCeti.aestronglyMeasurable_of_indicatorConstLp_Iic (fun _ ↦ measure_ne_top _ _) hm
    (hB.wienerIntegral T).toContinuousLinearMap (fun t ↦ ?_) f
  simp only [LinearIsometry.coe_toContinuousLinearMap, wienerIntegral_indicatorConstLp_Iic,
    one_smul]
  exact (hBm _ (min_le_right t T)).congr (hB.coeFn_toL2 _).symm

/-- A deterministic Wiener integral on `(0, T]` is almost everywhere equal to a measurable function
of the path of `B` on `[0, T]`. The random path itself need not be almost everywhere measurable. -/
theorem exists_measurable_wienerIntegral_ae_eq (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    (f : Lp ℝ 2 (timeMeasure T)) :
    ∃ g : (Iic T → ℝ) → ℝ, Measurable g ∧
      hB.wienerIntegral T f =ᵐ[P] fun ω ↦ g fun t : Iic T ↦ B t ω := by
  -- Choose a measurable version of each value; the path `X` of these versions is measurable.
  let X (ω : Ω) (t : Iic T) : ℝ := (hB.aemeasurable t).mk (B t) ω
  have hX : Measurable X := measurable_pi_iff.2 fun t ↦ (hB.aemeasurable t).measurable_mk
  have hBX (t : Iic T) : B t =ᵐ[P] fun ω ↦ X ω t := (hB.aemeasurable t).ae_eq_mk
  obtain ⟨g', hg', hfg⟩ := hB.aestronglyMeasurable_wienerIntegral hX.comap_le
    (fun t ht ↦ ⟨_, ((measurable_pi_apply (⟨t, ht⟩ : Iic T)).comp
      (comap_measurable X)).stronglyMeasurable, hBX ⟨t, ht⟩⟩) f
  obtain ⟨g, hg, rfl⟩ := hg'.measurable.exists_eq_measurable_comp
  exact ⟨g, hg, hfg.trans (hg.comp_eventuallyEq_of_forall fun t ↦ (hBX t).symm)⟩

/-- **Future measurability of Wiener increments.** Let `s ≤ T`, and let `g` agree with `f`
on `(0,s]`. Then the Wiener integral of `f` on `(0,T]` minus that of `g` on `(0,s]` is almost
everywhere measurable for any sub-sigma-algebra making the Brownian increments
on `[s,T]` almost everywhere measurable. -/
theorem aestronglyMeasurable_wienerIntegral_sub (hB : IsPreBrownianReal B P)
    (hm : m ≤ mΩ) {s T : ℝ≥0} (hsT : s ≤ T)
    (hBm : ∀ t, s ≤ t → t ≤ T → AEStronglyMeasurable[m] (B t - B s) P)
    {f : Lp ℝ 2 (timeMeasure T)} {g : Lp ℝ 2 (timeMeasure s)} (hfg : f =ᵐ[timeMeasure s] g) :
    AEStronglyMeasurable[m] (⇑(hB.wienerIntegral T f) - ⇑(hB.wienerIntegral s g)) P := by
  let R := Lp.ofMeasureLE (E := ℝ) (p := 2) (timeMeasure_mono hsT)
  have hR (h : Lp ℝ 2 (timeMeasure T)) (k : Lp ℝ 2 (timeMeasure s))
      (hk : h =ᵐ[timeMeasure s] k) : R h = k :=
    Lp.ext ((Lp.coeFn_ofMeasureLE (timeMeasure_mono hsT) h).trans hk)
  let A : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
    (hB.wienerIntegral T).toContinuousLinearMap -
      (hB.wienerIntegral s).toContinuousLinearMap.comp R
  have hA := TauCeti.aestronglyMeasurable_of_indicatorConstLp_Iic (fun _ ↦ measure_ne_top _ _)
    hm A (fun u ↦ ?_) f
  · have hAf : A f = hB.wienerIntegral T f - hB.wienerIntegral s g := by
      simp [A, hR f g hfg]
    rw [hAf] at hA
    exact hA.congr (Lp.coeFn_sub _ _)
  · have hRu : R (indicatorConstLp 2 (measurableSet_Iic (a := u)) (measure_ne_top _ _) 1) =
        indicatorConstLp 2 (measurableSet_Iic (a := u)) (measure_ne_top _ _) 1 :=
      hR _ _ (indicatorConstLp_coeFn.filter_mono (ae_mono (timeMeasure_mono hsT)) |>.trans
        indicatorConstLp_coeFn.symm)
    simp only [A, sub_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hRu, wienerIntegral_indicatorConstLp_Iic,
      one_smul]
    rcases le_total u s with hus | hsu
    · rw [min_eq_left hus, min_eq_left (hus.trans hsT), sub_self]
      exact (stronglyMeasurable_zero.aestronglyMeasurable).congr (Lp.coeFn_zero _ _ _).symm
    · rw [min_eq_right hsu]
      refine (hBm _ (le_min hsu hsT) (min_le_right u T)).congr ?_
      filter_upwards [Lp.coeFn_sub (hB.toL2 (min u T)) (hB.toL2 s), hB.coeFn_toL2 (min u T),
        hB.coeFn_toL2 s] with ω h h₁ h₂
      simp only [h, Pi.sub_apply, h₁, h₂]

/-- **The law of a Wiener integral.** The Wiener integral on `(0,T]` of a deterministic
square-integrable function `f` is centered Gaussian with variance `∫₀ᵀ f²`. -/
theorem hasLaw_wienerIntegral_toLp (hB : IsPreBrownianReal B P) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (timeMeasure T)) :
    HasLaw (hB.wienerIntegral T (hf.toLp f))
      (gaussianReal 0 (∫ t, f t ^ 2 ∂timeMeasure T).toNNReal) P := by
  have hnorm : ‖hf.toLp f‖₊ ^ 2 = (∫ t, f t ^ 2 ∂timeMeasure T).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, hf.norm_toLp_sq,
      Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← hnorm]
  exact hB.hasLaw_wienerIntegral T _

/-- Exponentials of multiples of Wiener integrals are integrable. -/
theorem integrable_exp_mul_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) (q : ℝ) :
    Integrable (fun ω ↦ Real.exp (q * hB.wienerIntegral T f ω)) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact mgf_pos_iff.mp (mgf_gaussianReal (hB.hasLaw_wienerIntegral T f) q ▸ Real.exp_pos _)

/-- **Exponential moments of a Wiener integral.** The variance is the squared `L²` norm
of its deterministic integrand. -/
theorem integral_exp_mul_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) (q : ℝ) :
    ∫ ω, Real.exp (q * hB.wienerIntegral T f ω) ∂P =
      Real.exp (q ^ 2 * ‖f‖ ^ 2 / 2) := by
  rw [← mgf, mgf_gaussianReal (hB.hasLaw_wienerIntegral T f)]
  simp only [NNReal.coe_pow, coe_nnNorm]
  congr 1
  ring

/-- **Exponential moments of a Wiener integral.** For square-integrable `f` on `(0,T]`,
`E[exp (q ∫₀ᵀ f dB)] = exp (q² ∫₀ᵀ f² / 2)`, as for its Gaussian law. -/
theorem integral_exp_mul_wienerIntegral_toLp (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : MemLp f 2 (timeMeasure T)) (q : ℝ) :
    ∫ ω, Real.exp (q * hB.wienerIntegral T (hf.toLp f) ω) ∂P =
      Real.exp (q ^ 2 * (∫ t, f t ^ 2 ∂timeMeasure T) / 2) := by
  rw [hB.integral_exp_mul_wienerIntegral, hf.norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **The law of a Wiener increment.** For `s ≤ T`, the difference of the Wiener integrals of
`f` on `(0,T]` and on `(0,s]` is centered Gaussian with variance `∫ₛᵀ f²`. -/
theorem hasLaw_wienerIntegral_toLp_sub (hB : IsPreBrownianReal B P) {s T : ℝ≥0} (hsT : s ≤ T)
    {f : ℝ≥0 → ℝ} (hfT : MemLp f 2 (timeMeasure T)) (hfs : MemLp f 2 (timeMeasure s)) :
    HasLaw (⇑(hB.wienerIntegral T (hfT.toLp f)) - ⇑(hB.wienerIntegral s (hfs.toLp f)))
      (gaussianReal 0 ((∫ t, f t ^ 2 ∂timeMeasure T) - ∫ t, f t ^ 2 ∂timeMeasure s).toNNReal)
      P := by
  have hc : MemLp ((Ioc 0 s)ᶜ.indicator f) 2 (timeMeasure T) :=
    hfT.indicator measurableSet_Ioc.compl.nullMeasurableSet
  have heq : hB.wienerIntegral T (hfT.toLp f) - hB.wienerIntegral s (hfs.toLp f) =
      hB.wienerIntegral T (hc.toLp _) := by
    rw [← wienerIntegral_timeMeasureExtendLp hB hsT, ← map_sub]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hfT.toLp f) (timeMeasureExtendLp ℝ hsT (hfs.toLp f)),
      hfT.coeFn_toLp, hc.coeFn_toLp,
      coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hsT hfs.coeFn_toLp]
      with t h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, Set.indicator_compl, Pi.sub_apply]
  have hsq : (∫ t, (Ioc 0 s)ᶜ.indicator f t ^ 2 ∂timeMeasure T) =
      (∫ t, f t ^ 2 ∂timeMeasure T) - ∫ t, f t ^ 2 ∂timeMeasure s := by
    have hi : Integrable (fun t ↦ f t ^ 2) (timeMeasure T) := hfT.integrable_sq
    simp_rw [sq, ← Set.indicator_mul, ← sq]
    rw [integral_indicator measurableSet_Ioc.compl, setIntegral_compl measurableSet_Ioc hi,
      timeMeasure_restrict_of_le hsT]
  rw [← hsq]
  exact (hB.hasLaw_wienerIntegral_toLp hc).congr
    (by rw [← heq]; exact (Lp.coeFn_sub _ _).symm)

/-- Exponentials of multiples of Wiener increments are integrable. -/
theorem integrable_exp_mul_wienerIntegral_toLp_sub (hB : IsPreBrownianReal B P)
    {s T : ℝ≥0} (hsT : s ≤ T) {f : ℝ≥0 → ℝ}
    (hfT : MemLp f 2 (timeMeasure T)) (hfs : MemLp f 2 (timeMeasure s)) (q : ℝ) :
    Integrable (fun ω ↦ Real.exp (q * (hB.wienerIntegral T (hfT.toLp f) ω -
      hB.wienerIntegral s (hfs.toLp f) ω))) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact mgf_pos_iff.mp
    (mgf_gaussianReal (hB.hasLaw_wienerIntegral_toLp_sub hsT hfT hfs) q ▸ Real.exp_pos _)

/-- **Exponential moments of a Wiener increment.** Between horizons `s ≤ T`, the variance
is the difference of the integrals of the squared deterministic integrand. -/
theorem integral_exp_mul_wienerIntegral_toLp_sub (hB : IsPreBrownianReal B P)
    {s T : ℝ≥0} (hsT : s ≤ T) {f : ℝ≥0 → ℝ}
    (hfT : MemLp f 2 (timeMeasure T)) (hfs : MemLp f 2 (timeMeasure s)) (q : ℝ) :
    ∫ ω, Real.exp (q * (hB.wienerIntegral T (hfT.toLp f) ω -
      hB.wienerIntegral s (hfs.toLp f) ω)) ∂P =
        Real.exp (q ^ 2 * ((∫ t, f t ^ 2 ∂timeMeasure T) -
          ∫ t, f t ^ 2 ∂timeMeasure s) / 2) := by
  have hle : (∫ t, f t ^ 2 ∂timeMeasure s) ≤ ∫ t, f t ^ 2 ∂timeMeasure T :=
    integral_mono_measure (timeMeasure_mono hsT) (ae_of_all _ fun _ ↦ sq_nonneg _)
      hfT.integrable_sq
  have hmgf := mgf_gaussianReal (hB.hasLaw_wienerIntegral_toLp_sub hsT hfT hfs) q
  simp only [Pi.sub_def] at hmgf
  rw [← mgf, hmgf,
    Real.coe_toNNReal _ (sub_nonneg.2 hle)]
  ring_nf

end ProbabilityTheory.IsPreBrownianReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Wiener increments are independent of the past.** For a Brownian motion relative to `ℱ`,
`s ≤ T` and `g` agreeing with `f` on `(0,s]`, the Wiener integral of `f` on `(0,T]` minus that
of `g` on `(0,s]` is independent of `ℱ s`. -/
theorem indep_wienerIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P) {s T : ℝ≥0}
    (hsT : s ≤ T) {f : Lp ℝ 2 (timeMeasure T)} {g : Lp ℝ 2 (timeMeasure s)}
    (hfg : f =ᵐ[timeMeasure s] g) :
    Indep (MeasurableSpace.comap
      (⇑(hW.wienerIntegral T f) - ⇑(hW.wienerIntegral s g)) inferInstance) (ℱ s) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmeas (t : ℝ≥0) : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
  have hmG : MeasurableSpace.comap (fun ω (t : Ici s) ↦ W t ω - W s ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.2 fun t : Ici s ↦ (hmeas t).sub (hmeas s)).comap_le
  have hinc (t : ℝ≥0) (hst : s ≤ t) (_ : t ≤ T) :
      AEStronglyMeasurable[MeasurableSpace.comap (fun ω (v : Ici s) ↦ W v ω - W s ω)
        inferInstance] (W t - W s) P :=
    ((measurable_pi_apply (⟨t, hst⟩ : Ici s)).comp
      (comap_measurable (fun ω (v : Ici s) ↦ W v ω - W s ω))).stronglyMeasurable
      |>.aestronglyMeasurable
  obtain ⟨h, hh, hfh⟩ := hW.aestronglyMeasurable_wienerIntegral_sub hmG hsT hinc hfg
  have hind : Indep (MeasurableSpace.comap h inferInstance) (ℱ s) P :=
    indep_of_indep_of_le_left (hW.adapted.indep_comap_sub_Ici hW.indep_sub s)
      hh.measurable.comap_le
  have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (ℱ s) h id P := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hind
  simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using
    hi.congr hfh.symm (EventuallyEq.refl ..)

/-- A deterministic Wiener integral up to `T` is almost everywhere `ℱ T`-measurable. -/
theorem aestronglyMeasurable_wienerIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    AEStronglyMeasurable[ℱ T] (hW.wienerIntegral T f) P :=
  hW.toIsPreBrownianReal.aestronglyMeasurable_wienerIntegral (ℱ.le T)
    (fun t ht ↦ ((hW.adapted t).mono (ℱ.mono ht) le_rfl).aestronglyMeasurable) f

/-- A deterministic Wiener integral is independent of every random variable known at time zero. -/
theorem indepFun_wienerIntegral_of_measurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) : IndepFun (hW.wienerIntegral T f) ξ P := by
  have hi : IndepFun (⇑(hW.wienerIntegral T f) - ⇑(hW.wienerIntegral 0 0)) ξ P :=
    indep_of_indep_of_le_right
      (hW.indep_wienerIntegral_sub (zero_le (a := T)) (ae_iff.2 (by simp))) hξ.comap_le
  refine hi.congr ?_ (EventuallyEq.refl ..)
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  simp only [map_zero, Pi.sub_apply, hω, Pi.zero_apply, sub_zero]

end TauCeti.Probability.IsFilteredPreBrownianReal
