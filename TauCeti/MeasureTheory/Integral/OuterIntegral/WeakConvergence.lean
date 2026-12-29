/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.MeasureTheory.Integral.OuterIntegral.Basic

import TauCeti.Algebra.Order.BigOperators.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Weak convergence of arbitrary maps

Maps `X i : Ω i → E` into a topological space need not be measurable: the empirical process of a
sample, viewed in the space of bounded functions with the supremum norm, is the standard example.
For such maps the law `(μ i).map (X i)` is meaningless, and weak convergence is defined instead
through outer integrals. Following Hoffmann-Jørgensen, `X i` converges weakly to a Borel measure
`L` on `E`, written `TauCeti.TendstoInOuterDistribution X l L μ`, when for every bounded continuous
`f : E → ℝ` the outer integrals `TauCeti.outerIntegral (μ i) (f ∘ X i)` tend to `∫ f dL`.

For almost everywhere measurable maps under probability measures this is Mathlib's convergence
in distribution `MeasureTheory.TendstoInDistribution X l id μ L`; the continuous mapping theorem
holds without any measurability of the maps `X i`; and a continuous image that happens to be
measurable converges in distribution in Mathlib's sense. This is how a limit theorem for a
non-measurable process yields the limit law of a measurable statistic of it.

The portmanteau theorem characterizes weak convergence to a Borel probability measure by closed
sets with outer probabilities, by open sets with inner probabilities, and by bounded Lipschitz
test functions. The Lipschitz form gives Slutsky's lemma: a perturbation that is small in outer
probability does not change the weak limit.

## Main definitions

* `TauCeti.TendstoInOuterDistribution X l L μ`: weak convergence in the sense of
  Hoffmann-Jørgensen.
* `TauCeti.IsAsymptoticallyTight X l μ`: for every `ε > 0` a nonempty compact `K` such that,
  for every `δ > 0`, eventually `X i` lies at distance at least `δ` from `K` with outer
  probability at most `ε`.

## Main results

* `TauCeti.tendstoInOuterDistribution_iff_tendstoInDistribution`: for almost everywhere
  measurable maps, weak convergence is Mathlib's convergence in distribution.
* `TauCeti.TendstoInOuterDistribution.comp`: the continuous mapping theorem.
* `TauCeti.TendstoInOuterDistribution.tendstoInDistribution_comp`: a measurable continuous image
  of a weakly convergent sequence converges in distribution.
* `TauCeti.tendstoInOuterDistribution_unique`: weak limits are unique among finite measures.
* `TauCeti.TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral`: weakly
  convergent maps are asymptotically measurable.
* `TauCeti.TendstoInOuterDistribution.limsup_measure_preimage_le`: the closed-set half of the
  portmanteau theorem, with outer probabilities.
* `TauCeti.tendstoInOuterDistribution_iff_limsup_le`,
  `TauCeti.tendstoInOuterDistribution_iff_le_liminf`,
  `TauCeti.TendstoInOuterDistribution.measure_le_of_eventually_measureReal_le` and
  `TauCeti.tendstoInOuterDistribution_iff_forall_lipschitz`: the portmanteau theorem, by closed
  sets with outer probabilities, by open sets with inner probabilities, the open-set upper bound
  from eventual outer-probability bounds, and by bounded Lipschitz functions.
* `TauCeti.TendstoInOuterDistribution.of_tendstoInProbability_dist`: Slutsky's lemma.
* `TauCeti.tendstoInOuterDistribution_dirac_iff` characterizes convergence to a point mass by
  convergence in outer probability.
* `TauCeti.TendstoInOuterDistribution.isAsymptoticallyTight`: a sequence converging weakly to a
  tight limit is asymptotically tight.
* `TauCeti.TendstoInOuterDistribution.isBoundedInProbabilityAlong`: a weakly convergent sequence
  in a normed group is bounded in outer probability.
* `TauCeti.TendstoInOuterDistribution.isProbabilityMeasure`: a weak limit of maps on probability
  spaces is a probability measure.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd edition,
  Springer, 2023, §1.3: Definition 1.3.3, Theorems 1.3.4 and 1.3.6, Definition 1.3.7 and
  Lemma 1.3.8.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2:
  Lemma 18.9 and Theorem 18.10(iv).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Weak convergence in the sense of Hoffmann-Jørgensen: for maps `X i : Ω i → E` that need not
be measurable, the outer integrals of `f ∘ X i` under `μ i` tend along `l` to `∫ f dL`, for every
bounded continuous `f : E → ℝ`. -/
def TendstoInOuterDistribution [TopologicalSpace E] [MeasurableSpace E] (X : ∀ i, Ω i → E)
    (l : Filter ι) (L : Measure E) (μ : ∀ i, Measure (Ω i)) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L))

/-- Asymptotic tightness: for every `ε > 0` there is a nonempty compact `K` such that, for every
`δ > 0`, eventually the outer probability that `X i` lies at distance at least `δ` from `K` is at
most `ε`. The compact set must be nonempty because `Metric.infDist x ∅ = 0`. -/
def IsAsymptoticallyTight [PseudoMetricSpace E] (X : ∀ i, Ω i → E) (l : Filter ι)
    (μ : ∀ i, Measure (Ω i)) : Prop :=
  ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ K.Nonempty ∧ ∀ δ > 0,
    ∀ᶠ i in l, (μ i).real {ω | δ ≤ Metric.infDist (X i ω) K} ≤ ε

/-- Unfolding lemma for `TendstoInOuterDistribution`. -/
theorem tendstoInOuterDistribution_iff [TopologicalSpace E] [MeasurableSpace E]
    {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} {μ : ∀ i, Measure (Ω i)} :
    TendstoInOuterDistribution X l L μ ↔
      ∀ f : E →ᵇ ℝ,
        Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) :=
  Iff.rfl

/-- Unfolding lemma for `IsAsymptoticallyTight`. -/
theorem isAsymptoticallyTight_iff [PseudoMetricSpace E] {X : ∀ i, Ω i → E} {l : Filter ι}
    {μ : ∀ i, Measure (Ω i)} :
    IsAsymptoticallyTight X l μ ↔ ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ K.Nonempty ∧ ∀ δ > 0,
      ∀ᶠ i in l, (μ i).real {ω | δ ≤ Metric.infDist (X i ω) K} ≤ ε :=
  Iff.rfl

section Topological

variable [TopologicalSpace E] [MeasurableSpace E] {X : ∀ i, Ω i → E} {l : Filter ι}
  {L : Measure E} {μ : ∀ i, Measure (Ω i)}

/-- Convergence in distribution in Mathlib's sense implies weak convergence in the sense of
Hoffmann-Jørgensen. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendstoInOuterDistribution
    [OpensMeasurableSpace E] [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (h : TendstoInDistribution X l id μ L) : TendstoInOuterDistribution X l L μ := by
  intro f
  simp_rw [outerIntegral_comp_eq_integral (h.forall_aemeasurable _) f]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    aemeasurable_id).1 h f

/-- For almost everywhere measurable maps, weak convergence in the sense of Hoffmann-Jørgensen is
Mathlib's convergence in distribution. -/
theorem tendstoInOuterDistribution_iff_tendstoInDistribution [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (hX : ∀ i, AEMeasurable (X i) (μ i)) :
    TendstoInOuterDistribution X l L μ ↔ TendstoInDistribution X l id μ L := by
  refine ⟨fun h ↦ ?_, TendstoInDistribution.tendstoInOuterDistribution⟩
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX aemeasurable_id).2
    fun f ↦ ?_
  simpa only [outerIntegral_comp_eq_integral (hX _) f, id] using h f

/-- **Continuous mapping theorem** for weak convergence in the sense of Hoffmann-Jørgensen: if
`X i` converges weakly to `L` and `g` is continuous, then `g ∘ X i` converges weakly to
`L.map g`. No measurability of the maps `X i` is needed. -/
theorem TendstoInOuterDistribution.comp {F : Type*} [OpensMeasurableSpace E] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] (h : TendstoInOuterDistribution X l L μ) {g : E → F}
    (hg : Continuous g) : TendstoInOuterDistribution (fun i ω ↦ g (X i ω)) l (L.map g) μ := by
  intro f
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  exact h (f.compContinuous ⟨g, hg⟩)

/-- **The bridge to convergence in distribution**: if `X i` converges weakly to `L`, `g` is
continuous and the maps `g ∘ X i` are almost everywhere measurable, then `g ∘ X i` converges in
distribution to `L.map g` in Mathlib's sense. -/
theorem TendstoInOuterDistribution.tendstoInDistribution_comp {F : Type*}
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (h : TendstoInOuterDistribution X l L μ) {g : E → F} (hg : Continuous g)
    (hmeas : ∀ i, AEMeasurable (fun ω ↦ g (X i ω)) (μ i)) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l id μ (L.map g) :=
  (tendstoInOuterDistribution_iff_tendstoInDistribution hmeas).1 (h.comp hg)

/-- Weak limits in the sense of Hoffmann-Jørgensen are unique among finite Borel measures. -/
theorem tendstoInOuterDistribution_unique [HasOuterApproxClosed E] [BorelSpace E] [l.NeBot]
    {L' : Measure E} [IsFiniteMeasure L] [IsFiniteMeasure L']
    (h : TendstoInOuterDistribution X l L μ) (h' : TendstoInOuterDistribution X l L' μ) :
    L = L' :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ tendsto_nhds_unique (h f) (h' f)

/-- A weak limit of maps defined on probability spaces is a probability measure. -/
theorem TendstoInOuterDistribution.isProbabilityMeasure [∀ i, IsProbabilityMeasure (μ i)]
    [l.NeBot] (h : TendstoInOuterDistribution X l L μ) : IsProbabilityMeasure L := by
  have h1 := h 1
  simp only [FunLike.coe_one, Pi.one_apply, outerIntegral_const, probReal_univ,
    integral_const, smul_eq_mul, mul_one] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 (tendsto_nhds_unique h1 tendsto_const_nhds)⟩

/-- Weak convergence gives convergence of the inner integrals of `f ∘ X i` too. -/
theorem TendstoInOuterDistribution.tendsto_innerIntegral (h : TendstoInOuterDistribution X l L μ)
    (f : E →ᵇ ℝ) :
    Tendsto (fun i ↦ innerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) := by
  have := (h (-f)).neg
  simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg, neg_neg] at this
  simpa only [← Pi.neg_def, outerIntegral_neg, neg_neg] using this

/-- **Asymptotic measurability**: if `X i` converges weakly, then for every bounded continuous
`f` the outer and inner integrals of `f ∘ X i` are asymptotically equal. -/
theorem TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral
    (h : TendstoInOuterDistribution X l L μ) (f : E →ᵇ ℝ) :
    Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω)) -
      innerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 0) := by
  simpa only [sub_self] using (h f).sub (h.tendsto_innerIntegral f)

/-- Closed-set bound from approximating functions: if bounded continuous `gₙ` with
`1_F ≤ gₙ ≤ 1` have `∫⁻ gₙ dL → L F`, and the outer integrals of each `gₙ ∘ X i` converge to
`∫ gₙ dL`, then the limit superior of the outer probabilities of `X i ∈ F` is at most `L F`. -/
private theorem limsup_measure_preimage_le_of_tendsto_outerIntegral [OpensMeasurableSpace E]
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure L] {F : Set E} (g : ℕ → E →ᵇ NNReal)
    (hFg : ∀ n, F.indicator 1 ≤ ⇑(g n)) (hg1 : ∀ n x, g n x ≤ 1)
    (hgL : Tendsto (fun n ↦ ∫⁻ x, g n x ∂L) atTop (𝓝 (L F)))
    (hX : ∀ n, Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ (g n (X i ω) : ℝ))) l
      (𝓝 (∫ x, (g n x : ℝ) ∂L))) :
    limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine ge_of_tendsto hgL (.of_forall fun n ↦ ?_)
  have hle (i : ι) : μ i (X i ⁻¹' F) ≤
      ENNReal.ofReal (outerIntegral (μ i) (fun ω ↦ (g n (X i ω) : ℝ))) := by
    rw [← ofReal_measureReal, ← outerIntegral_indicator_one]
    refine ENNReal.ofReal_le_ofReal (outerIntegral_mono (fun ω ↦ ?_)
      ⟨fun _ ↦ 1, measurable_const, integrable_const 1, fun ω ↦ ?_⟩
      ⟨0, integrable_zero _ _ _, .of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω⟩)
    · simpa only [NNReal.coe_indicator, NNReal.coe_one, ← indicator_comp_right,
        Function.comp_def, Pi.one_def] using NNReal.coe_le_coe.mpr (hFg n (X i ω))
    · simpa using hg1 n (X i ω)
  calc limsup (fun i ↦ μ i (X i ⁻¹' F)) l
      ≤ limsup (fun i ↦ ENNReal.ofReal (outerIntegral (μ i) (fun ω ↦ (g n (X i ω) : ℝ)))) l :=
        limsup_le_limsup (.of_forall hle)
    _ = ENNReal.ofReal (∫ x, (g n x : ℝ) ∂L) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp (hX n)).limsup_eq
    _ = ∫⁻ x, g n x ∂L := by
        rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
          ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal L _).ne]

/-- If the weak limit has infinite mass, the integral of the constant one against it is zero.
Thus the total masses of the finite source measures tend to zero, and the outer measures of
any family of sets have zero limit superior. -/
theorem TendstoInOuterDistribution.limsup_measure_eq_zero_of_not_isFiniteMeasure
    [∀ i, IsFiniteMeasure (μ i)] (h : TendstoInOuterDistribution X l L μ)
    (hL : ¬ IsFiniteMeasure L) (s : ∀ i, Set (Ω i)) :
    limsup (fun i ↦ μ i (s i)) l = 0 := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have h1 := h 1
  simp only [FunLike.coe_one, Pi.one_apply, outerIntegral_const, one_mul, integral_const,
    smul_eq_mul, mul_one, measureReal_def, not_isFiniteMeasure_iff.1 hL,
    ENNReal.toReal_top] at h1
  have h2 : Tendsto (fun i ↦ μ i univ) l (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_toReal, measure_ne_top] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  refine le_antisymm ?_ zero_le
  calc limsup (fun i ↦ μ i (s i)) l ≤ limsup (fun i ↦ μ i univ) l :=
        limsup_le_limsup (.of_forall fun i ↦ measure_mono (subset_univ _))
    _ = 0 := h2.limsup_eq

/-- **Portmanteau theorem, closed sets**: if `X i` converges weakly to `L`, then the limit
superior of the outer probabilities that `X i` lies in a closed set `F` is at most `L F`.
The proof adapts Mathlib's `MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto`,
with outer integrals bounding the outer probabilities. -/
theorem TendstoInOuterDistribution.limsup_measure_preimage_le [HasOuterApproxClosed E]
    [OpensMeasurableSpace E] [∀ i, IsFiniteMeasure (μ i)]
    (h : TendstoInOuterDistribution X l L μ) {F : Set E} (hF : IsClosed F) :
    limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F := by
  by_cases! hL : ¬ IsFiniteMeasure L
  · exact (h.limsup_measure_eq_zero_of_not_isFiniteMeasure hL (fun i ↦ X i ⁻¹' F)).trans_le zero_le
  exact limsup_measure_preimage_le_of_tendsto_outerIntegral
    (fun n ↦ hF.apprSeq n) (fun n ↦ HasOuterApproxClosed.indicator_le_apprSeq hF n)
    (fun n x ↦ HasOuterApproxClosed.apprSeq_apply_le_one hF n x)
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF L)
    fun n ↦ h ((hF.apprSeq n).comp _ NNReal.isometry_coe.lipschitzWith)

/-- The upper half of the converse portmanteau theorem: if the outer probabilities of closed sets
satisfy `limsup μ i (X i ⁻¹' F) ≤ L F`, then for every bounded continuous `f` the outer integrals of
`f ∘ X i` are eventually below `∫ f dL + ε`. -/
private theorem eventually_outerIntegral_lt_of_forall_limsup_le [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (hX : ∀ F : Set E, IsClosed F → limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F) (f : E →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, outerIntegral (μ i) (fun ω ↦ f (X i ω)) < ∫ x, f x ∂L + ε := by
  -- Cut `[-‖f‖, ‖f‖ + 1)` into `k + 1` intervals of length `h < ε / 2`, at the levels
  -- `-‖f‖ + (j + 1) h`, `j < k`, and compare `f` with the step functions of its superlevel sets.
  set M : ℝ := 2 * ‖f‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M / ε)
  set h : ℝ := M / (k + 1) with hh_def
  have hh : 0 < h := by positivity
  have hkh : (k + 1) * h = M := by rw [hh_def]; field_simp
  have hhε : h < ε / 2 := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  set δ : ℝ := ε / (2 * M) with hδ_def
  have hδ : 0 < δ := by positivity
  set F : ℕ → Set E := fun j ↦ f ⁻¹' Ici (-‖f‖ + (j + 1) * h) with hF_def
  have hF (j : ℕ) : IsClosed (F j) := isClosed_Ici.preimage f.continuous
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range k, μ i (X i ⁻¹' F j) < L (F j) + ENNReal.ofReal δ :=
    (Filter.eventually_all_finset _).2 fun j _ ↦ eventually_lt_of_limsup_lt
      ((hX _ (hF j)).trans_lt (ENNReal.lt_add_right (measure_ne_top L _) (by simp [hδ])))
  have hlow := add_sum_mul_measureReal_le_integral L f.continuous.measurable (f.integrable L)
    (ae_of_all _ f.neg_norm_le_apply) hh k
  filter_upwards [hev] with i hi
  have hreal (j : ℕ) (hj : j ∈ Finset.range k) :
      (μ i).real (X i ⁻¹' F j) ≤ L.real (F j) + δ := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hδ.le,
      ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (by finiteness) (hi j hj).le
  -- The upper step function, with outer probabilities.
  have hup : outerIntegral (μ i) (fun ω ↦ f (X i ω)) ≤
      -‖f‖ + h + ∑ j ∈ Finset.range k, h * (μ i).real (X i ⁻¹' F j) := by
    have := outerIntegral_le_of_le_add_sum_indicator (μ := μ i) (f := fun ω ↦ f (X i ω))
      ((f.exists_le_comp (μ i) (X i)).imp fun _ hu ↦ ⟨hu.2.1, ae_of_all _ hu.2.2⟩)
      (-‖f‖ + h) (Finset.range k) (fun _ _ ↦ hh.le) (fun j ↦ X i ⁻¹' F j) fun ω ↦ by
        simp only [hF_def, preimage_preimage]
        exact (lt_add_sum_mul_indicator_preimage_Ici (fun ω ↦ f (X i ω)) ω hh k (-‖f‖)
          (by linarith [f.apply_le_norm (X i ω)])).le
    rwa [probReal_univ, mul_one] at this
  have hsum : ∑ j ∈ Finset.range k, h * (μ i).real (X i ⁻¹' F j) ≤
      ∑ j ∈ Finset.range k, h * L.real (F j) + k * h * δ := by
    calc ∑ j ∈ Finset.range k, h * (μ i).real (X i ⁻¹' F j)
        ≤ ∑ j ∈ Finset.range k, h * (L.real (F j) + δ) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hreal j hj) hh.le
      _ = ∑ j ∈ Finset.range k, h * L.real (F j) + k * h * δ := by
          simp [mul_add, Finset.sum_add_distrib, mul_assoc]
  have hkhδ : k * h * δ ≤ ε / 2 := by
    have : k * h ≤ M := by nlinarith
    calc k * h * δ ≤ M * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = ε / 2 := by rw [hδ_def]; field_simp
  linarith

/-- **Portmanteau theorem, converse**: if for every closed set `F` the limit superior of the outer
probabilities that `X i` lies in `F` is at most `L F`, then `X i` converges weakly to `L`. No
measurability of the maps `X i` is needed. -/
theorem tendstoInOuterDistribution_of_forall_limsup_le [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (hX : ∀ F : Set E, IsClosed F → limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F) :
    TendstoInOuterDistribution X l L μ := by
  intro f
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- Apply the upper bound to `-f`: the inner integrals of `f ∘ X i` are eventually above `b`.
    filter_upwards [eventually_outerIntegral_lt_of_forall_limsup_le hX (-f) (sub_pos.2 hb)]
      with i hi
    have hinner : b < innerIntegral (μ i) (fun ω ↦ f (X i ω)) := by
      rw [innerIntegral_def, Pi.neg_def]
      simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hi
      linarith
    exact hinner.trans_le (innerIntegral_le_outerIntegral (f.exists_comp_le (μ i) (X i))
      (f.exists_le_comp (μ i) (X i)))
  · simpa using eventually_outerIntegral_lt_of_forall_limsup_le hX f (sub_pos.2 hb)

/-- **Portmanteau theorem, closed sets**: weak convergence in the sense of Hoffmann-Jørgensen is
equivalent to `limsup μ i (X i ⁻¹' F) ≤ L F` for every closed set `F`, with outer probabilities. -/
theorem tendstoInOuterDistribution_iff_limsup_le [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L] :
    TendstoInOuterDistribution X l L μ ↔
      ∀ F : Set E, IsClosed F → limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F :=
  ⟨fun h _ hF ↦ h.limsup_measure_preimage_le hF, tendstoInOuterDistribution_of_forall_limsup_le⟩

/-- **Portmanteau theorem, open sets**: weak convergence in the sense of Hoffmann-Jørgensen is
equivalent to `L G ≤ liminf (1 - μ i (X i ⁻¹' Gᶜ))` for every open set `G`, with the inner
probabilities `1 - μ i (X i ⁻¹' Gᶜ)`. -/
theorem tendstoInOuterDistribution_iff_le_liminf [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L] :
    TendstoInOuterDistribution X l L μ ↔
      ∀ G : Set E, IsOpen G → L G ≤ liminf (fun i ↦ 1 - μ i (X i ⁻¹' Gᶜ)) l := by
  rw [tendstoInOuterDistribution_iff_limsup_le]
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- For a closed `F = Gᶜ`, both conditions say `limsup μ i (X i ⁻¹' F) + L G ≤ 1`.
  have key (F : Set E) (hF : IsClosed F) :
      limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F ↔
        L Fᶜ ≤ liminf (fun i ↦ 1 - μ i (X i ⁻¹' F)) l := by
    have hle : limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ 1 :=
      limsup_le_of_le (by isBoundedDefault) (.of_forall fun i ↦ prob_le_one)
    -- The closed-set condition: add `L Fᶜ` to both sides and use `L F + L Fᶜ = 1`.
    have hclosed : limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F ↔
        limsup (fun i ↦ μ i (X i ⁻¹' F)) l + L Fᶜ ≤ 1 := by
      rw [← prob_add_prob_compl (μ := L) hF.measurableSet,
        ENNReal.add_le_add_iff_right (by finiteness)]
    -- The open-set condition: `liminf (1 - μ i (X i ⁻¹' F)) = 1 - limsup μ i (X i ⁻¹' F)`.
    have hopen : L Fᶜ ≤ liminf (fun i ↦ 1 - μ i (X i ⁻¹' F)) l ↔
        limsup (fun i ↦ μ i (X i ⁻¹' F)) l + L Fᶜ ≤ 1 := by
      rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top,
        ENNReal.le_sub_iff_add_le_left (hle.trans_lt ENNReal.one_lt_top).ne hle]
    exact hclosed.trans hopen.symm
  constructor
  · intro h G hG
    simpa using (key Gᶜ hG.isClosed_compl).1 (h _ hG.isClosed_compl)
  · intro h F hF
    exact (key F hF).2 (by simpa using h Fᶜ hF.isOpen_compl)

/-- Open-set portmanteau upper bound: if `X i` converges weakly to `L` along a non-trivial filter,
`G` is open, and eventually `(μ i).real (X i ⁻¹' G) ≤ c`, then `L G ≤ ENNReal.ofReal c`. -/
theorem TendstoInOuterDistribution.measure_le_of_eventually_measureReal_le
    [HasOuterApproxClosed E] [OpensMeasurableSpace E] [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
    (h : TendstoInOuterDistribution X l L μ) {G : Set E} (hG : IsOpen G) {c : ℝ}
    (hle : ∀ᶠ i in l, (μ i).real (X i ⁻¹' G) ≤ c) :
    L G ≤ ENNReal.ofReal c := by
  have := h.isProbabilityMeasure
  refine (tendstoInOuterDistribution_iff_le_liminf.1 h G hG).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
  obtain ⟨i, hi1, hi2⟩ := (hb.and hle).exists
  have hinner : 1 - μ i (X i ⁻¹' Gᶜ) ≤ μ i (X i ⁻¹' G) := by
    simpa only [preimage_compl] using (μ i).one_sub_measure_compl_le (X i ⁻¹' G)
  calc b ≤ μ i (X i ⁻¹' G) := hi1.trans hinner
    _ ≤ ENNReal.ofReal c := by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hi2

end Topological

/-- **Weak convergence to a tight limit implies asymptotic tightness.** -/
theorem TendstoInOuterDistribution.isAsymptoticallyTight [PseudoMetricSpace E] [Nonempty E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ∀ i, Ω i → E} {l : Filter ι}
    {L : Measure E} {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    (h : TendstoInOuterDistribution X l L μ) (hL : IsTightMeasureSet {L}) :
    IsAsymptoticallyTight X l μ := by
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hL
    (ENNReal.ofReal (ε / 2)) (by simpa using hε)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  refine ⟨insert x₀ K, hK.insert x₀, insert_nonempty x₀ K, fun δ hδ ↦ ?_⟩
  -- The points at distance at least `δ` from `insert x₀ K` form a closed set missing `K`.
  have hF : IsClosed {x | δ ≤ Metric.infDist x (insert x₀ K)} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hFK : {x | δ ≤ Metric.infDist x (insert x₀ K)} ⊆ Kᶜ := fun x hx hxK ↦
    (Metric.infDist_zero_of_mem (mem_insert_of_mem x₀ hxK) ▸ hx : δ ≤ 0).not_gt hδ
  have hlt : limsup (fun i ↦ μ i (X i ⁻¹' {x | δ ≤ Metric.infDist x (insert x₀ K)})) l <
      ENNReal.ofReal ε :=
    ((h.limsup_measure_preimage_le hF).trans ((measure_mono hFK).trans (hLK L rfl))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  exact ENNReal.toReal_le_of_le_ofReal hε.le hi.le

/-- **Weak convergence implies boundedness in probability**: if `X i` converges weakly, then for
every `ε > 0` there is `C > 0` such that eventually the outer probability of `C < ‖X i‖` is at
most `ε`. -/
theorem TendstoInOuterDistribution.isBoundedInProbabilityAlong [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ∀ i, Ω i → E} {l : Filter ι}
    {L : Measure E} {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    (h : TendstoInOuterDistribution X l L μ) : IsBoundedInProbabilityAlong μ X l := by
  rw [isBoundedInProbabilityAlong_iff]
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  -- A radius `C ≥ 1` whose closed tail `{C ≤ ‖z‖}` is asymptotically small along `X`.
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧
      limsup (fun i ↦ μ i (X i ⁻¹' {z | C ≤ ‖z‖})) l < ENNReal.ofReal ε := by
    by_cases hL : IsFiniteMeasure L
    · obtain ⟨n, hn, hn1⟩ := (((Measure.tendsto_measure_nndist_ge_atTop L 0).eventually
        (gt_mem_nhds hε')).and (eventually_ge_atTop 1)).exists
      have hset : {z : E | (n : ℝ≥0) ≤ nnDist 0 z} = {z | (n : ℝ) ≤ ‖z‖} := by
        ext z
        simp [← NNReal.coe_le_coe]
      exact ⟨n, Nat.one_le_cast.2 hn1, (h.limsup_measure_preimage_le
        (isClosed_le continuous_const continuous_norm)).trans_lt (hset ▸ hn)⟩
    · exact ⟨1, le_rfl,
        (h.limsup_measure_eq_zero_of_not_isFiniteMeasure hL _).trans_lt hε'⟩
  refine ⟨C, zero_lt_one.trans_le hC1, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hC] with i hi
  have hsub : {ω | C < ‖X i ω‖} ⊆ X i ⁻¹' {z | C ≤ ‖z‖} := fun ω hω ↦ (le_of_lt hω : C ≤ ‖X i ω‖)
  exact ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono hsub).trans hi.le)

section PseudoEMetric

variable [MeasurableSpace E] {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E}
  {μ : ∀ i, Measure (Ω i)}

/-- **Portmanteau theorem, Lipschitz functions**: weak convergence in the sense of
Hoffmann-Jørgensen is equivalent to convergence of the outer integrals of `f ∘ X i` to `∫ f dL` for
every bounded Lipschitz `f`. -/
theorem tendstoInOuterDistribution_iff_forall_lipschitz [PseudoEMetricSpace E]
    [OpensMeasurableSpace E] [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L] :
    TendstoInOuterDistribution X l L μ ↔ ∀ f : E →ᵇ ℝ, (∃ K, LipschitzWith K f) →
      Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) := by
  refine ⟨fun h f _ ↦ h f, fun h ↦ tendstoInOuterDistribution_of_forall_limsup_le fun F hF ↦ ?_⟩
  -- Approximate the indicator of `F` from above by thickened indicators, which are Lipschitz, as
  -- in Mathlib's `MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`.
  have hδ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  refine limsup_measure_preimage_le_of_tendsto_outerIntegral
    (fun n ↦ thickenedIndicator (hδ n) F)
    (fun n ↦ by simpa only [Pi.one_def] using indicator_le_thickenedIndicator (hδ n) F)
    (fun n x ↦ thickenedIndicator_le_one (hδ n) F x)
    (tendsto_lintegral_thickenedIndicator_of_isClosed L hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ ?_
  exact h ((thickenedIndicator (hδ n) F).comp _ NNReal.isometry_coe.lipschitzWith)
    ⟨_, NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator (hδ n) F)⟩

/-- **Slutsky's lemma** for weak convergence in the sense of Hoffmann-Jørgensen: if `X i`
converges weakly to `L` and `dist (Y i) (X i)` tends to `0` in outer probability, then `Y i`
converges weakly to `L`. Neither the maps nor their distances need be measurable. -/
theorem TendstoInOuterDistribution.of_tendstoInProbability_dist [PseudoMetricSpace E]
    [OpensMeasurableSpace E] [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    {Y : ∀ i, Ω i → E} (h : TendstoInOuterDistribution X l L μ)
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInOuterDistribution Y l L μ := by
  refine tendstoInOuterDistribution_iff_forall_lipschitz.2 fun f ⟨K, hK⟩ ↦
    (h f).congr_dist (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  set η : ℝ := ε / (2 * (K + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hKη : K * η < ε / 2 := by
    rw [hη_def, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have htail : Tendsto (fun i ↦ 2 * ‖f‖ * (μ i).real {ω | η ≤ dist (Y i ω) (X i ω)}) l
      (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendstoInProbability_iff_dist.1 hXY η hη)
    simpa [Function.comp_def, measureReal_def] using this.const_mul (2 * ‖f‖)
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [Real.dist_0_eq_abs, abs_dist, dist_comm, Real.dist_eq]
  calc _ ≤ K * η + 2 * ‖f‖ * (μ i).real {ω | η ≤ dist (Y i ω) (X i ω)} :=
        abs_outerIntegral_sub_outerIntegral_le_of_lipschitzWith f hK (X i) (Y i) hη.le
    _ < ε / 2 + ε / 2 := add_lt_add hKη hi
    _ = ε := add_halves ε

/-- Outer weak convergence to a point mass is convergence in outer probability to that point. -/
theorem tendstoInOuterDistribution_dirac_iff [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [∀ i, IsProbabilityMeasure (μ i)] {c : E} :
    TendstoInOuterDistribution X l (Measure.dirac c) μ ↔ TendstoInProbability μ X l c := by
  constructor
  · intro h
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
    have hc : IsClosed {x : E | ε ≤ dist x c} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    refine tendsto_of_le_liminf_of_limsup_le zero_le ((h.limsup_measure_preimage_le hc).trans ?_)
    simp [Measure.dirac_apply' _ hc.measurableSet, hε.not_ge]
  · intro h
    have hconst : TendstoInOuterDistribution (fun i (_ : Ω i) ↦ c) l (Measure.dirac c) μ := by
      refine tendstoInOuterDistribution_iff.2 fun f ↦ ?_
      rw [integral_dirac' f c f.continuous.stronglyMeasurable]
      simp [outerIntegral_const, tendsto_const_nhds]
    apply hconst.of_tendstoInProbability_dist
    simpa [tendstoInProbability_iff_dist] using h

end PseudoEMetric

end TauCeti
