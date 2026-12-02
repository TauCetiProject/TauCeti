/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.MeasureTheory.Integral.OuterIntegral.Basic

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

## Main definitions

* `TauCeti.TendstoInOuterDistribution X l L μ`: weak convergence in the sense of
  Hoffmann-Jørgensen.
* `TauCeti.IsAsymptoticallyTight X l μ`: for every `ε > 0` a nonempty compact `K` such that,
  for every `δ > 0`, eventually `X i` lies at distance at least `δ` from `K` with outer
  probability at most `ε`.

## Main results

* `TauCeti.tendstoInOuterDistribution_iff_tendstoInDistribution`: for almost everywhere
  measurable maps, weak convergence is Mathlib's convergence in distribution.
* `TauCeti.outerIntegral_comp_eq_integral`: the outer integral of a bounded continuous function
  of an almost everywhere measurable map is its integral.
* `TauCeti.TendstoInOuterDistribution.comp`: the continuous mapping theorem.
* `TauCeti.TendstoInOuterDistribution.tendstoInDistribution_comp`: a measurable continuous image
  of a weakly convergent sequence converges in distribution.
* `TauCeti.tendstoInOuterDistribution_unique`: weak limits are unique among finite measures.
* `TauCeti.TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral`: weakly
  convergent maps are asymptotically measurable.
* `TauCeti.TendstoInOuterDistribution.limsup_measure_preimage_le`: the closed-set half of the
  portmanteau theorem, with outer probabilities.
* `TauCeti.TendstoInOuterDistribution.isAsymptoticallyTight`: a sequence converging weakly to a
  tight limit is asymptotically tight.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd edition,
  Springer, 2023, §1.3: Definition 1.3.3, Theorems 1.3.4 and 1.3.6, Definition 1.3.7 and
  Lemma 1.3.8.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal BoundedContinuousFunction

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

/-- Under a finite measure, the outer integral of `f ∘ Y` for a bounded continuous `f` and an
almost everywhere measurable `Y` is the integral. -/
theorem outerIntegral_comp_eq_integral [OpensMeasurableSpace E] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsFiniteMeasure ν] {Y : Ω₀ → E}
    (hY : AEMeasurable Y ν) (f : E →ᵇ ℝ) :
    outerIntegral ν (fun ω ↦ f (Y ω)) = ∫ ω, f (Y ω) ∂ν :=
  outerIntegral_eq_integral_of_aemeasurable (f.continuous.measurable.comp_aemeasurable hY)
    ⟨fun _ ↦ ‖f‖, measurable_const, fun ω ↦ (le_abs_self _).trans (f.norm_coe_le_norm (Y ω))⟩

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

/-- Weak convergence gives convergence of the inner integrals of `f ∘ X i` too. -/
theorem TendstoInOuterDistribution.tendsto_innerIntegral (h : TendstoInOuterDistribution X l L μ)
    (f : E →ᵇ ℝ) :
    Tendsto (fun i ↦ innerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) := by
  have := (h (-f)).neg
  simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg, neg_neg] at this
  simpa only [innerIntegral_def, Pi.neg_def] using this

/-- **Asymptotic measurability**: if `X i` converges weakly, then for every bounded continuous
`f` the outer and inner integrals of `f ∘ X i` are asymptotically equal. -/
theorem TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral
    (h : TendstoInOuterDistribution X l L μ) (f : E →ᵇ ℝ) :
    Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω)) -
      innerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 0) := by
  simpa only [sub_self] using (h f).sub (h.tendsto_innerIntegral f)

/-- **Portmanteau theorem, closed sets**: if `X i` converges weakly to `L`, then the limit
superior of the outer probabilities that `X i` lies in a closed set `F` is at most `L F`. -/
theorem TendstoInOuterDistribution.limsup_measure_preimage_le [HasOuterApproxClosed E]
    [OpensMeasurableSpace E] [∀ i, IsFiniteMeasure (μ i)]
    (h : TendstoInOuterDistribution X l L μ) {F : Set E} (hF : IsClosed F) :
    limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ L F := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  by_cases hL : IsFiniteMeasure L
  swap
  · -- An infinite limit has `∫ 1 dL = 0`, which forces the total masses `μ i univ` to `0`.
    have h1 := h 1
    simp only [FunLike.coe_one, Pi.one_apply, outerIntegral_const, one_mul, integral_const,
      smul_eq_mul, mul_one, measureReal_def, not_isFiniteMeasure_iff.1 hL,
      ENNReal.toReal_top] at h1
    have h2 : Tendsto (fun i ↦ μ i univ) l (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_toReal, measure_ne_top] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
    calc limsup (fun i ↦ μ i (X i ⁻¹' F)) l ≤ limsup (fun i ↦ μ i univ) l :=
          limsup_le_limsup (.of_forall fun i ↦ measure_mono (subset_univ _))
      _ = 0 := h2.limsup_eq
      _ ≤ L F := zero_le
  refine ge_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF L)
    (.of_forall fun n ↦ ?_)
  -- The `n`-th continuous approximation of the indicator of `F`, as a real function.
  let g : E →ᵇ ℝ := ⟨⟨fun x ↦ hF.apprSeq n x, NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩,
    (hF.apprSeq n).map_bounded'⟩
  have hg (x : E) : g x = hF.apprSeq n x := rfl
  have hle (i : ι) :
      μ i (X i ⁻¹' F) ≤ ENNReal.ofReal (outerIntegral (μ i) (fun ω ↦ g (X i ω))) := by
    rw [← ofReal_measureReal, ← outerIntegral_indicator_one]
    refine ENNReal.ofReal_le_ofReal (outerIntegral_mono (fun ω ↦ ?_)
      ⟨fun _ ↦ 1, measurable_const, integrable_const 1, fun ω ↦ ?_⟩
      ⟨0, integrable_zero _ _ _, .of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω⟩)
    · by_cases hω : ω ∈ X i ⁻¹' F
      · simp [hω, hg, HasOuterApproxClosed.apprSeq_apply_eq_one hF n hω]
      · simp [hω, hg]
    · simpa [hg] using HasOuterApproxClosed.apprSeq_apply_le_one hF n (X i ω)
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h g)
  calc limsup (fun i ↦ μ i (X i ⁻¹' F)) l
      ≤ limsup (fun i ↦ ENNReal.ofReal (outerIntegral (μ i) (fun ω ↦ g (X i ω)))) l :=
        limsup_le_limsup (.of_forall hle)
    _ = ENNReal.ofReal (∫ x, g x ∂L) := hlim.limsup_eq
    _ = ∫⁻ x, hF.apprSeq n x ∂L := by
        simp_rw [hg]
        rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
          ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal L _).ne]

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

end TauCeti
