/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Filter operations for convergence in distribution

Mathlib defines `MeasureTheory.TendstoInDistribution X l Z μ μ'` along an arbitrary filter `l`,
packaging pointwise almost-everywhere measurability together with weak convergence of the laws in
`MeasureTheory.ProbabilityMeasure`. This file supplies basic filter operations for
`TendstoInDistribution`: precomposition along a `Filter.Tendsto` map of indices, monotonicity in the
index filter, congruence under eventual equality of pushforward laws (allowing different sample
spaces), eventual almost-everywhere congruence along the filter, and the sequential
characterization for countably generated index filters. It also records that random variables
converging in distribution are bounded in probability, the portmanteau theorem for sets whose
frontier the limit avoids, and the mapping theorem: convergence in
distribution is preserved by maps continuous at almost every point of the limit law.

Finally it proves Slutsky's lemma in the generality of asymptotic statistics, where a statistic
of a sample of size `n` lives on its own sample space: the probability spaces vary with the index,
the index filter is arbitrary, and the maps compared need not have a measurable distance, since
convergence in probability (`TauCeti.TendstoInProbability`) measures deviations with the outer
measure. The proof compares integrals of bounded Lipschitz test functions, which determine weak
convergence along any filter
(`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lipschitz_integral_tendsto`).

## Main statements

* `MeasureTheory.TendstoInDistribution.comp_tendsto` — precompose the index along a filter limit.
* `MeasureTheory.TendstoInDistribution.mono_left` — weaken the index filter.
* `MeasureTheory.TendstoInDistribution.congr_map` — transfer convergence in distribution between
  random variables with eventually equal pushforward laws (possibly on different probability
  spaces).
* `MeasureTheory.TendstoInDistribution.congr'` — replace random variables eventually almost
  everywhere along the index filter.
* `MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto` — along a countably generated filter,
  convergence in distribution is equivalent to convergence in distribution along every sequence
  tending to the filter.
* `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt` — the mapping theorem: along a
  countably generated filter, `g ∘ Xᵢ → g ∘ Z` in distribution when `g` is almost everywhere
  measurable for the laws of the `Xᵢ` and continuous at almost every point for the law of `Z`.
* `MeasureTheory.TendstoInDistribution.tendsto_measure_preimage_of_null_frontier` — the
  portmanteau theorem: `μᵢ {Xᵢ ∈ s} → μ' {Z ∈ s}` when `Z` almost surely avoids the frontier of
  `s`.
* `MeasureTheory.TendstoInDistribution.exists_measure_nnnorm_ge_le` — convergence in distribution
  implies boundedness in probability: for every `ε > 0` some radius `R` eventually has
  `μᵢ {‖Xᵢ‖ ≥ R} ≤ ε`.
* `MeasureTheory.TendstoInDistribution.of_tendstoInProbability_dist` — **Slutsky's lemma**: if
  `Xᵢ → Z` in distribution and `dist Yᵢ Xᵢ → 0` in probability, then `Yᵢ → Z` in distribution.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability` — **Slutsky's lemma, joint
  form**: if `Yᵢ → Z` in distribution and `Wᵢ → c` in probability, then `(Yᵢ, Wᵢ) → (Z, c)` in
  distribution.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 2.7
  (iv) and (v).
-/

public section

open Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

variable {ι κ E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {mE : MeasurableSpace E} [TopologicalSpace E] [OpensMeasurableSpace E]

/-- Precomposing the index of a family of random variables with a function tending to `l` preserves
convergence in distribution. -/
protected theorem TendstoInDistribution.comp_tendsto {l : Filter ι} {l' : Filter κ}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {f : κ → ι}
    (h : TendstoInDistribution X l Z μ μ') (hf : Tendsto f l' l) :
    TendstoInDistribution (fun k ↦ X (f k)) l' Z (fun k ↦ μ (f k)) μ' where
  forall_aemeasurable k := h.forall_aemeasurable (f k)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hf

/-- Convergence in distribution is monotone in the index filter. -/
protected theorem TendstoInDistribution.mono_left {l₁ l₂ : Filter ι}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l₂ Z μ μ') (hl : l₁ ≤ l₂) :
    TendstoInDistribution X l₁ Z μ μ' :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Convergence in distribution depends only on the eventual pushforward laws of the random
variables and the law of the limit, allowing both the index sample spaces and the limit space to
change. Pointwise almost-everywhere measurability of the replacement family and limit is required
because `TendstoInDistribution` records them globally and `Measure.map` is totalized to a Dirac
measure on non-almost-everywhere-measurable functions. -/
protected theorem TendstoInDistribution.congr_map {l : Filter ι}
    {Ω₂ : ι → Type*} {m₂ : ∀ i, MeasurableSpace (Ω₂ i)}
    {μ₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (μ₂ i)]
    {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {X : (i : ι) → Ω i → E} {Y : (i : ι) → Ω₂ i → E} {Z : Ω' → E} {W : Ω'' → E}
    (h : TendstoInDistribution X l Z μ μ')
    (hY : ∀ i, AEMeasurable (Y i) (μ₂ i)) (hW : AEMeasurable W μ'')
    (hXY : ∀ᶠ i in l, (μ i).map (X i) = (μ₂ i).map (Y i))
    (hZW : μ'.map Z = μ''.map W) :
    TendstoInDistribution Y l W μ₂ μ'' where
  forall_aemeasurable := hY
  aemeasurable_limit := hW
  tendsto := by
    have hlim : (μ'.map Z).toProbabilityMeasure = (μ''.map W).toProbabilityMeasure :=
      Subtype.ext hZW
    rw [← hlim]
    refine h.tendsto.congr' ?_
    filter_upwards [hXY] with i hi
    exact Subtype.ext hi

/-- Convergence in distribution is preserved when the random variables are modified on null sets
eventually along the index filter and at the limit. Pointwise almost-everywhere measurability of
the replacement family is required at all indices because `TendstoInDistribution` records it
globally. -/
protected theorem TendstoInDistribution.congr' {l : Filter ι}
    {X Y : (i : ι) → Ω i → E} {Z T : Ω' → E}
    (h : TendstoInDistribution X l Z μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXY : ∀ᶠ i in l, X i =ᵐ[μ i] Y i) (hZT : Z =ᵐ[μ'] T) :
    TendstoInDistribution Y l T μ μ' :=
  h.congr_map hY (h.aemeasurable_limit.congr hZT)
    (hXY.mono fun _ hi ↦ Measure.map_congr hi) (Measure.map_congr hZT)

/-- Along a countably generated filter, convergence in distribution is equivalent to convergence in
distribution along every sequence tending to that filter. -/
theorem tendstoInDistribution_iff_forall_seq_tendsto {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ u : ℕ → ι, Tendsto u atTop l →
        TendstoInDistribution (fun n ↦ X (u n)) atTop Z (fun n ↦ μ (u n)) μ' where
  mp h _ hu := h.comp_tendsto hu
  mpr h :=
    { forall_aemeasurable := hX
      aemeasurable_limit := hZ
      tendsto := tendsto_iff_seq_tendsto.2 fun u hu ↦ (h u hu).tendsto }

/-- **The mapping theorem for convergence in distribution.** Along a countably generated filter, if
`X i` converges in distribution to `Z` and `g` is almost everywhere measurable for the law of every
`X i` and continuous at almost every point for the law of `Z`, then `g ∘ X i` converges in
distribution to `g ∘ Z`. This is an almost-everywhere-continuous analogue of Mathlib's
`MeasureTheory.TendstoInDistribution.continuous_comp`, for maps with discontinuities that the limit
law does not charge, under the additional assumptions that `E` has `HasOuterApproxClosed` and that
`l` is countably generated. -/
theorem TendstoInDistribution.comp_of_ae_continuousAt [HasOuterApproxClosed E] {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F} (h : TendstoInDistribution X l Z μ μ')
    (hmeas : ∀ i, AEMeasurable g ((μ i).map (X i)))
    (hcont : ∀ᵐ x ∂μ'.map Z, ContinuousAt g x) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' := by
  have hmeasZ : AEMeasurable g (μ'.map Z) := TauCeti.aemeasurable_of_ae_continuousAt hcont
  refine ⟨fun i ↦ (hmeas i).comp_aemeasurable (h.forall_aemeasurable i),
    hmeasZ.comp_aemeasurable h.aemeasurable_limit, ?_⟩
  have hX (i : ι) : ((μ i).map (X i)).toProbabilityMeasure.map g =
      ((μ i).map (g ∘ X i)).toProbabilityMeasure := by
    rw [← Measure.toProbabilityMeasure_map, Measure.toProbabilityMeasure_inj]
    exact AEMeasurable.map_map_of_aemeasurable (hmeas i) (h.forall_aemeasurable i)
  have hZ : (μ'.map Z).toProbabilityMeasure.map g = (μ'.map (g ∘ Z)).toProbabilityMeasure := by
    rw [← Measure.toProbabilityMeasure_map, Measure.toProbabilityMeasure_inj]
    exact AEMeasurable.map_map_of_aemeasurable hmeasZ h.aemeasurable_limit
  have hlim := ProbabilityMeasure.tendsto_map_of_ae_continuousAt h.tendsto
    (fun i ↦ by simpa using hmeas i) (by simpa using hcont)
  rw [hZ] at hlim
  exact hlim.congr hX

/-- **The portmanteau theorem for convergence in distribution.** If `X i` converges in distribution
to `Z` and the limit almost surely avoids the frontier of a set `s`, then the probability that
`X i` lies in `s` converges to the probability that `Z` lies in `s`. The set `s` need not be
measurable. -/
theorem TendstoInDistribution.tendsto_measure_preimage_of_null_frontier [HasOuterApproxClosed E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z μ μ')
    {s : Set E} (hs : μ' (Z ⁻¹' frontier s) = 0) :
    Tendsto (fun i ↦ μ i (X i ⁻¹' s)) l (𝓝 (μ' (Z ⁻¹' s))) := by
  -- The measurable case, applied to the interior and to the closure of `s`.
  have key (t : Set E) (ht : MeasurableSet t) (hts : frontier t ⊆ frontier s) :
      Tendsto (fun i ↦ μ i (X i ⁻¹' t)) l (𝓝 (μ' (Z ⁻¹' t))) := by
    have h0 : ((μ'.map Z).toProbabilityMeasure : Measure E) (frontier t) = 0 := by
      rw [Measure.coe_toProbabilityMeasure,
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_frontier]
      exact measure_mono_null (Set.preimage_mono hts) hs
    simpa only [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) ht,
      Measure.map_apply_of_aemeasurable h.aemeasurable_limit ht] using
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto h0
  have hle : μ' (Z ⁻¹' closure s) ≤ μ' (Z ⁻¹' interior s) := by
    rw [closure_eq_interior_union_frontier, Set.preimage_union]
    exact (measure_union_le _ _).trans_eq (by rw [hs, add_zero])
  have hint : μ' (Z ⁻¹' interior s) = μ' (Z ⁻¹' s) :=
    le_antisymm (measure_mono (Set.preimage_mono interior_subset))
      ((measure_mono (Set.preimage_mono subset_closure)).trans hle)
  have hcl : μ' (Z ⁻¹' closure s) = μ' (Z ⁻¹' s) :=
    le_antisymm (hle.trans_eq hint) (measure_mono (Set.preimage_mono subset_closure))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hint ▸ key _ isOpen_interior.measurableSet frontier_interior_subset)
    (hcl ▸ key _ isClosed_closure.measurableSet frontier_closure_subset)
    (fun i ↦ measure_mono (Set.preimage_mono interior_subset))
    (fun i ↦ measure_mono (Set.preimage_mono subset_closure))

section BoundedInProbability

variable {ι E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Convergence in distribution implies boundedness in probability.** If `Xᵢ → Z` in
distribution, then for every `ε > 0` there is a radius `R` such that eventually
`μᵢ {‖Xᵢ‖ ≥ R} ≤ ε`. -/
theorem TendstoInDistribution.exists_measure_nnnorm_ge_le {l : Filter ι}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ μ') {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in l, μ i {x | R ≤ ‖X i x‖₊} ≤ ε := by
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto h.tendsto 0 hε
  refine ⟨R, hR.mono fun i hi ↦ ?_⟩
  rw [Measure.coe_toProbabilityMeasure, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable i) (measurableSet_le measurable_const (by fun_prop))] at hi
  simpa only [Set.preimage_ofPred_eq, nnDist_zero_left] using hi

end BoundedInProbability

section Slutsky

variable {ι E F Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Coupling estimate for a bounded Lipschitz test function.** If `f` is `K`-Lipschitz with
oscillation at most `C`, then for `δ ≥ 0` the expectations of `f (Y ω)` and `f (X ω)` differ by
at most `K δ + C μ {δ ≤ dist (Y ω) (X ω)}`. The set is measured by the outer measure, so the
distance between `X` and `Y` need not be measurable. -/
theorem abs_integral_sub_integral_le_of_lipschitzWith {α : Type*} {_ : MeasurableSpace α}
    {ν : Measure α} [IsProbabilityMeasure ν] {f : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f)
    {C : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C) {X Y : α → E} (hX : AEMeasurable X ν)
    (hY : AEMeasurable Y ν) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ ω, f (Y ω) ∂ν - ∫ ω, f (X ω) ∂ν| ≤ K * δ + C * ν.real {ω | δ ≤ dist (Y ω) (X ω)} := by
  let g : E →ᵇ ℝ := ⟨⟨f, hK.continuous⟩, ⟨C, hC⟩⟩
  have hint {V : α → E} (hV : AEMeasurable V ν) : Integrable (fun ω ↦ f (V ω)) ν :=
    (g.integrable (ν.map V)).comp_aemeasurable hV
  -- Off the measurable hull `S` of `{δ ≤ dist Y X}` the integrand is at most `K δ`.
  set S := toMeasurable ν {ω | δ ≤ dist (Y ω) (X ω)}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hpt (ω : α) : |f (Y ω) - f (X ω)| ≤ K * δ + S.indicator (fun _ ↦ C) ω := by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, ← Real.dist_eq]
      linarith [hC (Y ω) (X ω), mul_nonneg K.coe_nonneg hδ]
    · have hlt : dist (Y ω) (X ω) < δ := not_le.1 fun h ↦ hω (subset_toMeasurable _ _ h)
      rw [Set.indicator_of_notMem hω, add_zero, ← Real.dist_eq]
      exact (hK.dist_le_mul _ _).trans (by gcongr)
  rw [← integral_sub (hint hY) (hint hX), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((integrable_const _).add ((integrable_const C).indicator hS)) (ae_of_all _ hpt)).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _) ((integrable_const C).indicator hS),
    integral_indicator_const _ hS]
  simp [S, Measure.real, measure_toMeasurable, mul_comm]

/-- **Slutsky's lemma on varying probability spaces.** If `Xᵢ → Z` in distribution and the
distance between `Yᵢ` and `Xᵢ` tends to `0` in probability, with each `Yᵢ` almost everywhere
measurable, then `Yᵢ → Z` in distribution. The index filter is arbitrary, the spaces `Ω i` may
vary with `i`, and the distance `dist (Yᵢ ω) (Xᵢ ω)` need not be measurable, its tails being
measured by the outer measure. Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` is the case of a fixed space, a
countably generated filter and a second-countable normed group. -/
theorem TendstoInDistribution.of_tendstoInProbability_dist {X Y : (i : ι) → Ω i → E}
    {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : TauCeti.TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInDistribution Y l Z μ μ' := by
  refine ⟨hY, hXZ.aemeasurable_limit,
    ProbabilityMeasure.tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨K, hK⟩ ↦ ?_⟩
  have hlim := ProbabilityMeasure.tendsto_iff_forall_lipschitz_integral_tendsto.1 hXZ.tendsto f
    ⟨C, hC⟩ ⟨K, hK⟩
  have hf : Measurable f := hK.continuous.measurable
  simp only [Measure.coe_toProbabilityMeasure] at hlim ⊢
  simp only [integral_map (hY _) hf.aestronglyMeasurable,
    integral_map (hXZ.forall_aemeasurable _) hf.aestronglyMeasurable] at hlim ⊢
  -- It remains to show that `∫ f (Yᵢ) - ∫ f (Xᵢ) → 0`: choose `δ` with `K δ < ε / 2`, and then
  -- the tail term of the coupling estimate is eventually below `ε / 2`.
  have hdiff : Tendsto (fun i ↦ ∫ ω, f (Y i ω) ∂(μ i) - ∫ ω, f (X i ω) ∂(μ i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set δ := ε / (2 * (K + 1))
    have hδ : 0 < δ := by positivity
    have hKδ : K * δ < ε / 2 := by
      have : ((K : ℝ) + 1) * δ = ε / 2 := by simp only [δ]; field_simp
      nlinarith
    have htail : Tendsto (fun i ↦ C * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) := by
      have h := TauCeti.tendstoInProbability_iff_dist.1 hXY δ hδ
      simp only [Real.dist_eq, sub_zero, abs_dist] at h
      simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul C
    filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε))] with i hi
    rw [Real.dist_eq, sub_zero]
    linarith [abs_integral_sub_integral_le_of_lipschitzWith hK hC (hXZ.forall_aemeasurable i)
      (hY i) hδ.le]
  simpa using hlim.add hdiff

/-- **Slutsky's lemma on varying probability spaces, joint form.** If `Yᵢ → Z` in distribution
and `Wᵢ → c` in probability for a constant `c`, then `(Yᵢ, Wᵢ) → (Z, c)` in distribution. The
index filter is arbitrary and the spaces `Ω i` may vary with `i`; one of the two factors is
required to be second countable, so that the product σ-algebra contains the open sets of
`E × F`. Mathlib's `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const` is the
case of a fixed space, a countably generated filter and second-countable normed groups. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability [PseudoMetricSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopologyEither E F]
    {Y : (i : ι) → Ω i → E} {W : (i : ι) → Ω i → F} {Z : Ω' → E} {c : F}
    (hYZ : TendstoInDistribution Y l Z μ μ') (hW : TauCeti.TendstoInProbability μ W l c)
    (hWm : ∀ i, AEMeasurable (W i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, W i ω)) l (fun ω ↦ (Z ω, c)) μ μ' := by
  have hY := hYZ.forall_aemeasurable
  have hZ := hYZ.aemeasurable_limit
  -- First `(Yᵢ, c) → (Z, c)`, by testing against the bounded continuous functions `f (·, c)`.
  have hc : TendstoInDistribution (fun i ω ↦ (Y i ω, c)) l (fun ω ↦ (Z ω, c)) μ μ' := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun i ↦ (hY i).prodMk aemeasurable_const) (hZ.prodMk aemeasurable_const)).2 fun f ↦ ?_
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ).1 hYZ
      (f.compContinuous ⟨fun x ↦ (x, c), by fun_prop⟩)
  refine hc.of_tendstoInProbability_dist (fun i ↦ (hY i).prodMk (hWm i)) ?_
  refine TauCeti.tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  simpa [Prod.dist_eq, Real.dist_eq, abs_dist] using TauCeti.tendstoInProbability_iff_dist.1 hW ε hε

end Slutsky

end MeasureTheory
