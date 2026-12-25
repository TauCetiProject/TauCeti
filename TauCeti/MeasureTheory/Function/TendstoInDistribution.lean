/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Topology.ContinuousMap.Bounded.LipschitzApprox

/-!
# Filter operations for convergence in distribution

Mathlib defines `MeasureTheory.TendstoInDistribution X l Z μ μ'` along an arbitrary filter `l`,
packaging pointwise almost-everywhere measurability together with weak convergence of the laws in
`MeasureTheory.ProbabilityMeasure`. This file supplies basic filter operations for
`TendstoInDistribution`: precomposition along a `Filter.Tendsto` map of indices, monotonicity in the
index filter, congruence under eventual equality of pushforward laws (allowing different sample
spaces), eventual almost-everywhere congruence along the filter, transfer along asymptotically
equal expectations of bounded Lipschitz test functions, and the sequential
characterization for countably generated index filters. It also records that random variables
converging in distribution are bounded in probability, the portmanteau theorem for sets whose
frontier the limit avoids, the fact that along a nontrivial filter a closed set eventually carrying
the laws also carries the limit law, and the mapping theorem: convergence in distribution is
preserved by maps continuous at almost every point of the limit law, and reflected by closed
embeddings. A uniform bound on a higher moment also gives convergence of the moments of a
continuous function of the random variables.

## Main statements

* `MeasureTheory.TendstoInDistribution.tendsto_eLpNorm_comp_of_bound` — an eventual uniform
  bound on a moment of order `q > p > 0` of a continuous function gives convergence of its
  `Lᵖ` seminorms.
* `MeasureTheory.TendstoInDistribution.comp_tendsto` — precompose the index along a filter limit.
* `MeasureTheory.TendstoInDistribution.mono_left` — weaken the index filter.
* `MeasureTheory.TendstoInDistribution.congr_map` — transfer convergence in distribution between
  random variables with eventually equal pushforward laws (possibly on different probability
  spaces).
* `MeasureTheory.TendstoInDistribution.congr'` — replace random variables eventually almost
  everywhere along the index filter.
* `MeasureTheory.TendstoInDistribution.of_forall_lipschitzWith_integral_tendsto` — convergence in
  distribution on varying spaces, along any filter, from bounded Lipschitz test functions.
* `MeasureTheory.TendstoInDistribution.congr_dist_integral` — transfer convergence in distribution
  to random variables, possibly on other probability spaces, whose expectations of bounded
  Lipschitz test functions are asymptotically those of the original ones.
* `MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto` — along a countably generated filter,
  convergence in distribution is equivalent to convergence in distribution along every sequence
  tending to the filter.
* `MeasureTheory.tendstoInDistribution_id_iff` — weak convergence of probability measures is
  convergence in distribution of the identity maps.
* `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt` — the mapping theorem: along a
  countably generated filter, `g ∘ Xᵢ → g ∘ Z` in distribution when `g` is almost everywhere
  measurable for the laws of the `Xᵢ` and continuous at almost every point for the law of `Z`.
* `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousWithinAt` — the mapping theorem for
  random variables with values in a set `D` within which `g` is continuous at almost every point.
* `MeasureTheory.TendstoInDistribution.tendsto_measure_preimage_of_null_frontier` — the
  portmanteau theorem: `μᵢ {Xᵢ ∈ s} → μ' {Z ∈ s}` when `Z` almost surely avoids the frontier of
  `s`.
* `Topology.IsClosedEmbedding.tendstoInDistribution_comp_iff` — convergence in distribution is
  reflected along closed embeddings into normal spaces.
* `MeasureTheory.TendstoInDistribution.ae_mem_of_isClosed` — for convergence along a nontrivial
  filter, a closed set that eventually carries the laws almost surely also carries the limit law.
* `MeasureTheory.TendstoInDistribution.exists_measure_nnnorm_ge_le` — convergence in distribution
  implies boundedness in probability: for every `ε > 0` some radius `R` eventually has
  `μᵢ {‖Xᵢ‖ ≥ R} ≤ ε`.
-/

public section

open Filter BoundedContinuousFunction
open scoped ENNReal NNReal Topology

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

/-- Pushing the law of an almost everywhere measurable `V` forward along a continuous map `g`, as a
finite measure, gives the law of `g ∘ V`. -/
private lemma toFiniteMeasure_map_toProbabilityMeasure_map {Ω₀ F : Type*} {m₀ : MeasurableSpace Ω₀}
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {V : Ω₀ → E} {g : E → F} (hV : AEMeasurable V ν) (hg : Continuous g) :
    (ν.map V).toProbabilityMeasure.toFiniteMeasure.map g =
      (ν.map (g ∘ V)).toProbabilityMeasure.toFiniteMeasure := by
  ext s
  simp [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hV]

/-- Convergence in distribution is reflected along a closed embedding `g` into a normal space:
random variables converge in distribution exactly when their images under `g` do. Almost
everywhere measurability of the original variables follows from that of their images, since `g`
is a measurable embedding. -/
theorem _root_.Topology.IsClosedEmbedding.tendstoInDistribution_comp_iff [BorelSpace E]
    {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [NormalSpace F]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F}
    (hg : Topology.IsClosedEmbedding g) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' ↔ TendstoInDistribution X l Z μ μ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuous_comp hg.continuous⟩
  have hX (i : ι) : AEMeasurable (X i) (μ i) :=
    hg.measurableEmbedding.aemeasurable_comp_iff.1 (h.forall_aemeasurable i)
  have hZ : AEMeasurable Z μ' := hg.measurableEmbedding.aemeasurable_comp_iff.1 h.aemeasurable_limit
  refine ⟨hX, hZ, ?_⟩
  -- Pushing forward along `g` embeds the probability measures on `E` into finite measures on `F`.
  have hemb : Topology.IsEmbedding fun ν : ProbabilityMeasure E ↦ ν.toFiniteMeasure.map g :=
    (FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure g hg).comp
      (ProbabilityMeasure.toFiniteMeasure_isEmbedding E)
  rw [hemb.tendsto_nhds_iff]
  simpa only [Function.comp_def, toFiniteMeasure_map_toProbabilityMeasure_map (hX _) hg.continuous,
    toFiniteMeasure_map_toProbabilityMeasure_map hZ hg.continuous] using
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding F).continuous.tendsto _ |>.comp h.tendsto

/-- **Convergence in distribution from bounded Lipschitz test functions**, along any filter and on
varying spaces. If every `Y i` and `Z` are almost everywhere measurable and the integrals of every
bounded Lipschitz function along `Y i` converge to its integral along `Z`, then `Y i → Z` in
distribution. -/
theorem TendstoInDistribution.of_forall_lipschitzWith_integral_tendsto
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {Y : ∀ i, Ω i → E}
    {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hZ : AEMeasurable Z μ')
    (h : ∀ (g : E →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K g →
      Tendsto (fun i ↦ ∫ ω, g (Y i ω) ∂μ i) l (𝓝 (∫ ω, g (Z ω) ∂μ'))) :
    TendstoInDistribution Y l Z μ μ' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ]
  -- the lower bound, through Lipschitz approximations from below
  have key (f : E →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∫ ω, f (Z ω) ∂μ' - ε < ∫ ω, f (Y i ω) ∂μ i := by
    obtain ⟨g, hglip, hgf, hglow, hgt⟩ := f.exists_seq_lipschitzWith_le_tendsto
    have hconv : Tendsto (fun n ↦ ∫ ω, g n (Z ω) ∂μ') atTop (𝓝 (∫ ω, f (Z ω) ∂μ')) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ ((g n).continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨hglow n _, (hgf n _).trans (f.apply_le_norm _)⟩)
        (ae_of_all _ fun ω ↦ hgt (Z ω))
    obtain ⟨n, hn⟩ := (hconv.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
    filter_upwards [(h (g n) _ (hglip n)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with i hi
    have : ∫ ω, g n (Y i ω) ∂μ i ≤ ∫ ω, f (Y i ω) ∂μ i :=
      integral_mono ((g n).integrable _ |>.comp_aemeasurable (hY i))
        ((f.integrable _).comp_aemeasurable (hY i)) fun ω ↦ hgf n _
    linarith
  refine fun f ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [key f _ (sub_pos.2 ha)] with i hi
    linarith
  · filter_upwards [key (-f) _ (sub_pos.2 ha)] with i hi
    simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hi
    linarith

/-- **Transfer by asymptotically equal Lipschitz expectations.** Along a countably generated
filter, if `X i` converges in distribution to `Z` and, for every bounded Lipschitz test function
`f`, the expectations of `f` under the laws of `X i` and `Y i` become close, then `Y i` converges
in distribution to `Z`. The `Y i` may live on other probability spaces than the `X i`. -/
protected theorem TendstoInDistribution.congr_dist_integral {S : Type*} {mS : MeasurableSpace S}
    [PseudoEMetricSpace S] [OpensMeasurableSpace S] {l : Filter ι} [l.IsCountablyGenerated]
    {Ω₂ : ι → Type*} {m₂ : ∀ i, MeasurableSpace (Ω₂ i)}
    {μ₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (μ₂ i)]
    {X : (i : ι) → Ω i → S} {Y : (i : ι) → Ω₂ i → S} {Z : Ω' → S}
    (h : TendstoInDistribution X l Z μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ₂ i))
    (hXY : ∀ f : S → ℝ, (∃ C, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) →
      Tendsto (fun i ↦ dist (∫ x, f x ∂(μ i).map (X i)) (∫ x, f x ∂(μ₂ i).map (Y i))) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ₂ μ' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    have hX := h.tendsto
    rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hX ⊢
    intro f hfb hf
    simp only [Measure.coe_toProbabilityMeasure] at hX ⊢
    exact (hX f hfb hf).congr_dist (hXY f hfb hf)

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

/-- Probability measures `P i` converge weakly to `Q` if and only if the identity maps, as random
variables with laws `P i`, converge in distribution to the identity map with law `Q`. This applies
statements about random variables to laws. -/
theorem tendstoInDistribution_id_iff {l : Filter ι} {P : ι → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} :
    TendstoInDistribution (fun _ ↦ id) l id (fun i ↦ (P i : Measure E)) (Q : Measure E) ↔
      Tendsto P l (𝓝 Q) := by
  have hid (R : ProbabilityMeasure E) : ((R : Measure E).map id).toProbabilityMeasure = R :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_id]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, ?_⟩⟩
  · simpa only [hid] using h.tendsto
  · simpa only [hid] using h

/-- **The mapping theorem on a set carrying the laws.** Along a countably generated filter, let
`X i` converge in distribution to `Z`, with each `X i` eventually almost surely in a set `D`. If `g`
is almost surely continuous within `D` at `Z`, then `g ∘ X i` converges in distribution to `g ∘ Z`,
provided that these maps are almost everywhere measurable. For `D = univ` this is
`MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt`. For maps varying with the index see
`TauCeti.TendstoInOuterDistribution.comp_of_tendsto`, which is about sequences and assumes a
separable set carrying the limit. -/
theorem TendstoInDistribution.comp_of_ae_continuousWithinAt [HasOuterApproxClosed E] {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] {l : Filter ι}
    [l.IsCountablyGenerated] {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F} {D : Set E}
    (h : TendstoInDistribution X l Z μ μ') (hD : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ∈ D)
    (hmeas : ∀ i, AEMeasurable (g ∘ X i) (μ i)) (hmeasZ : AEMeasurable (g ∘ Z) μ')
    (hcont : ∀ᵐ ω ∂μ', ContinuousWithinAt g D (Z ω)) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' := by
  refine ⟨hmeas, hmeasZ, tendsto_of_forall_isClosed_limsup_le' fun C hC ↦ ?_⟩
  simp only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (hmeas _) hC.measurableSet,
    Measure.map_apply_of_aemeasurable hmeasZ hC.measurableSet]
  have hcl := h.tendsto.limsup_measure_le_measure_closure (g ⁻¹' C ∩ D)
  simp only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_closure.measurableSet] at hcl
  refine ((limsup_le_limsup (hD.mono fun i hi ↦ (measure_mono_ae ?_).trans
    (Measure.le_map_apply (h.forall_aemeasurable i) _))).trans hcl).trans (measure_mono_ae ?_)
  · exact hi.mono fun ω hωD hωC ↦ ⟨hωC, hωD⟩
  · exact hcont.mono fun ω hω hωC ↦ hC.closure_subset <|
      (hω.mono Set.inter_subset_right).mem_closure hωC fun _ hy ↦ hy.1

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
  exact h.comp_of_ae_continuousWithinAt (D := Set.univ) (by simp)
    (fun i ↦ (hmeas i).comp_aemeasurable (h.forall_aemeasurable i))
    (hmeasZ.comp_aemeasurable h.aemeasurable_limit)
    (by simpa only [continuousWithinAt_univ] using ae_of_ae_map h.aemeasurable_limit hcont)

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

/-- **Closed sets carrying the laws carry the limit law.** If, eventually along a nontrivial
filter, `X i` lies almost surely in a closed set `s`, then every limit in distribution lies almost
surely in `s`. -/
theorem TendstoInDistribution.ae_mem_of_isClosed [HasOuterApproxClosed E] {l : Filter ι}
    [l.NeBot] {X : (i : ι) → Ω i → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z μ μ')
    {s : Set E} (hs : IsClosed s) (hX : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ∈ s) :
    ∀ᵐ ω ∂μ', Z ω ∈ s := by
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs
  have hone : ∀ᶠ i in l, ((μ i).map (X i)).toProbabilityMeasure.toMeasure s = 1 := by
    filter_upwards [hX] with i hi
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hs.measurableSet,
      ← measure_univ (μ := μ i), ← ae_mem_iff_measure_eq
        ((h.forall_aemeasurable i).nullMeasurableSet_preimage hs.measurableSet)]
    exact hi
  rw [limsup_congr hone, limsup_const, Measure.coe_toProbabilityMeasure] at hle
  refine ae_of_ae_map h.aemeasurable_limit ((ae_mem_iff_measure_eq hs.nullMeasurableSet).2 ?_)
  rw [measure_univ]
  exact le_antisymm prob_le_one hle

/-- Along random variables `X i` converging in distribution to `Z`, an eventual uniform bound on
a moment of order `q > p` of `G ∘ X i`, for a continuous `G`, gives convergence of the `Lᵖ`
seminorms of `G ∘ X i` to that of `G ∘ Z`, for `0 < p`. -/
theorem TendstoInDistribution.tendsto_eLpNorm_comp_of_bound
    {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    {S : ι → Type*} {mS : ∀ i, MeasurableSpace (S i)} {P : ∀ i, Measure (S i)}
    [∀ i, IsProbabilityMeasure (P i)] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} {X : ∀ i, S i → Ω} {Z : Ω' → Ω}
    (h : TendstoInDistribution X l Z P P') [SeminormedAddCommGroup E]
    [SecondCountableTopologyEither Ω E] {G : Ω → E} (hG : Continuous G)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) {M : ℝ≥0}
    (hM : ∀ᶠ i in l, eLpNorm (G ∘ X i) (.ofReal q) (P i) ≤ M) :
    Tendsto (fun i ↦ eLpNorm (G ∘ X i) (.ofReal p) (P i)) l
      (𝓝 (eLpNorm (G ∘ Z) (.ofReal p) P')) := by
  have hlim := TauCeti.tendsto_eLpNorm_of_bound hG
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 h.tendsto)
    hp hpq (M := M)
    (hM.mono fun i hi ↦ by
      rwa [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Measure.coe_toProbabilityMeasure,
        eLpNorm_map_measure hG.aestronglyMeasurable (h.forall_aemeasurable i)])
  simpa only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_toProbabilityMeasure, eLpNorm_map_measure hG.aestronglyMeasurable
      (h.forall_aemeasurable _), eLpNorm_map_measure hG.aestronglyMeasurable h.aemeasurable_limit]
    using hlim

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

end MeasureTheory
