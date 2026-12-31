/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Separation.GDelta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.BoundedContinuousFunction
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Topology.ContinuousMap.Bounded.Lipschitz.Approx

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
embeddings and by inducing maps. Convergence in distribution of two families that are independent at
each index, to independent limits, gives convergence of the pairs. A uniform bound on a higher
moment also gives convergence of the moments of a continuous function of the random variables, and
along a nontrivial filter a uniform bound on a moment makes the same moment of the limit finite.

## Main statements

* `MeasureTheory.TendstoInDistribution.tendsto_eLpNorm_comp_of_bound` — an eventual uniform
  bound on a moment of order `q > p > 0` of a continuous function gives convergence of its
  `Lᵖ` seminorms.
* `MeasureTheory.TendstoInDistribution.tendsto_integral_comp_of_bound` — an eventual uniform
  bound on a moment of order `p > 1` of a continuous real function gives convergence of its
  expectations.
* `MeasureTheory.TendstoInDistribution.memLp_comp_of_bound` — an eventual uniform bound on the
  `Lᵖ` seminorms of a continuous function puts this function of the limit in `Lᵖ`.
* `MeasureTheory.TendstoInDistribution.comp_tendsto` — precompose the index along a filter limit.
* `MeasureTheory.tendstoInDistribution_const_iff` — constant random variables converge in
  distribution exactly when the constants converge.
* `MeasureTheory.TendstoInDistribution.mono_left` — weaken the index filter.
* `MeasureTheory.TendstoInDistribution.if'` — a family that is, at each index, a member of one of
  two families with the same limit in distribution has this limit.
* `MeasureTheory.TendstoInDistribution.congr_map` — transfer convergence in distribution between
  random variables with eventually equal pushforward laws (possibly on different probability
  spaces).
* `MeasureTheory.TendstoInDistribution.comp_hasLaw` — replace the points of the probability spaces
  by random variables with the laws of these spaces.
* `MeasureTheory.TendstoInDistribution.congr'` — replace random variables eventually almost
  everywhere along the index filter.
* `MeasureTheory.tendstoInDistribution_of_forall_integral_tendsto` — convergence in distribution on
  varying spaces, along a nontrivial filter, from bounded continuous test functions, without
  assuming that the limit is measurable.
* `MeasureTheory.TendstoInDistribution.of_forall_lipschitzWith_integral_tendsto` — convergence in
  distribution on varying spaces, along any filter, from bounded Lipschitz test functions.
* `MeasureTheory.TendstoInDistribution.congr_dist_integral` — transfer convergence in distribution
  to random variables, possibly on other probability spaces, whose expectations of bounded
  Lipschitz test functions are asymptotically those of the original ones.
* `MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto` — along a countably generated filter,
  convergence in distribution is equivalent to convergence in distribution along every sequence
  tending to the filter.
* `MeasureTheory.tendstoInDistribution_comp_iff_tendsto_map` — `g ∘ Xᵢ → g ∘ Z` in distribution
  exactly when the images under `g` of the laws of the `Xᵢ` converge weakly.
* `MeasureTheory.TendstoInDistribution.continuous_comp_of_measurable` — the continuous mapping
  theorem for a measurable continuous map into a space whose open sets are measurable.
* `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt` — the mapping theorem:
  `g ∘ Xᵢ → g ∘ Z` in distribution when `g` is almost everywhere measurable for the laws of the
  `Xᵢ` and continuous at almost every point for the law of `Z`.
* `MeasureTheory.TendstoInDistribution.tendsto_measure_preimage_of_null_frontier` — the
  portmanteau theorem: `μᵢ {Xᵢ ∈ s} → μ' {Z ∈ s}` when `Z` almost surely avoids the frontier of
  `s`.
* `MeasureTheory.TendstoInDistribution.prodMk_of_indepFun` — `(Xᵢ, Yᵢ) → (Z, W)` in distribution
  when `Xᵢ → Z`, `Yᵢ → W`, and `Xᵢ` is independent of `Yᵢ` for every `i`, and `Z` of `W`.
* `Topology.IsClosedEmbedding.tendstoInDistribution_comp_iff` — convergence in distribution is
  reflected along closed embeddings into normal spaces.
* `Topology.IsInducing.tendstoInDistribution_comp_iff` — convergence in distribution is reflected
  by maps inducing the topology of their domain, with values in a space with
  `HasOuterApproxClosed`, for instance a pseudometrizable space.
* `MeasureTheory.TendstoInDistribution.ae_mem_of_isClosed` — for convergence along a nontrivial
  filter, a closed set that eventually carries the laws almost surely also carries the limit law.
* `MeasureTheory.TendstoInDistribution.exists_measure_nnnorm_ge_le` — convergence in distribution
  implies boundedness in probability: for every `ε > 0` some radius `R` eventually has
  `μᵢ {‖Xᵢ‖ ≥ R} ≤ ε`.
* `MeasureTheory.TendstoInDistribution.isTightMeasureSet_range_map` — the laws of a sequence of
  random variables that converges in distribution are tight, in a second countable, completely
  pseudometrizable space, for instance a Polish space.
-/

public section

open Filter BoundedContinuousFunction ProbabilityTheory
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

/-- Constant random variables converge in distribution exactly when the constants converge. -/
@[simp]
theorem tendstoInDistribution_const_iff [CompletelyRegularSpace E] {l : Filter ι} {c : ι → E}
    {a : E} : TendstoInDistribution (fun i _ ↦ c i) l (fun _ ↦ a) μ μ' ↔ Tendsto c l (𝓝 a) := by
  have hX : (fun i ↦ ((μ i).map fun _ ↦ c i).toProbabilityMeasure) = diracProba ∘ c :=
    funext fun i ↦ Subtype.ext (by simp [diracProba])
  have hZ : (μ'.map fun _ ↦ a).toProbabilityMeasure = diracProba a :=
    Subtype.ext (by simp [diracProba])
  have hd : Tendsto (diracProba ∘ c) l (𝓝 (diracProba a)) ↔ Tendsto c l (𝓝 a) := by
    rw [← tendsto_map'_iff, tendsto_diracProba_iff_tendsto, tendsto_map'_iff, Function.id_comp]
  rw [← hd, ← hX, ← hZ]
  exact ⟨fun h ↦ h.tendsto, fun h ↦ ⟨by fun_prop, by fun_prop, h⟩⟩

/-- Convergence in distribution is monotone in the index filter. -/
protected theorem TendstoInDistribution.mono_left {l₁ l₂ : Filter ι}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l₂ Z μ μ') (hl : l₁ ≤ l₂) :
    TendstoInDistribution X l₁ Z μ μ' :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- If `X i` and `Y i` both converge in distribution to `Z`, then so does the family that is `X i`
for the indices `i` satisfying `p` and `Y i` for the others. -/
protected theorem TendstoInDistribution.if' {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    {p : ι → Prop} [DecidablePred p] (hX : TendstoInDistribution X l Z μ μ')
    (hY : TendstoInDistribution Y l Z μ μ') :
    TendstoInDistribution (fun i ω ↦ if p i then X i ω else Y i ω) l Z μ μ' where
  forall_aemeasurable i := by
    split_ifs
    exacts [hX.forall_aemeasurable i, hY.forall_aemeasurable i]
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := (hX.tendsto.if' (p := p) hY.tendsto).congr fun i ↦ by split_ifs <;> rfl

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

/-- If `X i` converges in distribution to `Z` on the probability spaces `(S i, ν i)`, and the random
variables `T i` have the laws `ν i`, then `X i ∘ T i` converges in distribution to `Z`. -/
theorem TendstoInDistribution.comp_hasLaw {l : Filter ι} {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] {ν : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (ν i)]
    {X : ∀ i, S i → E} {Z : Ω' → E} {T : ∀ i, Ω i → S i} (h : TendstoInDistribution X l Z ν μ')
    (hT : ∀ i, HasLaw (T i) (ν i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ X i (T i ω)) l Z μ μ' :=
  have hX (i : ι) := (hasLaw_map (h.forall_aemeasurable i)).fun_comp (hT i)
  h.congr_map (fun i ↦ (hX i).aemeasurable) h.aemeasurable_limit
    (.of_forall fun i ↦ (hX i).map_eq.symm) rfl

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

/-- Rescaling the norming constants by `c` rescales the limit random variable by `c⁻¹`. -/
theorem TendstoInDistribution.div_const_mul {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y : (i : ι) → Ω i → ℝ} {a : ι → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hconv : TendstoInDistribution (fun i ω => Y i ω / a i) l Z μ μ') :
    TendstoInDistribution (fun i ω => Y i ω / (c * a i)) l (fun ω => c⁻¹ * Z ω) μ μ' := by
  let g : ℝ → ℝ := fun x => c⁻¹ * x
  have hcomp := hconv.continuous_comp (g := g) (by fun_prop)
  have hkey (i : ι) (ω : Ω i) : g (Y i ω / a i) = Y i ω / (c * a i) := by
    simp only [g]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hY : ∀ i, AEMeasurable (fun ω : Ω i => Y i ω / (c * a i)) (μ i) := fun i =>
    (hcomp.forall_aemeasurable i).congr (Eventually.of_forall fun ω => hkey i ω)
  exact hcomp.congr' hY (Eventually.of_forall fun i => Eventually.of_forall fun ω => hkey i ω)
    (Eventually.of_forall fun _ => rfl)
/-- Convergence in distribution is unchanged by inserting a zero centering. -/
theorem TendstoInDistribution.sub_zero_const {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Y : (i : ι) → Ω i → ℝ} {a : ι → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun i ω => Y i ω / a i) l Z μ μ') :
    TendstoInDistribution (fun i ω => (Y i ω - (0 : ℝ)) / a i) l Z μ μ' := by
  simpa only [sub_zero] using h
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

/-- Convergence in distribution is reflected by a map `g` that induces the topology of its domain:
random variables converge in distribution exactly when their images under `g` do. The range of `g`
need not be closed, unlike in `Topology.IsClosedEmbedding.tendstoInDistribution_comp_iff`, nor
measurable. -/
theorem _root_.Topology.IsInducing.tendstoInDistribution_comp_iff [BorelSpace E]
    {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [HasOuterApproxClosed F]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F}
    (hg : Topology.IsInducing g) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' ↔ TendstoInDistribution X l Z μ μ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuous_comp hg.continuous⟩
  have hX (i : ι) : AEMeasurable (X i) (μ i) := hg.aemeasurable_comp_iff.1 (h.forall_aemeasurable i)
  have hZ : AEMeasurable Z μ' := hg.aemeasurable_comp_iff.1 h.aemeasurable_limit
  refine ⟨hX, hZ, hg.tendsto_probabilityMeasure_map_iff.1 ?_⟩
  have hgm (ν : Measure E) : AEMeasurable g ν := hg.continuous.aemeasurable
  simpa only [Measure.toProbabilityMeasure_map_map (hgm _) (hX _),
    Measure.toProbabilityMeasure_map_map (hgm _) hZ] using h.tendsto

/-- **Convergence in distribution from bounded continuous test functions**, along a nontrivial
filter and on varying spaces, for random variables in a perfectly normal space, for instance a
pseudometrizable space, with a countably generated Borel σ-algebra. The limit `Z` need not be
assumed almost everywhere measurable: if it were not, some `f ∘ Z` and `f ∘ Z + 1` would both have
the integral `0` by convention. -/
theorem tendstoInDistribution_of_forall_integral_tendsto [PerfectlyNormalSpace E] [BorelSpace E]
    [MeasurableSpace.CountablyGenerated E] {l : Filter ι} [l.NeBot]
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (h : ∀ f : E →ᵇ ℝ, Tendsto (fun i ↦ ∫ ω, f (X i ω) ∂μ i) l (𝓝 (∫ ω, f (Z ω) ∂μ'))) :
    TendstoInDistribution X l Z μ μ' := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX
    (TauCeti.aemeasurable_iff_forall_boundedContinuousFunction.2 fun f ↦ ?_)).2 h
  suffices hint : Integrable (fun ω ↦ f (Z ω)) μ' from hint.aemeasurable
  by_contra hf
  have hf1 : ¬ Integrable (fun ω ↦ (f + 1) (Z ω)) μ' := by
    simpa [integrable_add_const_iff] using hf
  have hlim : Tendsto (fun i ↦ ∫ ω, (f + 1) (X i ω) ∂μ i) l (𝓝 (0 + 1)) := by
    refine ((integral_undef hf ▸ h f).add_const 1).congr fun i ↦ ?_
    have hfX : Integrable (fun ω ↦ f (X i ω)) (μ i) := (f.integrable _).comp_aemeasurable (hX i)
    simp [integral_add hfX (integrable_const 1)]
  exact one_ne_zero ((zero_add 1).symm.trans
    (tendsto_nhds_unique hlim (integral_undef hf1 ▸ h (f + 1))))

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

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
/-- The images of random variables under an almost everywhere measurable map `g` converge in
distribution exactly when the images under `g` of their laws converge weakly. No topology on the
domain of `g` is involved. -/
theorem tendstoInDistribution_comp_iff_tendsto_map {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {l : Filter ι} {X : (i : ι) → Ω i → E}
    {Z : Ω' → E} {g : E → F} (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    (hg : ∀ i, AEMeasurable g ((μ i).map (X i))) (hgZ : AEMeasurable g (μ'.map Z)) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' ↔
      Tendsto (fun i ↦ ((μ i).map (X i)).toProbabilityMeasure.map g) l
        (𝓝 ((μ'.map Z).toProbabilityMeasure.map g)) := by
  simp only [Measure.toProbabilityMeasure_map_map (hg _) (hX _),
    Measure.toProbabilityMeasure_map_map hgZ hZ]
  exact ⟨fun h ↦ h.tendsto, fun h ↦
    ⟨fun i ↦ (hg i).comp_aemeasurable (hX i), hgZ.comp_aemeasurable hZ, h⟩⟩

/-- **Continuous mapping theorem** for a space `F` whose open sets are measurable, such as a product
with its product `σ`-algebra: if `X i → Z` in distribution and `g : E → F` is continuous and
measurable, then `g ∘ X i → g ∘ Z` in distribution. When `F` has its Borel `σ`-algebra, `g` is
automatically measurable and this is Mathlib's `TendstoInDistribution.continuous_comp`. -/
theorem TendstoInDistribution.continuous_comp_of_measurable {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {l : Filter ι} {X : ∀ i, Ω i → E} {Z : Ω' → E}
    {g : E → F} (hg : Continuous g) (hgm : Measurable g) (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) μ μ' :=
  (tendstoInDistribution_comp_iff_tendsto_map h.forall_aemeasurable h.aemeasurable_limit
    (fun _ ↦ hgm.aemeasurable) hgm.aemeasurable).2 <|
      ((ProbabilityMeasure.continuous_map_of_measurable hg hgm).tendsto _).comp h.tendsto

/-- **The mapping theorem for convergence in distribution.** If `X i` converges in distribution to
`Z` and `g` is almost everywhere measurable for the law of every `X i` and continuous at almost
every point for the law of `Z`, then `g ∘ X i` converges in distribution to `g ∘ Z`. This is an
almost-everywhere-continuous analogue of Mathlib's
`MeasureTheory.TendstoInDistribution.continuous_comp`, for maps with discontinuities that the limit
law does not charge, under the additional assumption that `E` has `HasOuterApproxClosed`. -/
theorem TendstoInDistribution.comp_of_ae_continuousAt [HasOuterApproxClosed E] {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {l : Filter ι}
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F} (h : TendstoInDistribution X l Z μ μ')
    (hmeas : ∀ i, AEMeasurable g ((μ i).map (X i)))
    (hcont : ∀ᵐ x ∂μ'.map Z, ContinuousAt g x) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) μ μ' := by
  have hmeasZ : AEMeasurable g (μ'.map Z) := TauCeti.aemeasurable_of_ae_continuousAt hcont
  exact (tendstoInDistribution_comp_iff_tendsto_map h.forall_aemeasurable h.aemeasurable_limit
    hmeas hmeasZ).2 <| ProbabilityMeasure.tendsto_map_of_ae_continuousAt h.tendsto
      (fun i ↦ by simpa using hmeas i) (by simpa using hcont)

/-- **Joint convergence of independent pairs.** Let `X i` and `Y i` be independent for every `i`,
and let `Z` and `W` be independent. If `X i` converges in distribution to `Z` and `Y i` to `W`,
then `(X i, Y i)` converges in distribution to `(Z, W)`. -/
theorem TendstoInDistribution.prodMk_of_indepFun [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] {F : Type*} [TopologicalSpace F]
    [SecondCountableTopology F] [TopologicalSpace.PseudoMetrizableSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {l : Filter ι} {X : (i : ι) → Ω i → E} {Y : (i : ι) → Ω i → F}
    {Z : Ω' → E} {W : Ω' → F} (hX : TendstoInDistribution X l Z μ μ')
    (hY : TendstoInDistribution Y l W μ μ') (hXY : ∀ i, X i ⟂ᵢ[μ i] Y i) (hZW : Z ⟂ᵢ[μ'] W) :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (Z ω, W ω)) μ μ' where
  forall_aemeasurable i := (hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i)
  aemeasurable_limit := hX.aemeasurable_limit.prodMk hY.aemeasurable_limit
  tendsto := by
    have h := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hX.tendsto.prodMk_nhds hY.tendsto)
    -- by independence, the laws of the pairs are the products of the laws
    convert h using 2 with i
    · refine ProbabilityMeasure.toMeasure_injective ?_
      simpa only [Function.comp_apply, Measure.coe_toProbabilityMeasure,
        ProbabilityMeasure.toMeasure_prod] using (indepFun_iff_map_prod_eq_prod_map_map
          (hX.forall_aemeasurable i) (hY.forall_aemeasurable i)).1 (hXY i)
    · refine ProbabilityMeasure.toMeasure_injective ?_
      simpa only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_prod] using
        (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable_limit hY.aemeasurable_limit).1 hZW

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

/-- **Convergence of expectations.** Along random variables `X i` converging in distribution to
`Z`, an eventual uniform bound on a moment of order `p > 1` of `G ∘ X i`, for a continuous real
function `G`, gives convergence of the expectations of `G ∘ X i` to that of `G ∘ Z`. -/
theorem TendstoInDistribution.tendsto_integral_comp_of_bound {l : Filter ι} {X : ∀ i, Ω i → E}
    {Z : Ω' → E} (h : TendstoInDistribution X l Z μ μ') {G : E → ℝ} (hG : Continuous G)
    {p : ℝ} (hp : 1 < p) {M : ℝ≥0} (hM : ∀ᶠ i in l, eLpNorm (G ∘ X i) (.ofReal p) (μ i) ≤ M) :
    Tendsto (fun i ↦ ∫ ω, G (X i ω) ∂μ i) l (𝓝 (∫ ω, G (Z ω) ∂μ')) := by
  have hlim := TauCeti.tendsto_integral_of_rpow_bound hG
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 h.tendsto) hp
    (C := M ^ p) (hM.mono fun i hi ↦ by
      rw [ENNReal.coe_rpow_of_nonneg _ (one_pos.trans hp).le]
      exact TauCeti.lintegral_rpow_enorm_map_le_of_eLpNorm_comp_le (one_pos.trans hp)
        (h.forall_aemeasurable i) hi)
  simpa only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_toProbabilityMeasure, integral_map (h.forall_aemeasurable _)
      hG.aestronglyMeasurable, integral_map h.aemeasurable_limit hG.aestronglyMeasurable]
    using hlim

/-- **Limits in distribution inherit bounded moments.** Along random variables `X i` converging in
distribution to `Z` along a nontrivial filter, an eventual uniform bound on the `Lᵖ` seminorms of
`G ∘ X i`, for a continuous function `G`, puts `G ∘ Z` in `Lᵖ`. -/
theorem TendstoInDistribution.memLp_comp_of_bound
    {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    {S : ι → Type*} {mS : ∀ i, MeasurableSpace (S i)} {P : ∀ i, Measure (S i)}
    [∀ i, IsProbabilityMeasure (P i)] {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.NeBot] {X : ∀ i, S i → Ω} {Z : Ω' → Ω}
    (h : TendstoInDistribution X l Z P P') [SeminormedAddCommGroup E]
    [SecondCountableTopologyEither Ω E] {G : Ω → E} (hG : Continuous G) {p : ℝ} {M : ℝ≥0}
    (hM : ∀ᶠ i in l, eLpNorm (G ∘ X i) (.ofReal p) (P i) ≤ M) :
    MemLp (G ∘ Z) (.ofReal p) P' := by
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, memLp_zero_iff]
    exact ⟨hG.aestronglyMeasurable.comp_aemeasurable h.aemeasurable_limit, measure_lt_top _ _⟩
  refine (memLp_map_measure_iff hG.aestronglyMeasurable h.aemeasurable_limit).1 ?_
  exact hG.memLp_of_tendsto_of_rpow_bound
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 h.tendsto)
    (C := M ^ p) (hM.mono fun i hi ↦ by
      rw [ENNReal.coe_rpow_of_nonneg _ hp.le]
      exact TauCeti.lintegral_rpow_enorm_map_le_of_eLpNorm_comp_le hp (h.forall_aemeasurable i) hi)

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

/-- The laws of a sequence of random variables that converges in distribution in a second countable,
completely pseudometrizable space, for instance a Polish space, form a tight set. -/
theorem TendstoInDistribution.isTightMeasureSet_range_map {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E] {Ω : ℕ → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z μ μ') :
    IsTightMeasureSet (Set.range fun i ↦ (μ i).map (X i)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    TauCeti.isTightMeasureSet_range_of_tendsto h.tendsto

end BoundedInProbability

end MeasureTheory
