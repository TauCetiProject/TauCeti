/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Finite measures

When the underlying σ-algebra is countably generated, singletons are measurable in
`FiniteMeasure α` and in `ProbabilityMeasure α`.

On a finite measurable space, a probability measure is the sum of its singleton masses.

Narrow convergence of finite measures `μs i → μ` tests against a fixed bounded continuous function.
It also passes to integrands `fs i` converging uniformly to a bounded continuous `f`:
`∫ fs i dμs i → ∫ f dμ`. This is what makes `t ↦ ∫ u (t, x) dμₜ(x)` continuous along a narrowly
continuous curve of finite measures when `u` is bounded continuous and uniformly continuous in time.

## Main results

* `MeasureTheory.FiniteMeasure.instMeasurableSingletonClass`
* `MeasureTheory.ProbabilityMeasure.instMeasurableSingletonClass`
* `MeasureTheory.Measure.sum_singleton_eq_one`
* `MeasureTheory.Measure.measureReal_finset_eq_zero`
* `MeasureTheory.FiniteMeasure.tendsto_integral_of_tendstoUniformly`: narrow convergence against
  uniformly convergent `RCLike`-valued integrands.
* `MeasureTheory.Measure.tendsto_measure_of_isClopen_of_forall_integral_tendsto`: if the integrals
  of all bounded continuous real functions converge, so does the mass of every clopen set.
* `MeasureTheory.FiniteMeasure.measure_compl_eq_zero_of_tendsto`: if a weakly convergent family
  of finite measures is eventually carried by a closed set, so is its limit.
* `MeasureTheory.FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall`: narrow
  convergence against `RCLike`-valued integrands for measures eventually carried by a closed ball of
  a proper real seminormed space, when the integrands are only continuous, and converge uniformly,
  on that ball.

## Implementation

The statement is really about *finite* measures; the probability-measure form is the subtype
corollary. Countable generation is exactly what the proof consumes — `StandardBorelSpace α` implies
it, but is stronger than needed.

A countable generating family need not be closed under intersection, so it is replaced by the set
algebra it generates (`MeasureTheory.generateSetAlgebra`), which is still countable, is a π-system,
and generates the same σ-algebra. A finite measure is then pinned down by its values there
(`ext_of_generate_finite`, with `Set.univ` supplied by the algebra), so `{μ}` is the countable
intersection of the equalizers `{ν | ν s = μ s}`. Each equalizer is measurable because evaluation at
a fixed measurable set is.
-/

public section

noncomputable section

open MeasureTheory MeasurableSpace Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Evaluation at a fixed measurable set is measurable on `FiniteMeasure α`. Private: it exists
only to prove the instance below. -/
private theorem FiniteMeasure.measurable_coe_toMeasure {s : Set α} (hs : MeasurableSet s) :
    Measurable fun ν : FiniteMeasure α => (ν : Measure α) s :=
  (Measure.measurable_coe hs).comp measurable_subtypeVal

/-- **Singletons are measurable in the space of finite measures**, when the σ-algebra on `α` is
countably generated. -/
instance FiniteMeasure.instMeasurableSingletonClass [CountablyGenerated α] :
    MeasurableSingletonClass (FiniteMeasure α) where
  measurableSet_singleton μ := by
    classical
    set 𝒜 := generateSetAlgebra (countableGeneratingSet α) with h𝒜
    have hcount : 𝒜.Countable :=
      countable_generateSetAlgebra countable_countableGeneratingSet
    have halg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
    have hgen : ‹MeasurableSpace α› = generateFrom 𝒜 := by
      rw [h𝒜, generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
    have hmeas : ∀ s ∈ 𝒜, MeasurableSet s := fun s hs => hgen ▸ measurableSet_generateFrom hs
    have hset : ({μ} : Set (FiniteMeasure α))
        = ⋂ s ∈ 𝒜, {ν : FiniteMeasure α | (ν : Measure α) s = (μ : Measure α) s} := by
      ext ν
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h s _ => by rw [h], fun h => ?_⟩
      have := ν.property
      refine Subtype.ext ?_
      exact ext_of_generate_finite 𝒜 hgen
        (fun s hs t ht _ => halg.inter_mem hs ht) (fun s hs => h s hs) (h _ halg.univ_mem)
    rw [hset]
    exact MeasurableSet.biInter hcount fun s hs =>
      (FiniteMeasure.measurable_coe_toMeasure (hmeas s hs)) (measurableSet_singleton _)

/-- **Singletons are measurable in the space of probability measures** whenever they are measurable
in the space of finite measures, as they are when the σ-algebra on `α` is countably generated
(`FiniteMeasure.instMeasurableSingletonClass`). -/
instance ProbabilityMeasure.instMeasurableSingletonClass
    [MeasurableSingletonClass (FiniteMeasure α)] :
    MeasurableSingletonClass (ProbabilityMeasure α) where
  measurableSet_singleton μ := by
    have hmap : Measurable (ProbabilityMeasure.toFiniteMeasure (Ω := α)) :=
      measurable_subtypeVal.subtype_mk
    have hpre : ({μ} : Set (ProbabilityMeasure α))
        = ProbabilityMeasure.toFiniteMeasure ⁻¹' {μ.toFiniteMeasure} := by
      ext ν
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => by rw [h], fun h =>
        Subtype.ext (congrArg (fun x : FiniteMeasure α => (x : Measure α)) h)⟩
    rw [hpre]
    exact hmap (measurableSet_singleton _)

/-- The singleton masses of a probability measure on a finite measurable space sum to one. -/
theorem Measure.sum_singleton_eq_one {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν] :
    ∑ k, ν {k} = 1 := by
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- A finite measure vanishes on a finite set if it vanishes on every point of that set. -/
theorem Measure.measureReal_finset_eq_zero (μ : Measure α) [IsFiniteMeasure μ]
    [MeasurableSingletonClass α] (s : Finset α) (hzero : ∀ i ∈ s, μ.real {i} = 0) :
    μ.real s = 0 := by
  rw [← sum_measureReal_singleton]
  exact Finset.sum_eq_zero hzero

section NarrowConvergence

open Filter Topology
open scoped BoundedContinuousFunction

/-- **Narrow convergence against uniformly convergent integrands.** If the finite measures `μs i`
converge narrowly to `μ` and the `RCLike`-valued functions `fs i`, eventually almost everywhere
strongly measurable, converge uniformly to a bounded continuous function `f`, then
`∫ fs i dμs i` converges to `∫ f dμ`. -/
theorem FiniteMeasure.tendsto_integral_of_tendstoUniformly [TopologicalSpace α]
    [OpensMeasurableSpace α] {ι 𝕜 : Type*} [RCLike 𝕜] {l : Filter ι} {μs : ι → FiniteMeasure α}
    {μ : FiniteMeasure α} (hμ : Tendsto μs l (𝓝 μ)) {fs : ι → α → 𝕜} {f : α →ᵇ 𝕜}
    (hf : TendstoUniformly fs f l) (hfs : ∀ᶠ i in l, AEStronglyMeasurable (fs i) (μs i)) :
    Tendsto (fun i ↦ ∫ x, fs i x ∂(μs i : Measure α)) l (𝓝 (∫ x, f x ∂(μ : Measure α))) := by
  -- It suffices that `∫ (fs i - f) dμs i → 0`, which is bounded by `sup ‖fs i - f‖ * mass`.
  suffices h : Tendsto (fun i ↦ ∫ x, fs i x ∂(μs i : Measure α) - ∫ x, f x ∂(μs i : Measure α))
      l (𝓝 0) by
    simpa using h.add ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 hμ f)
  have hmass : Tendsto (fun i ↦ ((μs i).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto μ).comp hμ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < (μ.mass : ℝ) + 1 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hf (ε / ((μ.mass : ℝ) + 1)) (by positivity),
    hmass.eventually (eventually_lt_nhds (lt_add_one (μ.mass : ℝ))), hfs] with i hi hmi hfi
  have hbound : ∀ x, ‖fs i x - f x‖ ≤ ε / ((μ.mass : ℝ) + 1) := fun x ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (hi x).le
  have hint : Integrable (fs i) (μs i : Measure α) :=
    ((integrable_const (‖f‖ + ε / ((μ.mass : ℝ) + 1))).mono' hfi (ae_of_all _ fun x ↦
      (norm_le_norm_add_norm_sub' (fs i x) (f x)).trans
        (add_le_add (f.norm_coe_le_norm x) (hbound x))))
  rw [dist_zero_right, ← integral_sub hint (f.integrable _)]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)).trans_lt ?_
  rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, div_mul_eq_mul_div,
    div_lt_iff₀ hK]
  exact mul_lt_mul_of_pos_left hmi hε

/-- If the integrals of every bounded continuous real function against finite measures `μ i`
converge to its integral against the finite measure `ν`, then the masses `μ i E` converge to `ν E`
for every clopen set `E`. The total masses are not assumed to be `1`, or to be equal. -/
theorem Measure.tendsto_measure_of_isClopen_of_forall_integral_tendsto {Ω ι : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι}
    {μ : ι → Measure Ω} {ν : Measure Ω} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ g : Ω →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν)))
    {E : Set Ω} (hE : IsClopen E) : Tendsto (fun i ↦ μ i E) l (𝓝 (ν E)) := by
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  simpa only [BoundedContinuousFunction.indicator_apply,
    integral_indicator_one hE.1.measurableSet, measureReal_def] using h (.indicator E hE)

/-- If a weakly convergent filter of finite measures is eventually carried by a closed set `K`,
then the limit measure is also carried by `K`. -/
theorem FiniteMeasure.measure_compl_eq_zero_of_tendsto {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι}
    [l.NeBot] {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X} {K : Set X} (hK : IsClosed K)
    (hμs : ∀ᶠ i in l, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs l (𝓝 μ)) :
    (μ : Measure X) Kᶜ = 0 := by
  have hmass : Tendsto (fun i ↦ (μs i : Measure X) K) l (𝓝 ((μ : Measure X) univ)) := by
    have h : Tendsto (fun i ↦ (μs i : Measure X) univ) l (𝓝 ((μ : Measure X) univ)) := by
      simpa only [Function.comp_def, ennreal_mass] using
        (ENNReal.continuous_coe.tendsto _).comp hlim.mass
    exact h.congr' (hμs.mono fun _ hi ↦ (measure_of_measure_compl_eq_zero hi).symm)
  rw [measure_compl hK.measurableSet (measure_ne_top _ _), tsub_eq_zero_iff_le,
    ← hmass.limsup_eq]
  exact limsup_measure_closed_le_of_tendsto hlim hK

/-- **Narrow convergence of measures carried by a closed ball.** Let finite measures `μs i` on a
proper real seminormed space converge narrowly to `μ` and eventually be carried by the closed ball
`closedBall x₀ r`. If functions `fs i`, eventually continuous on that ball, converge uniformly on it
to a function `f`, then `∫ fs i dμs i` converges to `∫ f dμ`. Nothing is assumed off the ball: there
`fs i` and `f` may be unbounded or discontinuous. -/
theorem FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall {E 𝕜 ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [RCLike 𝕜] {l : Filter ι} {μs : ι → FiniteMeasure E}
    {μ : FiniteMeasure E} (hμ : Tendsto μs l (𝓝 μ)) {x₀ : E} {r : ℝ}
    (hμsr : ∀ᶠ i in l, (μs i : Measure E) (Metric.closedBall x₀ r)ᶜ = 0)
    {fs : ι → E → 𝕜} {f : E → 𝕜}
    (hfs : ∀ᶠ i in l, ContinuousOn (fs i) (Metric.closedBall x₀ r))
    (hfsf : TendstoUniformlyOn fs f l (Metric.closedBall x₀ r)) :
    Tendsto (fun i ↦ ∫ x, fs i x ∂(μs i : Measure E)) l (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf : ContinuousOn f (Metric.closedBall x₀ r) := hfsf.continuousOn hfs.frequently
  have hμr := FiniteMeasure.measure_compl_eq_zero_of_tendsto Metric.isClosed_closedBall hμsr hμ
  have hae {ν : Measure E} (hν : ν (Metric.closedBall x₀ r)ᶜ = 0) :
      ∀ᵐ x ∂ν, x ∈ Metric.closedBall x₀ r :=
    mem_ae_iff.2 hν
  rcases lt_or_ge r 0 with hr | hr
  · have h0 {ν : Measure E} (hν : ν (Metric.closedBall x₀ r)ᶜ = 0) : ν = 0 := by
      rwa [Metric.closedBall_eq_empty.2 hr, compl_empty, Measure.measure_univ_eq_zero] at hν
    rw [h0 hμr, integral_zero_measure]
    exact tendsto_const_nhds.congr' (hμsr.mono fun i hi ↦ by simp [h0 hi])
  -- On measures carried by the ball, `fs i` and `f` may be replaced by their compositions with the
  -- radial retraction `ρ` onto the ball. These converge uniformly on all of `E`, to the bounded
  -- continuous function `f ∘ ρ`, so `FiniteMeasure.tendsto_integral_of_tendstoUniformly` applies.
  have hmem := TauCeti.centeredRadialRetraction_mem_closedBall (x₀ := x₀) hr
  have hρ : Continuous (TauCeti.centeredRadialRetraction x₀ r) :=
    (TauCeti.lipschitzWith_centeredRadialRetraction hr).continuous
  have hρeq {ν : Measure E} (hν : ν (Metric.closedBall x₀ r)ᶜ = 0) {g : E → 𝕜}
      (hg : ContinuousOn g (Metric.closedBall x₀ r)) :
      ∫ x, g (TauCeti.centeredRadialRetraction x₀ r x) ∂ν = ∫ x, g x ∂ν :=
    integral_congr_ae ((hae hν).mono fun x hx ↦ hg.eqOn_comp_centeredRadialRetraction hx)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hf
  let G : E →ᵇ 𝕜 := BoundedContinuousFunction.mkOfBound
    ⟨f ∘ TauCeti.centeredRadialRetraction x₀ r, hf.comp_continuous hρ hmem⟩ (2 * C) fun x y ↦ by
      have hx := hC _ (hmem x)
      have hy := hC _ (hmem y)
      exact (dist_le_norm_add_norm _ _).trans ((add_le_add hx hy).trans_eq (two_mul C).symm)
  have hlim := FiniteMeasure.tendsto_integral_of_tendstoUniformly hμ (f := G)
    (fs := fun i ↦ fs i ∘ TauCeti.centeredRadialRetraction x₀ r)
    (fun u hu ↦ (hfsf u hu).mono fun i hi x ↦ hi _ (hmem x))
    (hfs.mono fun i hi ↦ (hi.comp_continuous hρ hmem).aestronglyMeasurable)
  rw [← hρeq hμr hf]
  exact (tendsto_congr' (hμsr.mp (hfs.mono fun i hi h ↦ hρeq h hi))).1 hlim

end NarrowConvergence

end MeasureTheory
