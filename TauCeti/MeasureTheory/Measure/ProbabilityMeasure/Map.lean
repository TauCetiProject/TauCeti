/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.Topology.Order.OrderClosed

/-!
# Continuous pushforwards of probability measures

A continuous measurable map induces a continuous pushforward for the weak topologies on
probability measures. Both spaces need measurable opens, but their sigma algebras may be finer
than the Borel sigma algebras. This applies in particular to measurable coordinate projections
when the product topology has measurable opens.

`MeasureTheory.ProbabilityMeasure.continuous_map_of_measurable` extends Mathlib's
`MeasureTheory.ProbabilityMeasure.continuous_map` by making the map's measurability explicit
instead of requiring the target's measurable space to be Borel. Its proof uses the same
bounded-continuous-test-function characterization of weak convergence.

`MeasureTheory.ProbabilityMeasure.tendsto_map_of_ae_tendsto`: if random variables converge almost
surely, then their laws converge weakly. So a law on a space `E` is the weak limit of its images
under maps of `E` tending pointwise to the identity
(`MeasureTheory.ProbabilityMeasure.tendsto_map_of_ae_tendsto_id`), for instance of the truncations
of a real law at levels tending to infinity (`MeasureTheory.ProbabilityMeasure.tendsto_map_min`).

`MeasureTheory.ProbabilityMeasure.continuous_map_of_ae_continuous`: the laws of a family of random
variables that depends continuously on a parameter, for almost every outcome, depend continuously
on that parameter. For example, the time marginals of a law on a space of continuous paths form a
continuous curve of probability measures.

`MeasureTheory.ProbabilityMeasure.continuous_map_of_continuous_uncurry` allows the input law
to vary together with the parameter of a jointly continuous map. It combines Mathlib's
`ProbabilityMeasure.continuous_prod` and `continuous_diracProba` by representing the
parameter as a Dirac factor.

**The mapping theorem**, `MeasureTheory.ProbabilityMeasure.tendsto_map_of_ae_continuousAt`: along a
countably generated filter, weak convergence `P i → Q` is preserved by a map `h` that is almost
everywhere measurable for every `P i` and continuous at `Q`-almost every point, with no
measurability hypothesis at the limit (Billingsley, *Convergence of Probability Measures*, 2nd
ed., Theorem 2.7, for measurable maps between metric spaces). Its measure-level core,
`MeasureTheory.ProbabilityMeasure.limsup_measure_preimage_le_of_tendsto`, is the closed-set
portmanteau bound for preimages, which needs no measurability at all: the closure of `h ⁻¹' F`
lies in `h ⁻¹' F` up to the discontinuity set of `h`. The limit law may charge discontinuities
only on a null set: the point masses at `1 / (n + 1)` converge to the point mass at `0`, while
their images under the indicator of `(0, ∞)` stay at the point mass at `1`.

On the nonnegative real half-line, square-root and squaring pushforwards preserve and reflect
weak convergence (`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_map_sqrt` and
`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_map_sq`).

`MeasureTheory.Measure.toProbabilityMeasure_map_map`: the image under `g` of the law of an almost
everywhere measurable `f`, as a probability measure, is the law of `g ∘ f`.
-/

public section

namespace MeasureTheory.Measure

/-- The image under `g` of the law of `f`, as a probability measure, is the law of `g ∘ f`. This is
`AEMeasurable.map_map_of_aemeasurable` for bundled probability measures. -/
theorem toProbabilityMeasure_map_map {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → X} {g : X → Y}
    (hg : AEMeasurable g (μ.map f)) (hf : AEMeasurable f μ) :
    (μ.map f).toProbabilityMeasure.map g = (μ.map (g ∘ f)).toProbabilityMeasure := by
  rw [← toProbabilityMeasure_map, toProbabilityMeasure_inj]
  exact hg.map_map_of_aemeasurable hf

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [OpensMeasurableSpace Y]

/-- A continuous measurable map induces a continuous pushforward of probability measures for
the weak topologies, even when the target's measurable space is finer than its Borel space. -/
@[fun_prop]
lemma continuous_map_of_measurable {f : X → Y} (hf : Continuous f) (hm : Measurable f) :
    Continuous (fun μ : ProbabilityMeasure X ↦ μ.map f) := by
  rw [continuous_iff_forall_continuous_lintegral]
  intro g
  simpa [lintegral_map (by fun_prop : Measurable fun y ↦ (g y : ENNReal)) hm]
    using continuous_lintegral_boundedContinuousFunction (g.compContinuous ⟨f, hf⟩)

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open TopologicalSpace

variable {T X Y : Type*} [TopologicalSpace T] [SecondCountableTopology T] [PseudoMetrizableSpace T]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward by a jointly continuous map depends weakly continuously on both its
parameter and its input probability law. -/
lemma continuous_map_of_continuous_uncurry {f : T → X → Y}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p : T × ProbabilityMeasure X ↦ p.2.map (f p.1)) := by
  -- The Borel σ-algebra of `T` is only used to view `T` as a space of Dirac masses.
  borelize T
  have h : Continuous fun p : T × ProbabilityMeasure X ↦
      ((diracProba p.1).prod p.2).map (Function.uncurry f) := by
    have := continuous_diracProba (X := T)
    fun_prop
  refine h.congr fun p ↦ toMeasure_injective ?_
  -- `diracProba` bundles `Measure.dirac` with its probability-measure instance.
  have hd : (diracProba p.1).toMeasure = Measure.dirac p.1 := (rfl)
  simp [hd, Measure.dirac_prod, Measure.map_map hf.measurable measurable_prodMk_left,
    Function.comp_def]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open Filter Topology

/-- Dilating real probability measures by factors tending to one preserves their weak
limits in both directions. The factors need only be eventually nonzero. -/
theorem tendsto_map_mul_iff {ι : Type*} (ν : ι → ProbabilityMeasure ℝ) {l : Filter ι}
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 1)) {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun i ↦ (ν i).map (fun x ↦ c i * x)) l (𝓝 μ) ↔ Tendsto ν l (𝓝 μ) := by
  have hcont := continuous_map_of_continuous_uncurry
    (f := fun c x : ℝ ↦ c * x) (by fun_prop)
  have hid : μ.map (fun x ↦ x) = μ := by
    apply toMeasure_injective
    simp [toMeasure_map]
  constructor
  · intro h
    have hi : Tendsto (fun i ↦ (c i)⁻¹) l (𝓝 1) := by
      simpa using hc.inv₀ one_ne_zero
    have ht := (hcont.tendsto (1, μ)).comp (hi.prodMk_nhds h)
    have hne : ∀ᶠ i in l, c i ≠ 0 := hc.eventually_ne one_ne_zero
    simp only [Function.comp_def, one_mul, hid] at ht
    exact ht.congr' (hne.mono fun i hi ↦ by
      apply toMeasure_injective
      simp only [toMeasure_map]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def, hi])
  · intro h
    have ht := (hcont.tendsto (1, μ)).comp (hc.prodMk_nhds h)
    simpa only [Function.comp_def, one_mul, hid] using ht

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open Filter Topology

variable {ι Ω E : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace Ω]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- If `f i ω → g ω` for almost every `ω`, then the laws of `f i` converge weakly to the law
of `g`. -/
lemma tendsto_map_of_ae_tendsto (P : ProbabilityMeasure Ω) {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ i, AEMeasurable (f i) P) (hg : AEMeasurable g P)
    (h : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun i ↦ f i ω) l (𝓝 (g ω))) :
    Tendsto (fun i ↦ P.map (f i)) l (𝓝 (P.map g)) :=
  (tendstoInDistribution_of_ae_tendsto hf hg h).tendsto

/-- The images of a probability measure under maps which tend almost everywhere to the identity
converge weakly to the measure. -/
lemma tendsto_map_of_ae_tendsto_id (μ : ProbabilityMeasure E) {f : ι → E → E}
    (hf : ∀ i, AEMeasurable (f i) μ)
    (h : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun i ↦ f i x) l (𝓝 x)) :
    Tendsto (fun i ↦ μ.map (f i)) l (𝓝 μ) := by
  have hid : μ.map id = μ := toMeasure_injective (by simp [toMeasure_map])
  simpa only [hid] using μ.tendsto_map_of_ae_tendsto hf aemeasurable_id h

/-- The truncations of a probability measure on `ℝ` at levels tending to infinity converge weakly
to the measure. -/
lemma tendsto_map_min (μ : ProbabilityMeasure ℝ) {c : ι → ℝ} (hc : Tendsto c l atTop) :
    Tendsto (fun i ↦ μ.map (fun x ↦ min x (c i))) l (𝓝 μ) :=
  μ.tendsto_map_of_ae_tendsto_id (fun i ↦ by fun_prop)
    (.of_forall fun _ ↦ tendsto_const_nhds.min_atTop hc)

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

variable {T Ω E : Type*} [TopologicalSpace T] [SequentialSpace T] [MeasurableSpace Ω]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- If `f t ω` depends continuously on `t` for almost every `ω`, then the laws `P.map (f t)`
depend continuously on `t` for the weak topology. For instance, the time marginals of a law on a
space of continuous paths form a continuous curve. -/
lemma continuous_map_of_ae_continuous (P : ProbabilityMeasure Ω) {f : T → Ω → E}
    (hf : ∀ t, AEMeasurable (f t) P) (hcont : ∀ᵐ ω ∂(P : Measure Ω), Continuous fun t ↦ f t ω) :
    Continuous fun t ↦ P.map (f t) :=
  continuous_iff_seqContinuous.2 fun _ t hx ↦ P.tendsto_map_of_ae_tendsto
    (fun _ ↦ hf _) (hf t) (hcont.mono fun _ h ↦ (h.tendsto t).comp hx)

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open Filter Topology

variable {ι S S' : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [HasOuterApproxClosed S] [TopologicalSpace S'] {L : Filter ι} {P : ι → ProbabilityMeasure S}
  {Q : ProbabilityMeasure S} {h : S → S'}

/-- Closed-set portmanteau bound for preimages: if `P i → Q` weakly and `h` is continuous at
`Q`-almost every point, then for every closed `F` the limsup of the masses of `h ⁻¹' F` is at most
its mass under `Q`. Neither `h` nor `h ⁻¹' F` needs to be measurable. -/
theorem limsup_measure_preimage_le_of_tendsto (hPQ : Tendsto P L (𝓝 Q))
    (hcont : ∀ᵐ x ∂(Q : Measure S), ContinuousAt h x) {F : Set S'} (hF : IsClosed F) :
    L.limsup (fun i ↦ (P i : Measure S) (h ⁻¹' F)) ≤ (Q : Measure S) (h ⁻¹' F) :=
  calc L.limsup (fun i ↦ (P i : Measure S) (h ⁻¹' F))
      _ ≤ L.limsup (fun i ↦ (P i : Measure S) (closure (h ⁻¹' F))) :=
        limsup_le_limsup (.of_forall fun _ ↦ measure_mono subset_closure)
      _ ≤ (Q : Measure S) (closure (h ⁻¹' F)) :=
        limsup_measure_closed_le_of_tendsto hPQ isClosed_closure
      _ ≤ (Q : Measure S) (h ⁻¹' F) := measure_mono_ae <| hcont.mono fun _ hx hxF ↦
        hF.closure_subset (hx.continuousWithinAt.mem_closure hxF (Set.mapsTo_preimage h F))

/-- **The mapping theorem.** Along a countably generated filter, if `P i → Q` weakly and `h` is
almost everywhere measurable for every `P i` and continuous at `Q`-almost every point, then the
image laws `(P i).map h` converge weakly to `Q.map h`. -/
theorem tendsto_map_of_ae_continuousAt [L.IsCountablyGenerated] [MeasurableSpace S']
    [BorelSpace S']
    (hPQ : Tendsto P L (𝓝 Q)) (hmeas : ∀ i, AEMeasurable h (P i))
    (hcont : ∀ᵐ x ∂(Q : Measure S), ContinuousAt h x) :
    Tendsto (fun i ↦ (P i).map h) L (𝓝 (Q.map h)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  have hmap (i : ι) : ((P i).map h : Measure S') F = (P i : Measure S) (h ⁻¹' F) :=
    (P i).map_apply' (hmeas i) hF.measurableSet
  rw [funext hmap, Q.map_apply' (TauCeti.aemeasurable_of_ae_continuousAt hcont) hF.measurableSet]
  exact limsup_measure_preimage_le_of_tendsto hPQ hcont hF

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- Square roots undo the squaring pushforward of a nonnegative real probability law. -/
@[simp]
theorem map_sqrt_map_sq (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    (μ.map (fun x ↦ x ^ 2)).map Real.sqrt = μ := by
  apply toMeasure_injective
  simp only [toMeasure_map, Measure.map_sqrt_map_sq _ hμ]

/-- Squaring undoes the square-root pushforward of a nonnegative real probability law. -/
@[simp]
theorem map_sq_map_sqrt (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    (μ.map Real.sqrt).map (fun x ↦ x ^ 2) = μ := by
  apply toMeasure_injective
  simp only [toMeasure_map, Measure.map_sq_map_sqrt _ hμ]

/-- Weak convergence of eventually nonnegative real probability laws is equivalent to
weak convergence of their square-root pushforwards, for any filter. -/
theorem tendsto_iff_tendsto_map_sqrt
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure ℝ), 0 ≤ x)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    Filter.Tendsto μs l (nhds μ) ↔
      Filter.Tendsto (fun i ↦ (μs i).map Real.sqrt) l (nhds (μ.map Real.sqrt)) := by
  constructor
  · exact fun h ↦ (continuous_map Real.continuous_sqrt).tendsto μ |>.comp h
  · intro h
    have hs := (continuous_map (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 2)))
      |>.tendsto (μ.map Real.sqrt) |>.comp h
    rw [map_sq_map_sqrt μ hμ] at hs
    apply hs.congr'
    filter_upwards [hμs] with i hi
    exact map_sq_map_sqrt (μs i) hi

/-- Weak convergence of eventually nonnegative real probability laws is equivalent to
weak convergence of their squaring pushforwards, for any filter. -/
theorem tendsto_iff_tendsto_map_sq
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure ℝ), 0 ≤ x)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    Filter.Tendsto μs l (nhds μ) ↔
      Filter.Tendsto (fun i ↦ (μs i).map (fun x ↦ x ^ 2)) l
        (nhds (μ.map (fun x ↦ x ^ 2))) := by
  constructor
  · exact fun h ↦ (continuous_map (by fun_prop)).tendsto μ |>.comp h
  · intro h
    have hs := (continuous_map Real.continuous_sqrt)
      |>.tendsto (μ.map (fun x ↦ x ^ 2)) |>.comp h
    rw [map_sqrt_map_sq μ hμ] at hs
    apply hs.congr'
    filter_upwards [hμs] with i hi
    exact map_sqrt_map_sq (μs i) hi

end MeasureTheory.ProbabilityMeasure
