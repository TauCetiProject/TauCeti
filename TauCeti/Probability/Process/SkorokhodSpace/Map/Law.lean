/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Complete
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# Laws of càdlàg paths in a subspace of a larger state space

Let `f : E → F` be a topological embedding, for instance the inclusion of a locally compact space
in its one-point compactification. Composition with `f` embeds the càdlàg paths in `E` into those in
`F`. Compactness, hence tightness of laws of paths, may be easier to obtain in `F`.

* `Continuous.measurableEmbedding_cadlagMap`: if `E` is Polish and `f` is continuous and injective,
  composition with `f` is a measurable embedding. In particular the paths of the form `f ∘ x` with
  `x` a càdlàg path in `E` form a Borel set of paths in `F`.
* `Continuous.measurable_cadlagMap_comp`: if `f` is continuous, `F` is second countable and the open
  sets of `E` are measurable, the random path `f ∘ X` in `F` is measurable as soon as the values
  `X t` are.
* `Continuous.map_cadlagMap_map`: pushing a law of paths forward by composition with `f` and then
  with `g` is pushing it forward by composition with `g ∘ f`.
  `Continuous.map_cadlagMap_map_comp` is the version for the law of a random path `f ∘ X`, where `X`
  need only have measurable values.
* `Topology.IsInducing.tendstoInDistribution_of_isTight_cadlagMap`: for second countable `E`, if
  the laws of the images `f ∘ X i` are tight on the paths in `F`, and the finite-dimensional laws of
  the `X i` converge to those of a random path `Z` in `E`, then `X i → Z` in law on the paths in
  `E`. That the limit has its paths in `E` is essential: for `E = ℝ`, the constant paths `n`
  converge in the one-point compactification to the constant path at the added point.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Corollary 3.2, p. 110, and Corollary 9.3, p. 144.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped NNReal

/-- For a Polish space `E`, composition with a continuous injective map `f : E → F` is a measurable
embedding of the càdlàg paths in `E` into those in `F`. In particular its range is a Borel set. -/
theorem Continuous.measurableEmbedding_cadlagMap {E F : Type*} [PseudoEMetricSpace E]
    [PolishSpace E] [EMetricSpace F] {f : E → F} (hf : Continuous f) (hinj : Injective f) :
    MeasurableEmbedding (Cadlag.map f) :=
  hf.cadlagMap.measurableEmbedding (hinj.cadlagMap hf)

/-- Let `f : E → F` be continuous, with `F` second countable, and let the σ-algebra of `E` contain
the open sets. If every value `X t` of a random càdlàg path `X` in `E` is measurable, then the
random path `f ∘ X` is measurable for the Borel σ-algebra of the paths in `F`. The space `E` needs
neither a distance nor a countability assumption. -/
theorem Continuous.measurable_cadlagMap_comp {E F Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoEMetricSpace F] [SecondCountableTopology F]
    {mΩ : MeasurableSpace Ω} {f : E → F} (hf : Continuous f) {X : Ω → Cadlag E}
    (hX : ∀ t, Measurable fun ω ↦ X ω t) : Measurable fun ω ↦ Cadlag.map f (X ω) := by
  borelize F
  refine Cadlag.measurable_iff_eval.2 fun t ↦ ?_
  simpa only [Cadlag.map_apply _ hf, comp_def] using hf.measurable.comp (hX t)

/-- For continuous `f : E → F` and `g : F → G`, the image of a measure on the càdlàg paths in `E`
under composition with `f` and then with `g` is its image under composition with `g ∘ f`. -/
theorem Continuous.map_cadlagMap_map {E F G : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    [PseudoEMetricSpace G] {f : E → F} {g : F → G} (hg : Continuous g) (hf : Continuous f)
    (P : Measure (Cadlag E)) :
    (P.map (Cadlag.map f)).map (Cadlag.map g) = P.map (Cadlag.map (g ∘ f)) := by
  rw [Measure.map_map hg.cadlagMap.measurable hf.cadlagMap.measurable]
  simp only [comp_def, Cadlag.map_map _ _ hf]

/-- Let `f : E → F` and `g : F → G` be continuous, with `F` second countable, and let the σ-algebra
of `E` contain the open sets. If every value `X t` of a random càdlàg path `X` in `E` is measurable,
then the image of the law of `f ∘ X` under composition with `g` is the law of `(g ∘ f) ∘ X`. -/
theorem Continuous.map_cadlagMap_map_comp {E F G Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoEMetricSpace F] [SecondCountableTopology F]
    [PseudoEMetricSpace G] {mΩ : MeasurableSpace Ω} {f : E → F} {g : F → G} (hg : Continuous g)
    (hf : Continuous f) {X : Ω → Cadlag E} (hX : ∀ t, Measurable fun ω ↦ X ω t) (μ : Measure Ω) :
    (μ.map fun ω ↦ Cadlag.map f (X ω)).map (Cadlag.map g) =
      μ.map fun ω ↦ Cadlag.map (g ∘ f) (X ω) := by
  rw [Measure.map_map hg.cadlagMap.measurable (hf.measurable_cadlagMap_comp hX)]
  simp only [comp_def, Cadlag.map_map _ _ hf]

/-- **Convergence in law from tightness in a larger state space** (Ethier–Kurtz, Chapter 3,
Corollary 9.3, second part). Let `f : E → F` induce the topology of `E`. Let `X i` and `Z` be random
càdlàg paths in `E`. If the laws of the paths `f ∘ X i` are tight, and the finite-dimensional laws
of the `X i` at the times of a dense set `S` converge to those of `Z`, then `X i → Z` in
distribution. Here `E` is second countable, while `F` need not be. No compact containment condition
in `E` is assumed. -/
theorem Topology.IsInducing.tendstoInDistribution_of_isTight_cadlagMap {E F ι : Type*}
    [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoEMetricSpace F] {L : Filter ι}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E} {f : E → F}
    (hf : IsInducing f)
    (htight : IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ Cadlag.map f (X i ω)))
    {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun i ω (t : J) ↦ X i ω t) L (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X L Z μ μ' := by
  borelize F
  -- Replace `F` by the closure of the range of `f`, which is second countable.
  let F₀ := closure (range f)
  have : SecondCountableTopology F₀ :=
    (isSeparable_range hf.continuous).closure.secondCountableTopology
  let g : E → F₀ := fun e ↦ ⟨f e, subset_closure (mem_range_self e)⟩
  have hg : IsInducing g := .of_comp (by fun_prop) continuous_subtypeVal hf
  have hval : IsClosedEmbedding (Cadlag.map ((↑) : F₀ → F)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.cadlagMap
  have hX (i : ι) : AEMeasurable (X i) (μ i) :=
    hS.cadlag_aemeasurable fun J hJ ↦ (hfdd J hJ).forall_aemeasurable i
  have htight₀ : IsTightMeasureSet (range fun i ↦ (μ i).map (Cadlag.map g ∘ X i)) := by
    refine (htight.subset ?_).of_map (fun _ _ ↦ hval.continuous.aemeasurable)
      hval.tendsto_cocompact
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    beta_reduce
    rw [AEMeasurable.map_map_of_aemeasurable hval.continuous.aemeasurable
      (hg.continuous.cadlagMap.measurable.comp_aemeasurable (hX i))]
    simp only [comp_def, Cadlag.map_map _ _ hg.continuous, g]
  refine hg.cadlagMap.tendstoInDistribution_comp_iff.1 <|
    Cadlag.tendstoInDistribution_of_isTight htight₀ hS fun J hJ ↦ ?_
  -- The values of `g ∘ X i` at the times of `J` are a continuous function of those of `X i`.
  simpa only [comp_def, Cadlag.map_apply _ hg.continuous] using
    (hfdd J hJ).continuous_comp (Pi.continuous_postcomp' fun _ ↦ hg.continuous)
