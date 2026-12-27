/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.SkorokhodSpace.Map.Law
import TauCeti.Probability.Process.SkorokhodSpace.Map.Tight
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Compactification.OnePoint.Basic
import TauCeti.Topology.Compactification.OnePoint.SecondCountable
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint

/-!
# Càdlàg paths and test functions vanishing at infinity

Let `H` be a dense set of continuous real functions on `E` that vanish at infinity, for instance
`C₀(E, ℝ)` itself or the functions with compact support. Knowing that the real paths `f ∘ x` have
tight laws for every `f ∈ H` does not make the laws of the paths `x` tight: the paths may escape to
infinity. If `E` is weakly locally compact and second countable, so that its one-point
compactification is pseudometrizable, it does make them tight as laws of paths in that
compactification, where compact containment is automatic.

* `Dense.cadlag_isTightMeasureSet_map_onePoint_iff`: a set of laws of càdlàg paths in `E` is tight
  on the paths in the one-point compactification iff its images under `x ↦ f ∘ x` are tight for
  every `f ∈ H`. The compactification may carry any extended distance inducing its topology.
* `Dense.cadlag_tendstoInDistribution_of_isTight_map`: for `E` weakly locally compact and second
  countable, if these images are tight and the finite-dimensional laws converge to those of a random
  path in `E`, then the random paths converge in law in `E`. Compact containment in `E` need not be
  checked; the limit is assumed to have its paths in `E`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Corollary 9.3, p. 144.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

/-- **Tightness in the one-point compactification** (Ethier–Kurtz, Chapter 3, Corollary 9.3, first
part). Let `H` be dense in `C₀(E, ℝ)`, and let `F` be the one-point compactification of `E` with an
extended distance inducing its topology, given by a homeomorphism `e : OnePoint E ≃ₜ F`. A set `S`
of measures on the càdlàg paths in `E` is tight on the paths in `F` iff, for every `f ∈ H`, the
images of the measures of `S` under `x ↦ f ∘ x` form a tight set.

Such an `F` exists exactly when `E` is weakly locally compact and second countable. Ethier and Kurtz
state that the second condition implies the first, for the laws of a sequence of random paths and
all of `C₀(E, ℝ)`. -/
theorem Dense.cadlag_isTightMeasureSet_map_onePoint_iff {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {H : Set C₀(E, ℝ)} (hH : Dense H) (e : OnePoint E ≃ₜ F)
    {S : Set (Measure (Cadlag E))} :
    IsTightMeasureSet (Measure.map (Cadlag.map fun x : E ↦ e x) '' S) ↔
      ∀ f ∈ H, IsTightMeasureSet (Measure.map (Cadlag.map f) '' S) := by
  have he : Continuous fun x : E ↦ e x := e.continuous.comp OnePoint.continuous_coe
  have : CompactSpace F := e.compactSpace
  -- The functions `f + c`, extended by `c` at infinity and read on `F`, are dense in `C(F, ℝ)`.
  let r : C(OnePoint E, ℝ) → C(F, ℝ) := fun g ↦ g.comp ⟨e.symm, e.symm.continuous⟩
  have hr : Surjective r := fun g ↦ ⟨g.comp ⟨e, e.continuous⟩, by ext; simp [r]⟩
  have hD := hr.denseRange.dense_image (ContinuousMap.continuous_precomp _)
    hH.image2_toOnePoint_add_const
  -- Restricted to `E`, they are the functions `f + c`.
  have hmap (f : C₀(E, ℝ)) (c : ℝ) :
      Measure.map (Cadlag.map (r (f.toOnePoint + .const (OnePoint E) c))) ''
          (Measure.map (Cadlag.map fun x : E ↦ e x) '' S) =
        Measure.map (Cadlag.map fun x ↦ f x + c) '' S := by
    simp only [image_image, (map_continuous _).map_cadlagMap_map he]
    simp [r, comp_def]
  rw [hD.cadlag_isTightMeasureSet_iff_map, forall_mem_image, forall_mem_image2]
  refine forall₂_congr fun f _ ↦ ⟨fun h ↦ ?_, fun h c _ ↦ ?_⟩
  · simpa only [hmap, add_zero] using h 0 (mem_univ 0)
  · have hc : Continuous fun y : ℝ ↦ y + c := by fun_prop
    simpa only [hmap, image_image, hc.map_cadlagMap_map (map_continuous f), comp_def] using
      h.map hc.cadlagMap

/-- **Convergence in law from test functions vanishing at infinity** (Ethier–Kurtz, Chapter 3,
Corollary 9.3). Let `E` be weakly locally compact and second countable, and let `H` be dense in
`C₀(E, ℝ)`. Let `X i` and `Z` be random càdlàg paths in `E`. If the laws of the real paths `f ∘ X i`
are tight for every `f ∈ H`, and the finite-dimensional laws of the `X i` at the times of a dense
set `S` converge to those of `Z`, then `X i → Z` in distribution. No compact containment condition
is assumed. -/
theorem Dense.cadlag_tendstoInDistribution_of_isTight_map {E ι : Type*}
    [PseudoEMetricSpace E] [WeaklyLocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {L : Filter ι}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E} {H : Set C₀(E, ℝ)}
    (hH : Dense H)
    (htight : ∀ f ∈ H, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ Cadlag.map f (X i ω)))
    {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun i ω (t : J) ↦ X i ω t) L (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X L Z μ μ' := by
  let := pseudoMetrizableSpacePseudoMetric (OnePoint E)
  have hX (i : ι) : AEMeasurable (X i) (μ i) :=
    hS.cadlag_aemeasurable fun J hJ ↦ (hfdd J hJ).forall_aemeasurable i
  refine OnePoint.isOpenEmbedding_coe.isInducing.tendstoInDistribution_of_isTight_cadlagMap
    ?_ hS hfdd
  have h := (hH.cadlag_isTightMeasureSet_map_onePoint_iff (.refl _)
    (S := range fun i ↦ (μ i).map (X i))).2 fun f hf ↦ by
      simpa only [← range_comp, comp_def, AEMeasurable.map_map_of_aemeasurable
        (map_continuous f).cadlagMap.measurable.aemeasurable (hX _)] using htight f hf
  simpa only [← range_comp, comp_def, Homeomorph.refl_apply, id_eq,
    AEMeasurable.map_map_of_aemeasurable
      OnePoint.continuous_coe.cadlagMap.measurable.aemeasurable (hX _)] using h
