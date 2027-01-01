/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Measurability of pullback integrals in the domain and the map

Let `ω` be a continuous field of alternating forms on a normed space `V`, for instance a test form.
For a compact set `K` in a finite-dimensional space `E`, a continuous map `f : E → V` and fixed
vectors `vᵢ` of `E`, consider the integral `∫ u in K, ω (f u) (Df(u) v₁, …, Df(u) vₖ)` of the
pullback of `ω` by `f`. This file shows that it depends measurably on the pair `(K, f)`, for the
Vietoris topology on compact sets and the compact-open topology on continuous maps. The derivative
is Mathlib's `fderiv`, which is zero where `f` is not differentiable, so no differentiability
of `f` is assumed.

## Main results

* `TauCeti.stronglyMeasurable_setIntegral_comp_fderiv`: the integral of the pullback over `K` is
  strongly measurable in `(K, f)`.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

/-- **Pullback integrals depend measurably on the domain and the map.** For a continuous field `ω`
of alternating forms, the integral `∫ u in K, ω (f u) (Df(u) v₁, …, Df(u) vₖ)` is strongly
measurable in the pair `(K, f)` of a compact set and a continuous map. -/
theorem stronglyMeasurable_setIntegral_comp_fderiv {E V G ι : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace (Compacts E)] [BorelSpace (Compacts E)] (μ : Measure E) [SFinite μ]
    {ω : V → V [⋀^ι]→L[ℝ] G} (hω : Continuous ω) (v : ι → E) :
    StronglyMeasurable fun p : Compacts E × C(E, V) ↦
      ∫ u in (p.1 : Set E), ω (p.2 u) (fderiv ℝ p.2 u ∘ v) ∂μ := by
  have := Fintype.ofFinite ι
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  borelize V
  have hmem : MeasurableSet {q : (Compacts E × C(E, V)) × E | q.2 ∈ q.1.1} :=
    (Compacts.isClosed_setOfPred_mem.preimage
      (by fun_prop : Continuous fun q : (Compacts E × C(E, V)) × E ↦ (q.2, q.1.1))).measurableSet
  have hd : Measurable fun q : (Compacts E × C(E, V)) × E ↦ fderiv ℝ q.1.2 q.2 :=
    measurable_fderiv_with_param ℝ (f := fun p : Compacts E × C(E, V) ↦ p.2) (by fun_prop)
  have hv : Measurable fun q : (Compacts E × C(E, V)) × E ↦ (fderiv ℝ q.1.2 q.2 ∘ v : ι → V) :=
    Measurable.of_eval fun j ↦ (ContinuousLinearMap.measurable_apply _).comp hd
  have hω' : Continuous fun q : (Compacts E × C(E, V)) × E ↦ ω (q.1.2 q.2) :=
    hω.comp (by fun_prop)
  have hev : Continuous fun p : (V [⋀^ι]→L[ℝ] G) × (ι → V) ↦ p.1 p.2 := by fun_prop
  have h := ((hev.comp_stronglyMeasurable
    (hω'.stronglyMeasurable.prodMk hv.stronglyMeasurable)).indicator hmem).integral_prod_right'
      (ν := μ)
  convert h using 2 with p
  rw [← integral_indicator p.1.isCompact.measurableSet]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ p.1 <;> simp [hu]

end TauCeti
