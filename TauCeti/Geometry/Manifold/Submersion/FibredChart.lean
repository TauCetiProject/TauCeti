/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Fibred charts of submersions

A `C^n` submersion `f : P → B` reads, in Mathlib's normal-form charts, as a linear projection
`u ↦ (L u).1` for a linear equivalence `L : E ≃L[𝕜] F × K` between the model space of `P` and the
product of the model space `F` of `B` with a complement `K`. When both models are boundaryless,
the normal-form charts extend to partial diffeomorphisms onto open subsets of the model spaces, and
composing the chart of `P` with `L` gives partial diffeomorphisms `Φ` of `P` onto an open subset of
`F × K` and `ψ` of `B` onto an open subset of `F` in which `f` is the first projection:
`ψ (f y) = (Φ y).1` on the source of `Φ`
(`Manifold.IsSubmersionAtOfComplement.exists_partialDiffeomorph_fst`).

These *fibred charts* are the coordinates in which structures on a submersion, such as an
Ehresmann connection, take their local product form.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem for submersions).
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace Manifold.IsSubmersionAtOfComplement

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  {n : ℕ∞ω} {f : P → B} {x : P}

/-- **Submersions are projections in partial diffeomorphisms.** A `C^n` submersion `f : P → B` at
`x`, with complement `K` and boundaryless models, reads as the first projection `F × K → F` in
`C^n` partial diffeomorphisms `Φ` of `P` and `ψ` of `B` onto open subsets of `F × K` and of the
model space `F` of `B`: the source of `Φ` contains `x`, `f` maps it into the source of `ψ`, and
`ψ (f y) = (Φ y).1` on it. -/
theorem exists_partialDiffeomorph_fst (h : IsSubmersionAtOfComplement K I J n f x) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) n)
      (ψ : PartialDiffeomorph J 𝓘(𝕜, F) B F n),
      x ∈ Φ.source ∧ MapsTo f Φ.source ψ.source ∧ ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1 := by
  let φ := h.domChart.toPartialDiffeomorphOfMemMaximalAtlas h.domChart_mem_maximalAtlas
  let ψ := h.codChart.toPartialDiffeomorphOfMemMaximalAtlas h.codChart_mem_maximalAtlas
  let L : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F × K) E (F × K) n := h.equiv.toPartialDiffeomorph
  have hsource : (φ.trans L).source = h.domChart.source := by
    simp [φ, L]
  refine ⟨φ.trans L, ψ, hsource ▸ h.mem_domChart_source, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [ψ] using h.mapsto_domChart_source_codChart_source (hsource ▸ hy)
  · rw [hsource] at hy
    have hy' : h.domChart.extend I y ∈ (h.domChart.extend I).target :=
      (h.domChart.extend I).map_source (by rwa [OpenPartialHomeomorph.extend_source])
    have := h.writtenInCharts hy'
    simp only [comp_apply, (h.domChart.extend I).left_inv
      (by rwa [OpenPartialHomeomorph.extend_source])] at this
    simpa [φ, ψ, L, PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorph,
      OpenPartialHomeomorph.extend_coe] using this

end Manifold.IsSubmersionAtOfComplement

