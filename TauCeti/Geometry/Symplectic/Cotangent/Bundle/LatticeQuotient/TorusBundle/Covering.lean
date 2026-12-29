/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
public import TauCeti.Topology.VectorBundle.Lattice

/-!
# The covering space of a smooth cotangent lattice family

Let `Λ` be a smooth family of lattices in the cotangent bundle of a manifold `B`.
The lattice points form a covering space of `B` when the model is finite-dimensional at
every point (`TauCeti.CotangentBundle.IsSmoothLatticeFamily.isCoveringMap_latticeProj`).
On each frame neighbourhood, apply `TauCeti.isEvenlyCovered_latticeProj` to the continuous
sections of the given frame. This applies in particular to the period lattice of a regular
Lagrangian torus fibration.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {ι : Type*} {Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}

/-- The lattice points of a smooth lattice family form a covering space of the base. Over
each frame neighbourhood, integer coordinates identify the sheets. A basis at the point
provides the finite index type, so there is no restriction on the index over an empty base. -/
theorem IsSmoothLatticeFamily.isCoveringMap_latticeProj (h : IsSmoothLatticeFamily ι Λ)
    (hfin : B → FiniteDimensional ℝ E) :
    IsCoveringMap (latticeProj (E →L[ℝ] ℝ) Λ) := fun x ↦ by
  have := hfin x
  obtain ⟨U, hU, hx, α, hα⟩ := isSmoothLatticeFamily_iff.1 h x
  let := hα.isLocalFrameOn.fintypeOfFiniteDimensional hx
  have hι : Fintype.card ι = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Module.finrank_eq_card_basis (hα.isLocalFrameOn.toBasisAt hx)).symm
  exact (isEvenlyCovered_latticeProj hι hU
    (fun i ↦ (hα.isLocalFrameOn.contMDiffOn i).continuousOn)
    (fun _ hb ↦ hα.isLocalFrameOn.linearIndependent hb)
    (fun _ hb ↦ hα.eq_closure hb) hx).to_isEvenlyCovered_preimage

end TauCeti.CotangentBundle
