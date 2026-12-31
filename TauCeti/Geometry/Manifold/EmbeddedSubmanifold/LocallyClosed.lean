/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic

/-!
# Embedded submanifolds are locally closed

A subset `A` of a manifold is locally closed at the points near which it is an embedded submanifold
(`TauCeti.IsEmbeddedSubmanifoldAt.isLocallyClosedAt`): a chart identifies it there with a
finite-dimensional subspace, which is closed. So a set that is an embedded submanifold near each of
its points is locally closed (`TauCeti.isLocallyClosed_of_forall_isEmbeddedSubmanifoldAt`), hence
Borel (`TauCeti.measurableSet_of_forall_isEmbeddedSubmanifoldAt`). It need not be closed, and no
countability assumption on the manifold is made.
-/

public section

open Set Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} {k : ℕ}
  {A : Set M} {x : M}

/-- A set is locally closed at a point near which it is an embedded submanifold. -/
theorem IsEmbeddedSubmanifoldAt.isLocallyClosedAt (h : IsEmbeddedSubmanifoldAt I r k A x) :
    IsLocallyClosedAt A x := by
  obtain ⟨L, φ, hL, hxφ, hA, -, -⟩ := isEmbeddedSubmanifoldAt_iff.1 h
  have : FiniteDimensional 𝕜 L := Module.finite_of_rank_eq_nat hL
  refine isLocallyClosedAt_iff_exists_inter_closure_subset.2
    ⟨φ.source, φ.open_source.mem_nhds hxφ, fun y hy ↦ by_contra fun hyA ↦ ?_⟩
  obtain ⟨U, hU, hUA⟩ := hA.exists_mem_nhds_disjoint L.isClosed_of_finiteDimensional hy.1 hyA
  obtain ⟨z, hzU, hzA⟩ := mem_closure_iff_nhds.1 hy.2 U hU
  exact hUA.notMem_of_mem_left hzU hzA

/-- A set that is an embedded submanifold near each of its points is locally closed. -/
theorem isLocallyClosed_of_forall_isEmbeddedSubmanifoldAt
    (h : ∀ x ∈ A, IsEmbeddedSubmanifoldAt I r k A x) : IsLocallyClosed A :=
  isLocallyClosed_iff_isLocallyClosedAt.2 fun x hx ↦ (h x hx).isLocallyClosedAt

/-- A set that is an embedded submanifold near each of its points is a Borel set. -/
theorem measurableSet_of_forall_isEmbeddedSubmanifoldAt [MeasurableSpace M] [OpensMeasurableSpace M]
    (h : ∀ x ∈ A, IsEmbeddedSubmanifoldAt I r k A x) : MeasurableSet A := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := isLocallyClosed_of_forall_isEmbeddedSubmanifoldAt h
  exact hU.measurableSet.inter hZ.measurableSet

end TauCeti
