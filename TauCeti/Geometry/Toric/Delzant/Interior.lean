/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Basic

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.HalfSpace

/-!
# The interior and boundary of a Delzant polytope

Let `i : N →+ V` be a lattice in a real normed space, and let the inward normals `u : ι → N` and
support constants `c : ι → ℝ`, finitely many, cut out the facet polyhedron

`Δ = {x ∈ V* | c j ≤ ⟨x, u j⟩ for every j}`

(`TauCeti.Toric.facetPolyhedron i u c`). This file identifies its interior and its boundary in the
dual space `V*`.

* When no normal maps to zero in `V`, so that no facet pairing vanishes, the interior of `Δ` is
  the set where every facet inequality is strict (`TauCeti.Toric.interior_facetPolyhedron`), as for
  every finite intersection of closed half-spaces (`TauCeti.interior_setOf_forall_le_apply`).
  So the interior consists of the points of `Δ` lying on none of the facets, and the boundary of
  the points of `Δ` lying on at least one (`TauCeti.Toric.frontier_facetPolyhedron`).
* **A Delzant polytope has nonempty interior.** For an injective lattice map, a Delzant
  presentation has a point on none of its facets
  (`TauCeti.Toric.IsDelzant.exists_activeSet_eq_empty`), which therefore lies in the interior
  (`TauCeti.Toric.IsDelzant.interior_nonempty`). This is the full-dimensionality clause of the
  usual definition of a Delzant polytope, which the predicate `TauCeti.Toric.IsDelzant` does not
  list among its conditions. Being convex, the polytope is then the closure of its interior
  (`TauCeti.Toric.IsDelzant.closure_interior_facetPolyhedron`).

## Main results

* `TauCeti.Toric.interior_facetPolyhedron`, `TauCeti.Toric.mem_interior_facetPolyhedron_iff`:
  if no facet pairing vanishes, the interior of a facet polyhedron is the set where every facet
  inequality is strict, that is, the set of its points lying on no facet. For a Delzant polytope
  and an injective lattice map no facet pairing vanishes
  (`TauCeti.Toric.IsDelzant.facetPairing_ne_zero`).
* `TauCeti.Toric.frontier_facetPolyhedron`: if no facet pairing vanishes, the boundary of a facet
  polyhedron is the set of its points lying on some facet.
* `TauCeti.Toric.IsDelzant.interior_nonempty`: a Delzant polytope has nonempty interior.
* `TauCeti.Toric.IsDelzant.closure_interior_facetPolyhedron`: a Delzant polytope is the closure
  of its interior.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Definition 28.1 (a Delzant polytope is an `n`-dimensional polytope in `ℝⁿ`).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

open Set

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-- **The interior of a facet polyhedron.** If no facet pairing vanishes, the interior of a facet
polyhedron with finitely many facets is the set where every facet inequality is strict. -/
theorem interior_facetPolyhedron [Finite ι] (hu : ∀ j, facetPairing i u j ≠ 0) :
    interior (facetPolyhedron i u c) = {x | ∀ j, c j < x (i (u j))} := by
  -- Read the facet pairings as continuous functionals on `V*`.
  have hφ (j : ι) : ContinuousLinearMap.apply ℝ ℝ (i (u j)) ≠ 0 := fun h ↦
    hu j (LinearMap.ext fun x ↦ by simpa using congrArg (· x) h)
  have hΔ : facetPolyhedron i u c = {x | ∀ j, c j ≤ ContinuousLinearMap.apply ℝ ℝ (i (u j)) x} := by
    ext x
    simp
  simpa [hΔ] using interior_setOf_forall_le_apply hφ c

/-- If no facet pairing vanishes, a point is in the interior of a facet polyhedron with finitely
many facets exactly when it lies in the polyhedron and on none of its facets. -/
theorem mem_interior_facetPolyhedron_iff [Finite ι] (hu : ∀ j, facetPairing i u j ≠ 0)
    {x : StrongDual ℝ V} :
    x ∈ interior (facetPolyhedron i u c) ↔
      x ∈ facetPolyhedron i u c ∧ activeSet (facetPairing i u) c x = ∅ := by
  rw [interior_facetPolyhedron hu, mem_ofPred_eq, eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨mem_facetPolyhedron.2 fun j ↦ (h j).le, fun j hj ↦ (h j).ne' ?_⟩,
    fun ⟨hx, h⟩ j ↦ (mem_facetPolyhedron.1 hx j).lt_of_ne fun hj ↦ h j ?_⟩
  · simpa using mem_activeSet.1 hj
  · simpa [mem_activeSet] using hj.symm

/-- **The boundary of a facet polyhedron.** If no facet pairing vanishes, the boundary of a facet
polyhedron with finitely many facets is the set of its points lying on some facet. -/
theorem frontier_facetPolyhedron [Finite ι] (hu : ∀ j, facetPairing i u j ≠ 0) :
    frontier (facetPolyhedron i u c) =
      {x ∈ facetPolyhedron i u c | (activeSet (facetPairing i u) c x).Nonempty} := by
  ext x
  rw [frontier, isClosed_facetPolyhedron.closure_eq, Set.mem_sdiff,
    mem_interior_facetPolyhedron_iff hu]
  simp only [mem_ofPred_eq, ← ne_empty_iff_nonempty]
  tauto

namespace IsDelzant

variable [Finite ι] (hΔ : IsDelzant i u c) (hi : Function.Injective i)
include hΔ hi

/-- **A Delzant polytope has nonempty interior.** For an injective lattice map, a Delzant polytope
with finitely many facets has an interior point in `V*`: it is full-dimensional. -/
theorem interior_nonempty : (interior (facetPolyhedron i u c)).Nonempty := by
  obtain ⟨x, hx, hx₀⟩ := hΔ.exists_activeSet_eq_empty hi
  exact ⟨x, (mem_interior_facetPolyhedron_iff (hΔ.facetPairing_ne_zero hi)).2 ⟨hx, hx₀⟩⟩

/-- **A Delzant polytope is the closure of its interior.** -/
theorem closure_interior_facetPolyhedron :
    closure (interior (facetPolyhedron i u c)) = facetPolyhedron i u c := by
  rw [convex_facetPolyhedron.closure_interior_eq_closure_of_nonempty_interior
    (hΔ.interior_nonempty hi), isClosed_facetPolyhedron.closure_eq]

end IsDelzant

end TauCeti.Toric
