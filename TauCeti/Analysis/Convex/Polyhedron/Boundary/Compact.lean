/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.Algebra.Affine.Span

/-!
# Compact convex polyhedra and their frontiers

A real normed space containing a nonempty bounded convex polyhedron is finite-dimensional.
A common kernel vector of the defining linear parts gives a ray inside the polyhedron,
so boundedness forces the common kernel to be trivial.

In a real topological vector space, the ambient frontier of a compact convex polyhedron is a
finite union of compact convex polyhedra. With nonempty interior it is the union of the nonempty
proper exposed faces, and with empty interior it is the whole polyhedron.
-/

public section

open Set

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- A real normed space containing a nonempty bounded convex polyhedron is finite-dimensional. -/
theorem IsConvexPolyhedron.finiteDimensional_of_isBounded (hs : IsConvexPolyhedron s)
    (hne : s.Nonempty) (hb : Bornology.IsBounded s) : FiniteDimensional ℝ E := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hs
  obtain ⟨x, hx⟩ := hne
  let L : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (g i).toAffineMap.linear
  refine FiniteDimensional.of_injective L ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  obtain ⟨t, -, ht⟩ := hb.exists_pos_add_smul_notMem x (norm_ne_zero_iff.mpr hne)
  apply ht
  intro i
  have hvi : (g i).contLinear v = 0 := by
    simpa only [L, LinearMap.pi_apply, ContinuousAffineMap.coe_linear_eq_coe_contLinear,
      Pi.zero_apply] using congrFun hv i
  rw [add_comm x, ← vadd_eq_add, (g i).map_vadd, map_smul, hvi, smul_zero, zero_vadd]
  exact hx i

end NormedSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E}

/-- The ambient frontier of a compact convex polyhedron in a real topological vector space is
exactly a finite union of compact convex polyhedra. -/
theorem IsConvexPolyhedron.exists_polyhedral_frontier (hs : IsConvexPolyhedron s)
    (hcompact : IsCompact s) :
    ∃ C : Finset (Set E),
      (∀ P ∈ C, IsCompact P ∧ IsConvexPolyhedron P) ∧ (⋃ P ∈ C, P) = frontier s := by
  classical
  rcases (interior s).eq_empty_or_nonempty with he | hne
  · refine ⟨{s}, ?_, ?_⟩
    · intro P hP
      obtain rfl := Finset.mem_singleton.mp hP
      exact ⟨hcompact, hs⟩
    · simp [hs.isClosed.frontier_eq, he]
  · have hspan : affineSpan ℝ s = ⊤ := by
      have : IsTopologicalAddGroup E :=
        { toContinuousNeg := ContinuousNeg.of_continuousConstSMul ℝ E }
      exact affineSpan_eq_top_of_interior_nonempty ℝ hne
    have hfrontier : intrinsicFrontier ℝ s = frontier s := by
      rw [intrinsicFrontier, hspan]
      change Subtype.val '' frontier (Subtype.val ⁻¹' s : Set (univ : Set E)) = frontier s
      rw [← isOpen_univ.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage
        continuous_subtypeVal s, Subtype.image_preimage_coe, univ_inter]
    have hfinite : {P | IsExposed ℝ s P ∧ P.Nonempty ∧ P ≠ s}.Finite :=
      hs.finite_setOf_isExposed.subset fun _ hP => hP.1
    refine ⟨hfinite.toFinset, ?_, ?_⟩
    · intro P hP
      have hexposed : IsExposed ℝ s P := (hfinite.mem_toFinset.mp hP).1
      exact ⟨hcompact.of_isClosed_subset (hexposed.isClosed hs.isClosed) hexposed.subset,
        hexposed.isExtreme.isConvexPolyhedron hs (hexposed.convex hs.convex)⟩
    · change (⋃ P ∈ (hfinite.toFinset : Set (Set E)), P) = frontier s
      rw [← sUnion_eq_biUnion, hfinite.coe_toFinset, ← hs.intrinsicFrontier_eq_sUnion_isExposed_ne,
        hfrontier]

end TauCeti
