/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Morse functions on the interior of a manifold with corners

The interior has the same extended charts as the ambient manifold. This file records the resulting
pointwise identifications of critical points and nondegenerate critical points, and their global
Morse-function consequence. No globally boundaryless model is imposed on the ambient manifold.
-/



public section

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

namespace TauCeti

lemma mem_criticalPoints_interior_iff {x : I.interior M} :
    x ∈ criticalPoints 𝓘(ℝ, E) (f ∘ Subtype.val) ↔ (x : M) ∈ criticalPoints I f := by
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint,
    mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint x.property,
    ← I.extChartAt_interior_apply x x]
  rw [(I.interior_coord_eventuallyEq f x).fderiv_eq]

lemma isManifoldNondegenerateCriticalPoint_interior_iff {x : I.interior M} :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f ∘ Subtype.val) x ↔
      IsManifoldNondegenerateCriticalPoint I f (x : M) := by
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff,
    ← I.extChartAt_interior_apply x x]
  exact (I.interior_coord_eventuallyEq f x).isNondegenerateCriticalPoint_iff


/-- Morse nondegeneracy on a manifold interior is equivalent to global Morse nondegeneracy of the
restriction to the interior, for a function smooth on the interior. -/
theorem isMorse_comp_subtypeVal_interior_iff
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (I.interior M)) :
    IsMorse 𝓘(ℝ, E) (f ∘ (Subtype.val : I.interior M → M)) ↔
      IsMorseOn I f (I.interior M) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints,
    isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl]
  have hfs := hf.comp_contMDiff I.contMDiff_subtypeVal_interior fun x ↦ x.property
  refine and_congr (iff_of_true hfs.contMDiffOn hf) ?_
  constructor
  · intro h x hx hxc
    exact isManifoldNondegenerateCriticalPoint_interior_iff.1
      (h ⟨x, hx⟩ (mem_univ _) (mem_criticalPoints_interior_iff.2 hxc))
  · intro h x _ hxc
    exact isManifoldNondegenerateCriticalPoint_interior_iff.2
      (h x x.property (mem_criticalPoints_interior_iff.1 hxc))

end TauCeti
