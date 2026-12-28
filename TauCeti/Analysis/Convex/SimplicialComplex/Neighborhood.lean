/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.SimplicialComplex.Regular
import TauCeti.Analysis.Normed.Affine.HalfSpace

/-!
# Simplicial neighbourhoods

In a finite-dimensional real normed space, every neighbourhood of a point contains the space of a
finite geometric simplicial complex which is itself a neighbourhood of the point
(`Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset`): a triangulation of a
full-dimensional simplex containing the point in its interior. The same holds in a closed
half-space `{y | c ≤ ℓ y}`, relative to the half-space, also at points of its boundary hyperplane
(`Geometry.SimplicialComplex.exists_finite_space_mem_nhdsWithin_subset`).

This is how local questions about piecewise-linear maps are reduced to finite simplicial
complexes, where subdivision theorems apply, and how the charts of a manifold modelled on a
half-space, such as Mathlib's `𝓡∂ n`, are covered by finite polyhedra.
-/

public section

open Set Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every neighbourhood `U` of a point `x` in a finite-dimensional real normed space contains the
space of a finite geometric simplicial complex which is a neighbourhood of `x`. -/
theorem exists_finite_space_mem_nhds_subset {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space ∈ 𝓝 x ∧ K.space ⊆ U := by
  obtain ⟨b, hx, hsub⟩ := exists_mem_interior_convexHull_affineBasis hU
  obtain ⟨K, hK, -, hspace, -⟩ := (finite_range b).exists_isRegular_vertices_eq ℝ
  exact ⟨K, hK, hspace ▸ mem_interior_iff_mem_nhds.1 hx, hspace ▸ hsub⟩

/-- **Simplicial neighbourhoods in a closed half-space.** Let `ℓ` be a continuous linear functional
on a finite-dimensional real normed space and `x` a point of the closed half-space
`{y | c ≤ ℓ y}`, possibly on its boundary hyperplane. Every neighbourhood `U` of `x` contains the
space of a finite geometric simplicial complex which lies in the half-space and is a neighbourhood
of `x` within the half-space. -/
theorem exists_finite_space_mem_nhdsWithin_subset {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x : E}
    (hx : c ≤ ℓ x) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space ∈ 𝓝[{y | c ≤ ℓ y}] x ∧
      K.space ⊆ U ∩ {y | c ≤ ℓ y} := by
  obtain ⟨b, hbx, hsub⟩ := TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le hx hU
  obtain ⟨K, hK, -, hspace, -⟩ := (finite_range b).exists_isRegular_vertices_eq ℝ
  exact ⟨K, hK, hspace ▸ hbx, hspace ▸ hsub⟩

end Geometry.SimplicialComplex
