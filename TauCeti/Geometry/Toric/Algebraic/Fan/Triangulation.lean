/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.Fan.ConvexSupport

/-!
# Triangulations of cones

A triangulation of a cone `C` is a fan of simplicial cones with support `C`. It decomposes the
lattice points of `C` into the lattice points of simplicial cones, which can be enumerated by
half-open parallelepipeds; this is how the generating functions of the solutions of linear
homogeneous Diophantine systems are computed.

Results on arbitrary fans apply to a triangulation of `C` through the equality of its support with
`C`. The relative interiors of its cones partition `C`, by
`TauCeti.Toric.Fan.existsUnique_mem_intrinsicInterior`. Every ray of a salient cone `C` belongs to
it, by `TauCeti.Toric.Fan.toPointedCone_mem_cones_of_support_eq`. By
`TauCeti.Toric.Fan.isSubdivision_ofCone_iff`, the triangulations of a toric cone are the simplicial
subdivisions of its fan of faces.

## Main definitions

* `TauCeti.Toric.Fan.IsTriangulation`: a fan is a triangulation of a cone.

## Main statements

* `TauCeti.Toric.Fan.isTriangulation_ofCone_iff`: the faces of a toric cone triangulate it if and
  only if it is simplicial.
* `TauCeti.Toric.Fan.IsTriangulation.maximal_iff_finrank_span_eq`: a cone of a triangulation is
  maximal if and only if it has the dimension of the triangulated cone.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit `21382f1`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean` proves that maximal cones of a
  triangulation have full dimension (`IsTriangulation.coneDim_eq_of_maximal`), for triangulations
  given as finite sets of cones.
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} {C σ : PointedCone ℝ V} {x : V}

/-- A fan `Φ` is a *triangulation* of a cone `C` if all its cones are simplicial and their union is
`C`. -/
@[mk_iff]
structure IsTriangulation (Φ : Fan i) (C : PointedCone ℝ V) : Prop where
  /-- Every cone of a triangulation is simplicial. -/
  isSimplicial : Φ.IsSimplicial
  /-- The cones of a triangulation of `C` cover exactly `C`. -/
  support_eq : Φ.support = C

namespace IsTriangulation

/-- A point lies in a triangulated cone if and only if it lies in a cone of the triangulation. -/
theorem mem_iff (h : Φ.IsTriangulation C) : x ∈ C ↔ ∃ σ ∈ Φ.cones, x ∈ σ := by
  rw [← SetLike.mem_coe, ← h.support_eq, Φ.mem_support]

/-- The cones of a triangulation of `C` are contained in `C`. -/
theorem le (h : Φ.IsTriangulation C) (hσ : σ ∈ Φ.cones) : σ ≤ C :=
  fun _ hx ↦ h.mem_iff.2 ⟨σ, hσ, hx⟩

/-- A triangulation has at least one cone. -/
theorem nonempty_cones (h : Φ.IsTriangulation C) : Φ.cones.Nonempty :=
  let ⟨σ, hσ, _⟩ := h.mem_iff.1 C.zero_mem
  ⟨σ, hσ⟩

/-- The zero cone belongs to every triangulation. -/
theorem bot_mem (h : Φ.IsTriangulation C) : ⊥ ∈ Φ.cones :=
  Φ.bot_mem h.nonempty_cones.choose_spec

/-- A cone of a triangulation of `C` is maximal for inclusion if and only if it has the dimension
of `C`. -/
theorem maximal_iff_finrank_span_eq (h : Φ.IsTriangulation C) (hσ : σ ∈ Φ.cones) :
    Maximal (· ∈ Φ.cones) σ ↔ Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) =
      Module.finrank ℝ (Submodule.span ℝ (C : Set V)) := by
  rw [Φ.maximal_iff_finrank_span_eq (h.support_eq ▸ C.convex) hσ, h.support_eq]

end IsTriangulation

/-- The fan of faces of a toric cone is a triangulation of it if and only if the cone is
simplicial. -/
@[simp]
theorem isTriangulation_ofCone_iff (hi : IsIntegralLattice i) (hC : IsToricCone i C) :
    (ofCone hi hC).IsTriangulation C ↔ C.IsSimplicial := by
  simp only [isTriangulation_iff, support_ofCone, and_true, isSimplicial_iff, mem_ofCone_cones]
  exact ⟨fun h ↦ h (.refl C), fun h _ hF ↦ h.of_isFaceOf hF⟩

end TauCeti.Toric.Fan
