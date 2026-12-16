/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Lattice polytopes and their full regular triangulations

Let `L : Submodule ℤ E` be a lattice in a real vector space `E`. A lattice polytope is the convex
hull of finitely many points of `L`, and a lattice triangulation of a set `P` is a finite
geometric simplicial complex with vertices in `L` and underlying space `P`.

A lattice polytope contains finitely many lattice points, and it is their convex hull. It has a
regular lattice triangulation that is full: its vertices are all the lattice points of the
polytope. Full triangulations are the starting point for triangulations into simplices of small
index, since a simplex of a full triangulation contains no lattice points but its vertices.

## Main definitions

* `Submodule.IsLatticePolytope L P`: the set `P` is the convex hull of a finite subset of `L`.
* `Submodule.IsLatticeTriangulation L K P`: the complex `K` is a lattice triangulation of `P`.

## Main statements

* `Submodule.IsLatticePolytope.finite_inter`: a lattice polytope contains finitely many lattice
  points.
* `Submodule.IsLatticePolytope.exists_isRegular_vertices_eq`: every lattice polytope has a regular
  lattice triangulation whose vertices are exactly its lattice points.
* `Submodule.IsLatticeTriangulation.convexHull_inter_eq`: a face of a full lattice triangulation
  contains no lattice points but its vertices.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 2.1.
-/

public section

open Geometry Module

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}
  {K : SimplicialComplex ℝ E}

/-- A lattice polytope is the convex hull of a finite set of points of `L`. The empty set is a
lattice polytope. -/
def IsLatticePolytope (L : Submodule ℤ E) (P : Set E) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ L ∧ convexHull ℝ (S : Set E) = P

/-- The characterization of lattice polytopes as convex hulls of finite sets of lattice points. -/
theorem isLatticePolytope_iff : L.IsLatticePolytope P ↔
    ∃ S : Finset E, (S : Set E) ⊆ L ∧ convexHull ℝ (S : Set E) = P := Iff.rfl

/-- The convex hull of a finite set of points of `L` is a lattice polytope. -/
theorem isLatticePolytope_convexHull {S : Set E} (hS : S.Finite) (hSL : S ⊆ L) :
    L.IsLatticePolytope (convexHull ℝ S) :=
  ⟨hS.toFinset, by simpa using hSL, by simp⟩

/-- A lattice triangulation of `P` is a geometric simplicial complex with finitely many faces,
vertices in `L` and underlying space `P`. -/
structure IsLatticeTriangulation (L : Submodule ℤ E) (K : SimplicialComplex ℝ E)
    (P : Set E) : Prop where
  /-- The complex has finitely many faces. -/
  finite_faces : K.faces.Finite
  /-- Every vertex is a lattice point. -/
  vertices_subset : K.vertices ⊆ L
  /-- The underlying space is `P`. -/
  space_eq : K.space = P

namespace IsLatticePolytope

/-- A lattice polytope is convex. -/
theorem convex (hP : L.IsLatticePolytope P) : Convex ℝ P := by
  obtain ⟨S, -, rfl⟩ := hP
  exact convex_convexHull ℝ _

/-- A lattice polytope is the convex hull of its lattice points. -/
theorem convexHull_inter_eq (hP : L.IsLatticePolytope P) : convexHull ℝ (P ∩ L) = P := by
  refine (convexHull_min Set.inter_subset_left hP.convex).antisymm ?_
  obtain ⟨S, hSL, rfl⟩ := hP
  exact convexHull_mono fun x hx => ⟨subset_convexHull ℝ _ hx, hSL hx⟩

/-- A lattice polytope contains finitely many lattice points. -/
theorem finite_inter [L.IsLattice ℝ] (hP : L.IsLatticePolytope P) : (P ∩ L).Finite := by
  classical
  obtain ⟨S, -, rfl⟩ := hP
  have := IsLattice.free ℝ L
  have := IsLattice.finite ℝ L
  let b := Free.chooseBasis ℤ L
  -- The coordinates of `L` extend to functionals on `E`, which are bounded on the polytope.
  obtain ⟨f, hf⟩ :=
    (IsLattice.basis_linearIndependent ℝ L b).exists_dual_forall_apply_eq_ite
  have hcoord (x : L) (i) : f i x = b.repr x i := by
    have h : (f i).restrictScalars ℤ ∘ₗ L.subtype = Algebra.linearMap ℤ ℝ ∘ₗ b.coord i :=
      b.ext fun j => by
        obtain rfl | h := eq_or_ne i j
        · simp [hf]
        · simp [hf, h]
    simpa using LinearMap.congr_fun h x
  have hbound (i) : ∃ N : ℤ, ∀ x ∈ convexHull ℝ (S : Set E), |f i x| ≤ N := by
    obtain ⟨N, hN⟩ := exists_int_ge (∑ y ∈ S, |f i y|)
    refine ⟨N, fun x hx => abs_le.2 ?_⟩
    refine convexHull_min (t := f i ⁻¹' Set.Icc (-N : ℝ) N) (fun y hy => abs_le.1 ?_)
      ((convex_Icc _ _).linear_preimage (f i)) hx
    exact (Finset.single_le_sum (f := fun y => |f i y|) (fun y _ => abs_nonneg _) hy).trans hN
  choose N hN using hbound
  refine ((Set.finite_Icc (-N) N).image fun n => ((b.equivFun.symm n : L) : E)).subset ?_
  rintro x ⟨hxP, hxL⟩
  have h (i) : |b.repr ⟨x, hxL⟩ i| ≤ N i := by
    have := hN i x hxP
    rw [hcoord ⟨x, hxL⟩ i] at this
    exact_mod_cast this
  exact ⟨b.equivFun ⟨x, hxL⟩, ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩, by simp⟩

/-- **Full regular triangulations.** Every lattice polytope has a regular lattice triangulation
whose vertices are exactly its lattice points. -/
theorem exists_isRegular_vertices_eq [L.IsLattice ℝ] (hP : L.IsLatticePolytope P) :
    ∃ K : SimplicialComplex ℝ E,
      L.IsLatticeTriangulation K P ∧ K.IsRegular ∧ K.vertices = P ∩ L := by
  obtain ⟨K, hfin, hvert, hspace, hreg⟩ :=
    SimplicialComplex.exists_isRegular_vertices_eq ℝ hP.finite_inter
  exact ⟨K, ⟨hfin, hvert.trans_subset Set.inter_subset_right,
    hspace.trans hP.convexHull_inter_eq⟩, hreg, hvert⟩

end IsLatticePolytope

/-- A face of a full lattice triangulation contains no lattice points but its vertices. -/
theorem IsLatticeTriangulation.convexHull_inter_eq (hK : L.IsLatticeTriangulation K P)
    (hfull : K.vertices = P ∩ L) {s : Finset E} (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set E) ∩ L = s := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ⟨subset_convexHull ℝ _ hx, ?_⟩
  · have hxK : x ∈ K.vertices :=
      hfull ▸ ⟨hK.space_eq ▸ K.convexHull_subset_space hs hx.1, hx.2⟩
    exact (K.vertex_mem_convexHull_iff hxK hs).1 hx.1
  · exact hK.vertices_subset (K.vertices_eq ▸ Set.mem_biUnion hs hx)

end Submodule
