/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Geometry.Convex.Polytope.Lattice

/-!
# Reduction to full-dimensional lattice polytopes

Let `P` be a nonempty lattice polytope for a lattice `L` in a vector space `E`, and let
`W = vectorSpan ℝ P` be its direction space. The vectors of `L` in `W` form a full lattice in `W`,
and translating a lattice point of `P` to the origin turns `P` into a lattice polytope `Q` that
spans `W`. For every natural number `c` an affine embedding of `W` in `E` sends `c • Q` onto
`c • P`, lattice points to lattice points, and triangulations to triangulations, preserving
regularity and the index of every simplex. So a statement that every full-dimensional lattice
polytope has a dilate with a regular triangulation into simplices of bounded index holds for all
lattice polytopes, with the same dilation factor.

## Main statements

* `Submodule.IsLatticePolytope.exists_affineSpan_eq_top_forall_exists_isLatticeTriangulation`: each
  lattice triangulation of a dilate of `Q` gives one of the same dilate of `P`, each of whose
  simplices has the index of a simplex of the given triangulation, and regular when the given one
  is.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 and
  Theorem 4.1.
-/

public section

open Geometry
open scoped Pointwise

namespace Submodule.IsLatticePolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}

/-- **Reduction to full-dimensional lattice polytopes.** For a lattice polytope `P` there is a
full-dimensional lattice polytope `Q` in the direction space of `P`, for the lattice of the vectors
of `L` in that space, such that for every natural number `c` each lattice triangulation `K` of
`c • Q` gives a lattice triangulation of `c • P` that is regular when `K` is, and each of whose
simplices has the index of a simplex of `K`. -/
theorem exists_affineSpan_eq_top_forall_exists_isLatticeTriangulation
    (hP : L.IsLatticePolytope ℝ P) :
    ∃ Q : Set (vectorSpan ℝ P),
      (L.comap ((vectorSpan ℝ P).subtype.restrictScalars ℤ)).IsLatticePolytope ℝ Q ∧
      affineSpan ℝ Q = ⊤ ∧ ∀ (c : ℕ) (K : SimplicialComplex ℝ (vectorSpan ℝ P)),
        (L.comap ((vectorSpan ℝ P).subtype.restrictScalars ℤ)).IsLatticeTriangulation K
          ((c : ℝ) • Q) →
        ∃ K' : SimplicialComplex ℝ E, L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
          (K.IsRegular → K'.IsRegular) ∧
          ∀ s' ∈ K'.faces, ∃ s ∈ K.faces, L.latticeIndex s' =
            (L.comap ((vectorSpan ℝ P).subtype.restrictScalars ℤ)).latticeIndex s := by
  classical
  obtain rfl | hne := P.eq_empty_or_nonempty
  · -- The direction space of the empty polytope is a point, and `K'` has no faces.
    have : Subsingleton (vectorSpan ℝ (∅ : Set E)) := by
      rw [vectorSpan_empty]
      infer_instance
    refine ⟨{0}, isLatticePolytope_iff.2 ⟨{0}, by simp, by simp⟩,
      (affineSpan_eq_top_iff_nonempty_of_subsingleton ℝ).2 (Set.singleton_nonempty 0),
      fun c K _ ↦ ⟨⊥, ⟨?_, fun x hx ↦ ?_, ?_⟩,
        fun _ ↦ SimplicialComplex.isRegular_iff.2 ⟨0, ?_⟩, ?_⟩⟩
    · simp [SimplicialComplex.faces_bot]
    · simp [SimplicialComplex.mem_vertices, SimplicialComplex.faces_bot] at hx
    · simp [SimplicialComplex.space_bot]
    · simp [SimplicialComplex.faces_bot]
    · simp [SimplicialComplex.faces_bot]
  obtain ⟨Q, hQ, hspan, h⟩ := hP.exists_affineSpan_eq_top_forall_exists_image_eq hne
  refine ⟨Q, hQ, hspan, fun c K hK ↦ ?_⟩
  obtain ⟨f, hlin, hfL, himage⟩ := h c
  have hinj : Function.Injective f :=
    f.linear_injective_iff.1 (hlin ▸ (vectorSpan ℝ P).injective_subtype)
  refine ⟨K.map f hinj.injOn fun _ _ ↦ ⟨f, Set.eqOn_refl _ _⟩,
    himage ▸ hK.map fun y hy ↦ (hfL y).2 hy, fun hreg ↦ hreg.map hinj.injOn, fun s' hs' ↦ ?_⟩
  rw [SimplicialComplex.faces_map] at hs'
  obtain ⟨s, hs, rfl⟩ := hs'
  exact ⟨s, hs, by rw [L.latticeIndex_image s hinj, hlin]⟩

end Submodule.IsLatticePolytope
