/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Algebra.Module.Lattice.Subspace

/-!
# Reduction to full-dimensional lattice polytopes

Let `P` be a nonempty lattice polytope for a lattice `L` in a vector space `E`, and let
`W = vectorSpan 𝕜 P` be its direction space. The vectors of `L` in `W` form a full lattice in `W`,
and translating a lattice point of `P` to the origin turns `P` into a lattice polytope `Q` that
spans `W`. For every natural number `c` an affine embedding of `W` in `E` sends `c • Q` onto
`c • P`, lattice points to lattice points, and triangulations to triangulations, preserving
regularity and the index of every simplex. So a statement that every full-dimensional lattice
polytope has a dilate with a regular triangulation into simplices of bounded index holds for all
lattice polytopes, with the same dilation factor.

## Main statements

* `Submodule.IsLatticePolytope.isFullLattice_comap_vectorSpan`: the vectors of `L` parallel to a
  lattice polytope form a full lattice in its direction space.
* `Submodule.IsLatticePolytope.exists_affineSpan_eq_top_forall_exists_image_eq`: a full-dimensional
  lattice polytope `Q` in the direction space of `P`, whose dilates are carried onto those of `P`
  by affine embeddings.
* `Submodule.IsLatticePolytope.exists_affineSpan_eq_top_forall_exists_isLatticeTriangulation`: each
  lattice triangulation of a dilate of `Q` gives one of the same dilate of `P`, with the same
  indices, and regular when the given one is.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 and
  Theorem 4.1.
-/

public section

open Geometry
open scoped Pointwise

namespace Submodule.IsLatticePolytope

section

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P : Set E}

/-- The vectors of a lattice `L` parallel to a lattice polytope `P` form a full lattice in the
direction space of `P`. The lattice `L` need not be full. -/
theorem isFullLattice_comap_vectorSpan [CommRing 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] [L.IsLattice 𝕜] (hP : L.IsLatticePolytope 𝕜 P) :
    (L.comap ((vectorSpan 𝕜 P).subtype.restrictScalars ℤ)).IsFullLattice 𝕜 := by
  rw [isFullLattice_comap_subtype_iff]
  obtain ⟨S, hSL, rfl⟩ := isLatticePolytope_iff.1 hP
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  conv_lhs => rw [vectorSpan_def]
  refine span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨L.sub_mem (hSL hx) (hSL hy), vsub_mem_vectorSpan 𝕜 hx hy⟩

/-- A nonempty lattice polytope `P` is a full-dimensional lattice polytope `Q` in its direction
space `W`, for the lattice of the vectors of `L` in `W`: for every natural number `c` an affine
map whose linear part is the inclusion of `W`, and which sends lattice points to lattice points,
sends `c • Q` onto `c • P`. -/
theorem exists_affineSpan_eq_top_forall_exists_image_eq [Ring 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] (hP : L.IsLatticePolytope 𝕜 P) (hne : P.Nonempty) :
    ∃ Q : Set (vectorSpan 𝕜 P),
      (L.comap ((vectorSpan 𝕜 P).subtype.restrictScalars ℤ)).IsLatticePolytope 𝕜 Q ∧
      affineSpan 𝕜 Q = ⊤ ∧ ∀ c : ℕ, ∃ f : vectorSpan 𝕜 P →ᵃ[𝕜] E,
        f.linear = (vectorSpan 𝕜 P).subtype ∧ (∀ y, f y ∈ L ↔ (y : E) ∈ L) ∧
        f '' ((c : 𝕜) • Q) = (c : 𝕜) • P := by
  classical
  obtain ⟨S, hSL, rfl⟩ := isLatticePolytope_iff.1 hP
  obtain ⟨p, hp⟩ := convexHull_nonempty_iff.1 hne
  have hpP := subset_convexHull 𝕜 _ hp
  set W := vectorSpan 𝕜 (convexHull 𝕜 (S : Set E))
  -- The affine embedding `y ↦ y + q`, for a point `q`.
  let f (q : E) : W →ᵃ[𝕜] E := W.subtype.toAffineMap + AffineMap.const 𝕜 W q
  have hf (q : E) (y : W) : f q y = y + q := rfl
  have hinj : Function.Injective (f p) := fun y z h ↦ Subtype.ext (add_right_cancel h)
  have hrange : convexHull 𝕜 (S : Set E) ⊆ Set.range (f p) := fun x hx ↦
    ⟨⟨x - p, vsub_mem_vectorSpan 𝕜 hx hpP⟩, sub_add_cancel x p⟩
  have himage : f p '' (f p ⁻¹' convexHull 𝕜 (S : Set E)) = convexHull 𝕜 (S : Set E) :=
    Set.image_preimage_eq_of_subset hrange
  refine ⟨f p ⁻¹' convexHull 𝕜 (S : Set E),
    isLatticePolytope_iff.2 ⟨S.preimage (f p) hinj.injOn, fun y hy ↦ ?_, ?_⟩,
    ?_, fun c ↦ ⟨f ((c : 𝕜) • p), by ext; simp [f], fun y ↦ ?_, ?_⟩⟩
  · have hyS : f p y ∈ S := Finset.mem_preimage.1 hy
    exact (L.add_mem_iff_left (hSL hp)).1 (hf p y ▸ hSL hyS)
  · refine hinj.image_injective ?_
    rw [himage, AffineMap.image_convexHull, Finset.coe_preimage,
      Set.image_preimage_eq_of_subset ((subset_convexHull 𝕜 _).trans hrange)]
  · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty 𝕜 W W
      ⟨0, by simpa [hf] using hpP⟩]
    refine map_injective_of_injective W.injective_subtype ?_
    have hlin : (f p).linear = W.subtype := by ext; simp [f]
    rw [map_subtype_top, ← hlin, AffineMap.map_vectorSpan, himage]
  · rw [hf, Nat.cast_smul_eq_nsmul]
    exact L.add_mem_iff_left (L.nsmul_mem (hSL hp) c)
  · conv_rhs => rw [← himage]
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ ↦ by simp [hf, smul_add]

end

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
