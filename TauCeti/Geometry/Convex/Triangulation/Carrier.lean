/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.Carrier
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Carriers of an A-equivalence class in a lattice triangulation

Let `K` be a simplicial complex with vertices in a lattice `L : Submodule ℤ E`. If an ordered
simplex `v` has index different from `1`, some vector `u` of `L` parallel to `v` does not lie in the
edge lattice of `v`. In each face of `K` that is A-equivalent to `v`, the box carrier of `u`
(`Finset.boxCarrier`) is then a nonempty face with a non-degenerate box point, and no face of `K`
contains two different ones of these carriers.

Non-degenerate box points are used to lower the index of the simplices that contain their carriers:
for a sufficiently divisible dilate of the triangulation, one looks for a suitable refinement,
constructed using the box points, whose simplices inside those simplices all have smaller index. As
no two of the carriers lie in a common face, this can be done for the whole class at the same time.

## Main statements

* `Submodule.exists_subset_faces_of_latticeIndex_ne_one`: in a triangulation, the simplices
  A-equivalent to a given one of index different from `1` contain members of a set of faces with
  non-degenerate box points, no two of which lie in a common face.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.3 and
  Lemma 4.25.
-/

public section

open Finset Geometry

namespace Submodule

open TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {L : Submodule ℤ E}
  {K : SimplicialComplex ℝ E} {n : ℕ}

/-- **Carriers of an A-equivalence class.** Let `K` be a simplicial complex with vertices in `L`,
and let `v` be an ordered simplex, not necessarily with vertices in `L`, whose index is not `1`.
There is a set `T` of faces of `K`, each with an affine combination in `L` that has no integer
weight, such that no face of `K` contains two members of `T`, and every face of `K` that can be
ordered to be A-equivalent to `v` contains a member of `T`. -/
theorem exists_subset_faces_of_latticeIndex_ne_one (hK : K.vertices ⊆ L) {v : Fin (n + 1) → E}
    (hv : AffineIndependent ℝ v) (hidx : L.latticeIndex (univ.image v) ≠ 1) :
    ∃ T ⊆ K.faces,
      (∀ F ∈ T, ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧
        ∀ x ∈ F, ∀ m : ℤ, a x ≠ m) ∧
      (T.Pairwise fun F G ↦ F ∪ G ∉ K.faces) ∧
      ∀ w : Fin (n + 1) → E, AEquivalent v w → univ.image w ∈ K.faces →
        ∃ F ∈ T, F ⊆ univ.image w := by
  rw [ne_eq, latticeIndex_eq_one_iff, not_le_iff_exists_mem_notMem] at hidx
  obtain ⟨u, hu, hue⟩ := hidx
  have hsL {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ L := fun x hx ↦
    hK (SimplicialComplex.mem_vertices_of_mem_faces hs hx)
  have hne {w : Fin (n + 1) → E} (hw : AEquivalent v w) (hwK : univ.image w ∈ K.faces) :
      ((univ.image w).boxCarrier u).Nonempty := by
    have hwL (i) : w i ∈ L := hsL hwK (by simp)
    have hspan : vectorSpan ℤ (Set.range w) ≤ L :=
      vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun i ↦ L.sub_mem (hwL _) (hwL _)
    rw [hw.directionLattice_eq L] at hu
    rw [← hw.symm.edgeLattice_eq hspan] at hue
    exact ne_empty_iff_nonempty.1 fun h ↦ hue <|
      (boxCarrier_eq_empty_iff_mem_edgeLattice (by simpa using hspan) (K.indep hwK)
        ((L.mem_directionLattice _).1 hu).2).1 h
  refine ⟨{F | ∃ w, AEquivalent v w ∧ univ.image w ∈ K.faces ∧ (univ.image w).boxCarrier u = F},
    ?_, ?_, ?_, fun w hw hwK ↦ ⟨_, ⟨w, hw, hwK, rfl⟩, boxCarrier_subset _ _⟩⟩
  · rintro _ ⟨w, hw, hwK, rfl⟩
    exact K.down_closed hwK (boxCarrier_subset _ _) (hne hw hwK)
  · rintro _ ⟨w, hw, hwK, rfl⟩
    exact exists_sum_smul_mem_forall_ne_intCast_boxCarrier (hsL hwK) (K.indep hwK)
      ((L.mem_directionLattice _).1 hu).1 (hne hw hwK)
  · rintro _ ⟨w, hw, -, rfl⟩ _ ⟨w', hw', -, rfl⟩ hww hF
    exact hww ((hw.symm.trans hw').boxCarrier_eq (hw.affineIndependent_iff.1 hv) (K.indep hF))

end Submodule
