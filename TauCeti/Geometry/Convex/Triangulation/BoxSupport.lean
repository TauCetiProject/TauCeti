/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Geometry.Convex.BoxSupport
import TauCeti.Analysis.Convex.SimplicialComplex.Basic

/-!
# Faces of maximal prime index in a lattice triangulation

Let `K` be a simplicial complex with vertices in a lattice `L`, all of whose faces have index at
most `V ≠ 0`. If two faces of index `V` lie in a common face of `K`, they have the same box support
(`Submodule.boxSupport`), since that face also has index `V`.

If `V` is prime, the box supports of the faces of index `V` are faces of `K` with a non-degenerate
box point, no face of `K` contains two of them, and the faces of index `V` are the faces that
contain one of them. So the index of all these faces can be lowered at the same time, by dilating
and subdividing the closed stars of the box supports.

## Main statements

* `Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`: the faces of `K` of maximal prime
  index `V` are the faces that contain a member of a set of faces with non-degenerate box points, no
  two of which lie in a common face.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 4.21 and
  Corollary 4.22.
-/

public section

open Geometry

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
  {K : SimplicialComplex ℝ E} {V : ℕ}

/-- **Faces of maximal prime index.** Let every face of a simplicial complex `K` with vertices in
`L` have index at most the prime number `V`. There is a set `T` of faces of `K`, each with a
non-degenerate box point, such that no face of `K` contains two members of `T`, and the faces of `K`
of index `V` are the faces that contain a member of `T`. -/
theorem exists_subset_faces_latticeIndex_eq_iff_of_prime [DecidableEq E] [L.IsLattice ℝ]
    (hK : K.vertices ⊆ L) (hV : V.Prime) (hle : ∀ s ∈ K.faces, L.latticeIndex s ≤ V) :
    ∃ T ⊆ K.faces,
      (∀ F ∈ T, ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧
        ∀ v ∈ F, ∀ n : ℤ, a v ≠ n) ∧
      (T.Pairwise fun F G ↦ F ∪ G ∉ K.faces) ∧
      ∀ s ∈ K.faces, L.latticeIndex s = V ↔ ∃ F ∈ T, F ⊆ s := by
  have hsL {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ L := fun x hx ↦
    hK (SimplicialComplex.mem_vertices_of_mem_faces hs hx)
  have hidx {s : Finset E} (hs : s ∈ K.faces) (hsV : L.latticeIndex s = V) :
      L.latticeIndex (L.boxSupport s) = V :=
    (latticeIndex_boxSupport (hsL hs) (K.indep hs) (hsV ▸ hV.ne_zero)).trans hsV
  refine ⟨L.boxSupport '' {s ∈ K.faces | L.latticeIndex s = V}, ?_, ?_, ?_, fun s hs ↦ ⟨fun h ↦
    ⟨_, ⟨s, ⟨hs, h⟩, rfl⟩, L.boxSupport_subset s⟩, ?_⟩⟩
  · rintro _ ⟨s, ⟨hs, hsV⟩, rfl⟩
    refine K.down_closed hs (L.boxSupport_subset s) (Finset.ne_empty_iff_nonempty.1 fun h ↦ ?_)
    exact hV.ne_one (hsV ▸ (boxSupport_eq_empty_iff (hsL hs) (K.indep hs)).1 h)
  · rintro _ ⟨s, ⟨hs, hsV⟩, rfl⟩
    exact exists_forall_ne_intCast_boxSupport_of_prime (hsL hs) (K.indep hs) (hsV ▸ hV)
  · rintro _ ⟨s, ⟨hs, hsV⟩, rfl⟩ _ ⟨t, ⟨ht, htV⟩, rfl⟩ hne hst
    have h := boxSupport_eq_boxSupport_of_latticeIndex_le (hsL hst) (K.indep hst)
      (L.latticeIndex_ne_zero _ (hsL hst)) Finset.subset_union_left Finset.subset_union_right
      ((hle _ hst).trans (hidx hs hsV).ge) ((hle _ hst).trans (hidx ht htV).ge)
    rw [boxSupport_boxSupport (hsL hs) (K.indep hs) (hsV ▸ hV.ne_zero),
      boxSupport_boxSupport (hsL ht) (K.indep ht) (htV ▸ hV.ne_zero)] at h
    exact hne h
  · rintro ⟨_, ⟨t, ⟨ht, htV⟩, rfl⟩, hts⟩
    exact (L.latticeIndex_eq_of_subset_of_le s (hsL hs) (K.indep hs)
      (L.latticeIndex_ne_zero s (hsL hs)) hts ((hle s hs).trans (hidx ht htV).ge)).symm.trans
      (hidx ht htV)

end Submodule
