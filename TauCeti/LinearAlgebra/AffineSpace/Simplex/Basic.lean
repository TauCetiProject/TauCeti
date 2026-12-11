/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Combination

/-!
# Vertex sets and faces of simplices

Every nonempty subset of the vertex set of a simplex determines a face, and the vertex set
determines the simplex up to reindexing. These facts permit identification of common faces
of simplices even when their vertices have different orderings. The convex hull of all but one
vertex is the closed interior of the opposite face.
-/

public section

open Finset

namespace Affine.Simplex

/-- Every nonempty subset of the vertices of a simplex is the vertex set of a face. -/
theorem exists_face_range_points {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] {n : ℕ} (s : Simplex k P n) {t : Set P}
    (ht : t.Nonempty) (hst : t ⊆ Set.range s.points) :
    ∃ (fs : Finset (Fin (n + 1))) (m : ℕ) (h : #fs = m + 1),
      Set.range (s.face h).points = t := by
  classical
  let fs := (Set.toFinite (s.points ⁻¹' t)).toFinset
  have hfs : (fs : Set (Fin (n + 1))) = s.points ⁻¹' t := Set.Finite.coe_toFinset _
  have himage : s.points '' (fs : Set (Fin (n + 1))) = t := by
    rw [hfs, Set.image_preimage_eq_of_subset hst]
  have hne : fs.Nonempty := by
    obtain ⟨x, hx⟩ := ht
    rw [← himage] at hx
    obtain ⟨i, hi, _⟩ := hx
    exact ⟨i, Finset.mem_coe.mp hi⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  exact ⟨fs, m, hm, (s.range_face_points hm).trans himage⟩

/-- Two simplices with the same vertex set differ only by a reindexing. -/
theorem exists_reindex_eq_of_range_points_eq {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n m : ℕ}
    (s : Simplex k P n) (t : Simplex k P m)
    (h : Set.range s.points = Set.range t.points) :
    ∃ e : Fin (n + 1) ≃ Fin (m + 1), s.reindex e = t := by
  let es := Equiv.ofInjective s.points s.independent.injective
  let et := Equiv.ofInjective t.points t.independent.injective
  let e := es.trans ((Set.equivOfEq h).trans et.symm)
  refine ⟨e, ?_⟩
  ext i
  rw [reindex_points]
  simp only [Function.comp_apply, e, Equiv.symm_trans_apply]
  rw [Equiv.apply_ofInjective_symm s.independent.injective]
  simp [et]

/-- The convex hull of the vertices other than `i`, indexed by `i.succAbove`, is the
closed interior of the face opposite vertex `i`. -/
theorem convexHull_range_comp_succAbove {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} [NeZero n] (s : Simplex 𝕜 V n) (i : Fin (n + 1)) :
    convexHull 𝕜 (Set.range (s.points ∘ i.succAbove)) = (s.faceOpposite i).closedInterior := by
  rw [← convexHull_eq_closedInterior, range_faceOpposite_points, Set.range_comp,
    Fin.range_succAbove]

end Affine.Simplex
