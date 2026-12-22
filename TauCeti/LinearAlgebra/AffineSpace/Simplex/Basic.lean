/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.Data.Set.Card

/-!
# Vertex sets and faces of simplices

Every nonempty subset of the vertex set of a simplex determines a face, and the vertex set
determines the simplex up to reindexing. A facet determines the vertex opposite it, and any `n`
vertices of an `n`-simplex are the vertices of a facet; in particular, if all vertices of a facet
of one simplex are vertices of a simplex of the same dimension, they are the vertices of a facet
of the latter. These facts permit identification of common faces
of simplices even when their vertices have different orderings. The convex hull of all but one
vertex is the closed interior of the opposite face, and the centroid of a positive-dimensional
simplex lies in its interior.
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

/-- The centroid of a positive-dimensional simplex lies in its interior. -/
theorem centroid_mem_interior {𝕜 V P : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex 𝕜 P n) :
    s.centroid ∈ s.interior := by
  rw [centroid_eq_affineCombination, affineCombination_mem_interior_iff
    (Finset.sum_centroidWeights_eq_one_of_card_eq_add_one 𝕜 Finset.univ (Finset.card_fin (n + 1)))]
  intro i
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have h1 : (1 : 𝕜) < (n : 𝕜) + 1 := lt_add_of_pos_left 1 (Nat.cast_pos.mpr (NeZero.pos n))
  exact ⟨inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1⟩

/-- The vertex of a simplex opposite a facet is determined by the vertex set of that facet. -/
theorem range_faceOpposite_points_injective {k V P : Type*} [Ring k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex k P n) :
    Function.Injective fun i => Set.range (s.faceOpposite i).points := by
  intro i j h
  simp only [range_faceOpposite_points] at h
  exact Set.singleton_injective (compl_injective (s.independent.injective.image_injective h))

/-- Every set of `n` vertices of an `n`-simplex is the vertex set of a facet. -/
theorem exists_range_faceOpposite_points_eq_of_ncard_eq {k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n] (t : Simplex k P n)
    {S : Set P} (hS : S ⊆ Set.range t.points) (hc : S.ncard = n) :
    ∃ j, Set.range (t.faceOpposite j).points = S := by
  -- Over the zero ring the affine space is a single point.
  cases subsingleton_or_nontrivial k with
  | inl hk =>
    have : Subsingleton V := Module.subsingleton k V
    have : Subsingleton P := (AddTorsor.subsingleton_iff V P).1 inferInstance
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc.trans_ne (NeZero.ne n))
    exact ⟨0, Set.ext fun y => ⟨fun _ => Subsingleton.elim x y ▸ hx,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  | inr hk =>
    -- Some vertex `j` of `t` is not in `S`.
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := Set.range t.points)
      (by
        rw [hc, Set.ncard_range_of_injective t.independent.injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
        omega) ((Set.finite_range _).subset hS)
    refine ⟨j, (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm⟩
    · intro x hx
      obtain ⟨l, rfl⟩ := hS hx
      rw [range_faceOpposite_points]
      refine ⟨l, fun hl => hj ?_, rfl⟩
      rw [← Set.mem_singleton_iff.1 hl]
      exact hx
    · rw [hc, Set.ncard_range_of_injective (t.faceOpposite j).independent.injective,
        Nat.card_eq_fintype_card, Fintype.card_fin, Nat.sub_add_cancel NeZero.one_le]

/-- If every vertex of a facet of a simplex is a vertex of a second simplex of the same dimension,
that facet has the vertices of a facet of the second simplex. -/
theorem exists_range_faceOpposite_points_eq_of_subset {k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n] {s t : Simplex k P n}
    {i : Fin (n + 1)} (h : Set.range (s.faceOpposite i).points ⊆ Set.range t.points) :
    ∃ j, Set.range (t.faceOpposite j).points = Set.range (s.faceOpposite i).points := by
  -- Over the zero ring the affine space is a single point.
  cases subsingleton_or_nontrivial k with
  | inl hk =>
    have : Subsingleton V := Module.subsingleton k V
    have : Subsingleton P := (AddTorsor.subsingleton_iff V P).1 inferInstance
    exact ⟨0, Set.ext fun _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  | inr hk =>
    refine t.exists_range_faceOpposite_points_eq_of_ncard_eq h ?_
    rw [Set.ncard_range_of_injective (s.faceOpposite i).independent.injective,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.sub_add_cancel NeZero.one_le]

end Affine.Simplex
