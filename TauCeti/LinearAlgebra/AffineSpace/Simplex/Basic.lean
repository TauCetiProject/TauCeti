/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Combination

/-!
# Vertex sets and faces of simplices

Every nonempty subset of the vertex set of a simplex determines a face, and the vertex set
determines the simplex up to reindexing. A facet determines the vertex opposite it, and any `n`
vertices of an `n`-simplex are the vertices of a facet; in particular, if all vertices of a facet
of one simplex are vertices of a simplex of the same dimension, they are the vertices of a facet
of the latter. These facts permit identification of common faces
of simplices even when their vertices have different orderings. The convex hull of all but one
vertex is the closed interior of the opposite face. The centroid of a simplex lies in the closed
simplex, and in its interior if the dimension is positive.

A closed simplex lies in another one iff its vertices do
(`Affine.Simplex.closedInterior_subset_iff_forall_points_mem`), and nested simplices of the same
dimension are parallel (`Affine.Simplex.vectorSpan_range_points_eq_of_closedInterior_subset`). If
the smaller simplex does not lie in a facet of the larger one, then each of its points in that facet
lies in one of its facets contained there, or in two different ones of its facets
(`Affine.Simplex.exists_mem_closedInterior_faceOpposite_of_subset`). Hence it lies in the facet as
soon as one of its interior points does
(`Affine.Simplex.closedInterior_subset_faceOpposite_of_mem_interior`), for instance its centroid
(`Affine.Simplex.closedInterior_subset_faceOpposite_of_centroid_mem`).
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

/-- The centroid of a simplex lies in the closed simplex. -/
theorem centroid_mem_closedInterior {𝕜 V P : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] {n : ℕ}
    (s : Simplex 𝕜 P n) : s.centroid ∈ s.closedInterior := by
  rw [centroid_eq_affineCombination, affineCombination_mem_closedInterior_iff
    (Finset.sum_centroidWeights_eq_one_of_card_eq_add_one 𝕜 Finset.univ (Finset.card_fin (n + 1)))]
  intro i
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg)⟩

/-- The centroid of a facet of a simplex lies in the closed facet. -/
theorem faceOppositeCentroid_mem_closedInterior_faceOpposite {𝕜 V P : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] {n : ℕ}
    [NeZero n] (s : Simplex 𝕜 P n) (i : Fin (n + 1)) :
    s.faceOppositeCentroid i ∈ (s.faceOpposite i).closedInterior :=
  (s.faceOpposite i).centroid_mem_closedInterior

/-- If the vertices of `s` are affine combinations of those of `t` with nonnegative weights `W i`,
then the affine combination of the vertices of `s` with nonnegative weights `w` is the one of the
vertices of `t` with the averaged weights, which are nonnegative and have sum `1`. -/
private theorem affineCombination_points_eq_of_forall {k V P : Type*} [Ring k] [PartialOrder k]
    [IsOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {m n : ℕ}
    {s : Simplex k P m} {t : Simplex k P n} {W : Fin (m + 1) → Fin (n + 1) → k}
    (hW1 : ∀ i, ∑ j, W i j = 1) (hW : ∀ i j, 0 ≤ W i j)
    (hWs : ∀ i, univ.affineCombination k t.points (W i) = s.points i) {w : Fin (m + 1) → k}
    (hw1 : ∑ i, w i = 1) (hw : ∀ i, 0 ≤ w i) :
    ∑ j, ∑ i, w i * W i j = 1 ∧ (∀ j, 0 ≤ ∑ i, w i * W i j) ∧
      univ.affineCombination k s.points w =
        univ.affineCombination k t.points fun j ↦ ∑ i, w i * W i j := by
  refine ⟨?_, fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hW i j), ?_⟩
  · rw [sum_comm]
    simp only [← mul_sum, hW1, mul_one, hw1]
  · rw [← univ.affineCombination_affineCombination]
    simp only [hWs]

/-- A closed simplex lies in a second one iff its vertices do. -/
theorem closedInterior_subset_iff_forall_points_mem {k V P : Type*} [Ring k] [PartialOrder k]
    [IsOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {m n : ℕ}
    {s : Simplex k P m} {t : Simplex k P n} :
    s.closedInterior ⊆ t.closedInterior ↔ ∀ i, s.points i ∈ t.closedInterior := by
  refine ⟨fun h i ↦ h (s.point_mem_closedInterior i), fun h x hx ↦ ?_⟩
  choose W hW1 hW hWs using h
  obtain ⟨w, hw1, hw, rfl⟩ := hx
  -- The weights of `x` with respect to `t` are the averages of those of the vertices of `s`.
  obtain ⟨hsum, h0, hcomb⟩ :=
    affineCombination_points_eq_of_forall hW1 (fun i j ↦ (hW i j).1) hWs hw1 fun i ↦ (hw i).1
  refine ⟨fun j ↦ ∑ i, w i * W i j, hsum,
    fun j ↦ ⟨h0 j, (single_le_sum (fun l _ ↦ h0 l) (mem_univ j)).trans_eq hsum⟩, hcomb.symm⟩

/-- An affine combination of the vertices of a simplex with nonnegative weights lies in a closed
facet iff the weight of the opposite vertex vanishes. -/
theorem affineCombination_mem_closedInterior_faceOpposite_iff {k V P : Type*} [Ring k]
    [PartialOrder k] [IsOrderedAddMonoid k] [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ}
    [NeZero n] (s : Simplex k P n) {w : Fin (n + 1) → k} (hw1 : ∑ i, w i = 1) (hw : ∀ i, 0 ≤ w i)
    (i : Fin (n + 1)) :
    univ.affineCombination k s.points w ∈ (s.faceOpposite i).closedInterior ↔ w i = 0 := by
  rw [faceOpposite, s.affineCombination_mem_closedInterior_face_iff_nonneg _ hw1]
  simp [hw]

/-- **Facets of nested simplices.** Let the closed simplex `s` lie in the closed simplex `t`, but
not in the facet of `t` opposite `a`. Then a point of `s` on this facet lies in a facet of `s` that
is contained in the facet of `t`, or in two different facets of `s`. -/
theorem exists_mem_closedInterior_faceOpposite_of_subset {k V P : Type*} [Ring k] [PartialOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {m n : ℕ} [NeZero m]
    [NeZero n] {s : Simplex k P m} {t : Simplex k P n} {a : Fin (n + 1)} {x : P}
    (h : s.closedInterior ⊆ t.closedInterior)
    (hs : ¬ s.closedInterior ⊆ (t.faceOpposite a).closedInterior) (hxs : x ∈ s.closedInterior)
    (hx : x ∈ (t.faceOpposite a).closedInterior) :
    (∃ b, (s.faceOpposite b).closedInterior ⊆ (t.faceOpposite a).closedInterior ∧
        x ∈ (s.faceOpposite b).closedInterior) ∨
      ∃ b c, b ≠ c ∧ x ∈ (s.faceOpposite b).closedInterior ∧
        x ∈ (s.faceOpposite c).closedInterior := by
  choose W hW1 hW hWs using fun i ↦ h (s.point_mem_closedInterior i)
  obtain ⟨w, hw1, hw, rfl⟩ := hxs
  obtain ⟨hsum, h0, hcomb⟩ :=
    affineCombination_points_eq_of_forall hW1 (fun i j ↦ (hW i j).1) hWs hw1 fun i ↦ (hw i).1
  -- At `x` the weights of the vertices of `s` off the facet of `t` vanish.
  have hzero (i : Fin (m + 1)) (hi : W i a ≠ 0) :
      univ.affineCombination k s.points w ∈ (s.faceOpposite i).closedInterior := by
    rw [hcomb, t.affineCombination_mem_closedInterior_faceOpposite_iff hsum h0,
      sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hW i a).1] at hx
    rw [s.affineCombination_mem_closedInterior_faceOpposite_iff hw1 fun i ↦ (hw i).1]
    by_contra hwi
    exact (mul_pos ((hw i).1.lt_of_ne' hwi) ((hW i a).1.lt_of_ne' hi)).ne' (hx i (mem_univ i))
  have hmem (i : Fin (m + 1)) : s.points i ∈ (t.faceOpposite a).closedInterior ↔ W i a = 0 := by
    rw [← hWs i,
      t.affineCombination_mem_closedInterior_faceOpposite_iff (hW1 i) fun j ↦ (hW i j).1]
  simp only [closedInterior_subset_iff_forall_points_mem, hmem, not_forall] at hs
  obtain ⟨b, hb⟩ := hs
  by_cases hc : ∃ c, b ≠ c ∧ W c a ≠ 0
  · obtain ⟨c, hbc, hc⟩ := hc
    exact .inr ⟨b, c, hbc, hzero b hb, hzero c hc⟩
  · push Not at hc
    refine .inl ⟨b, closedInterior_subset_iff_forall_points_mem.2 fun i ↦ ?_, hzero b hb⟩
    obtain ⟨l, hl, hli⟩ := (s.range_faceOpposite_points b).subset (Set.mem_range_self i)
    exact hli ▸ (hmem l).2 (hc l (Ne.symm hl))

/-- If a closed simplex `s` lies in the closed simplex `t` and an interior point of `s` lies in a
closed facet of `t`, then so does all of `s`. The dimensions may differ. -/
theorem closedInterior_subset_faceOpposite_of_mem_interior {k V P : Type*} [Ring k]
    [PartialOrder k] [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    {m n : ℕ} [NeZero n] {s : Simplex k P m} {t : Simplex k P n} {a : Fin (n + 1)} {x : P}
    (h : s.closedInterior ⊆ t.closedInterior) (hxs : x ∈ s.interior)
    (hx : x ∈ (t.faceOpposite a).closedInterior) :
    s.closedInterior ⊆ (t.faceOpposite a).closedInterior := by
  rcases eq_zero_or_neZero m with rfl | _
  · simp at hxs
  · -- Otherwise the interior point `x` would lie in a facet of `s`.
    by_contra hst
    obtain ⟨b, hb⟩ : ∃ b, x ∈ (s.faceOpposite b).closedInterior := by
      rcases exists_mem_closedInterior_faceOpposite_of_subset h hst
        (s.interior_subset_closedInterior hxs) hx with ⟨b, -, hb⟩ | ⟨b, -, -, hb, -⟩
      exacts [⟨b, hb⟩, ⟨b, hb⟩]
    exact Set.disjoint_left.1 (s.disjoint_interior_closedInterior_faceOpposite b) hxs hb

/-- If a closed simplex `s` lies in the closed simplex `t` and the centroid of `s` lies in a closed
facet of `t`, then so does all of `s`. The dimensions may differ; in particular `s` may be a facet
of a simplex contained in `t`. -/
theorem closedInterior_subset_faceOpposite_of_centroid_mem {𝕜 V P : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]
    {m n : ℕ} [NeZero n] {s : Simplex 𝕜 P m} {t : Simplex 𝕜 P n} {a : Fin (n + 1)}
    (h : s.closedInterior ⊆ t.closedInterior)
    (hs : s.centroid ∈ (t.faceOpposite a).closedInterior) :
    s.closedInterior ⊆ (t.faceOpposite a).closedInterior := by
  rcases eq_zero_or_neZero m with rfl | _
  · have hc := s.centroid_mem_closedInterior
    rw [closedInterior_eq_singleton, Set.mem_singleton_iff] at hc
    rwa [closedInterior_eq_singleton, Set.singleton_subset_iff, ← hc]
  · exact closedInterior_subset_faceOpposite_of_mem_interior h s.centroid_mem_interior hs

/-- Nested simplices of the same dimension are parallel: their vertices span the same direction. -/
theorem vectorSpan_range_points_eq_of_closedInterior_subset {𝕜 V P : Type*} [DivisionRing 𝕜]
    [PartialOrder 𝕜] [ZeroLEOneClass 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] {n : ℕ}
    {s t : Simplex 𝕜 P n} (h : s.closedInterior ⊆ t.closedInterior) :
    vectorSpan 𝕜 (Set.range s.points) = vectorSpan 𝕜 (Set.range t.points) := by
  have := finite_vectorSpan_of_finite 𝕜 (Set.finite_range t.points)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.2 (Set.range_subset_iff.2 fun j ↦
      closedInterior_subset_affineSpan (h (s.point_mem_closedInterior j))))
  · rw [s.independent.finrank_vectorSpan (Fintype.card_fin _),
      t.independent.finrank_vectorSpan (Fintype.card_fin _)]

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
