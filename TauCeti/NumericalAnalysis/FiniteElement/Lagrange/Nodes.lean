/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Lagrange nodes on simplices

Over a field of characteristic zero, the positive-degree Lagrange nodes have barycentric
coordinates `α i / k`, where `α` is a nonnegative integer multi-index of sum `k`; relative to a
simplex spanning the space these are the coordinates of the node in the affine basis of its
vertices (`Affine.Simplex.coord_affineBasis_node`). The nodes of degree one are the vertices
(`Affine.Simplex.range_node_one`). Of two distinct multi-indices of the same
degree, each has an entry smaller than the corresponding entry of the other
(`TauCeti.LatticeIndex.exists_lt_of_ne`). Different
multi-indices give distinct nodes, and at positive degree the nodes commute with injective affine
maps. Over an ordered field, positive-degree nodes lie in the closed simplex and belong to a face
exactly when their coordinates outside that face vanish. These facts identify the degrees of
freedom shared by adjacent simplicial finite elements.

The definition uses a vector space as ambient space: at degree zero the sole node is the
origin, so affine transport and containment are asserted only for positive degree.
No norm or full-dimensionality assumption is needed.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Proposition 7.12 and Lemma 7.13.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  third edition, Section 3.1 and (3.4.4).
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-- The integer barycentric multi-indices for the degree-`k` nodes of a `d`-simplex. -/
abbrev LatticeIndex (d k : ℕ) :=
  {α : Fin (d + 1) → ℕ // α ∈ Finset.Nat.antidiagonalTuple (d + 1) k}

namespace LatticeIndex

variable {d k : ℕ}

/-- The number of degree-`k` multi-indices for a `d`-simplex. -/
theorem card (d k : ℕ) : Fintype.card (LatticeIndex d k) = (k + d).choose d := by
  classical
  let e : LatticeIndex d k ≃ ↥((univ : Finset (Fin (d + 1))).finsuppAntidiag k) :=
    Finsupp.equivFunOnFinite.symm.subtypeEquiv fun α ↦ by
      simp [Finset.Nat.mem_antidiagonalTuple]
  rw [Fintype.card_congr e, Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose,
    card_univ, Fintype.card_fin]
  have h : d + 1 + k - 1 = k + d := by omega
  rw [h, Nat.choose_symm_add]

/-- There is a multi-index of every degree. -/
instance : Nonempty (LatticeIndex d k) :=
  Fintype.card_pos_iff.mp (by rw [card]; exact Nat.choose_pos (Nat.le_add_left d k))

/-- There is only one degree-zero multi-index. -/
instance : Subsingleton (LatticeIndex d 0) := by
  -- Expose the subtype as a finset coerced to a type so that the singleton identity
  -- for the antidiagonal tuple and the finset cardinality criterion apply directly.
  change Subsingleton (Finset.Nat.antidiagonalTuple (d + 1) 0 : Type)
  rw [Finset.Nat.antidiagonalTuple_zero_right]
  exact Finset.card_le_one_iff_subsingleton_coe.mp (by simp)

/-- The entries of a Lagrange multi-index sum to its degree. -/
@[simp]
theorem sum_eq (α : LatticeIndex d k) : ∑ i, α.val i = k :=
  Finset.Nat.mem_antidiagonalTuple.mp α.property

/-- Every entry of a Lagrange multi-index is at most its degree. -/
theorem entry_le (α : LatticeIndex d k) (i : Fin (d + 1)) : α.val i ≤ k := by
  calc
    α.val i ≤ ∑ j, α.val j := single_le_sum (fun j _ ↦ Nat.zero_le (α.val j)) (mem_univ i)
    _ = k := α.sum_eq

/-- Of two distinct multi-indices of the same degree, the first has an entry smaller than the
corresponding entry of the second. -/
theorem exists_lt_of_ne {α β : LatticeIndex d k} (h : α ≠ β) : ∃ i, α.val i < β.val i := by
  by_contra! hle
  refine h (Subtype.ext (funext fun i ↦ ?_))
  have heq := (sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp (β.sum_eq.trans α.sum_eq.symm)
  exact (heq i (mem_univ i)).symm

/-- The normalized entries are barycentric weights when the degree is positive. -/
theorem sum_div_eq_one {R : Type*} [Field R] [CharZero R] (α : LatticeIndex d k) (hk : 0 < k) :
    ∑ i, (α.val i : R) / k = 1 := by
  rw [← sum_div, ← Nat.cast_sum, α.sum_eq]
  exact div_self (Nat.cast_ne_zero.mpr hk.ne')

/-- Each normalized entry lies in the unit interval. -/
theorem div_mem_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (α : LatticeIndex d k) (i : Fin (d + 1)) :
    (α.val i : R) / k ∈ Set.Icc (0 : R) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (α.entry_le i)) (Nat.cast_nonneg _)⟩

/-- Extend an index to a larger vertex set by putting zero at the added vertices. -/
def extend {m : ℕ} (α : LatticeIndex m k) (e : Fin (m + 1) ↪ Fin (d + 1)) :
    LatticeIndex d k :=
  ⟨Function.extend e α.val 0, Finset.Nat.mem_antidiagonalTuple.mpr
    ((Finset.sum_extend_zero_of_injective α.val e.injective fun _ ↦ mem_univ _).trans α.sum_eq)⟩

/-- Extension retains the original entries. -/
@[simp]
theorem extend_apply {m : ℕ} (α : LatticeIndex m k) (e : Fin (m + 1) ↪ Fin (d + 1))
    (i : Fin (m + 1)) : (α.extend e).val (e i) = α.val i :=
  e.injective.extend_apply _ _ i

/-- Entries outside the image of the vertex embedding are zero. -/
@[simp]
theorem extend_apply_of_notMem_range {m : ℕ} (α : LatticeIndex m k)
    (e : Fin (m + 1) ↪ Fin (d + 1)) {i : Fin (d + 1)} (hi : i ∉ Set.range e) :
    (α.extend e).val i = 0 :=
  Function.extend_apply' _ _ _ hi

/-- Restrict an index supported on a given set of vertices to that set. -/
def restrict {m : ℕ} (α : LatticeIndex d k) (e : Fin (m + 1) ↪ Fin (d + 1))
    (hα : ∀ i ∉ Set.range e, α.val i = 0) : LatticeIndex m k :=
  ⟨α.val ∘ e, Finset.Nat.mem_antidiagonalTuple.mpr (by
    calc
      ∑ i, α.val (e i) = ∑ i, α.val i :=
        Fintype.sum_of_injective e e.injective _ _ hα (fun _ ↦ rfl)
      _ = k := α.sum_eq)⟩

/-- Restriction reads off the entries at the selected vertices. -/
@[simp]
theorem restrict_apply {m : ℕ} (α : LatticeIndex d k) (e : Fin (m + 1) ↪ Fin (d + 1))
    (hα : ∀ i ∉ Set.range e, α.val i = 0) (i : Fin (m + 1)) :
    (α.restrict e hα).val i = α.val (e i) := (rfl)

/-- Restricting an extended index recovers the original index. -/
@[simp]
theorem restrict_extend {m : ℕ} (α : LatticeIndex m k) (e : Fin (m + 1) ↪ Fin (d + 1))
    (hα : ∀ i ∉ Set.range e, (α.extend e).val i = 0) :
    (α.extend e).restrict e hα = α := by
  ext i
  simp

/-- An index supported on selected vertices is recovered by restriction and extension. -/
@[simp]
theorem extend_restrict {m : ℕ} (α : LatticeIndex d k) (e : Fin (m + 1) ↪ Fin (d + 1))
    (hα : ∀ i ∉ Set.range e, α.val i = 0) : (α.restrict e hα).extend e = α := by
  ext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    simp
  · simp [extend_apply_of_notMem_range _ _ hi, hα i hi]

end LatticeIndex

end TauCeti

namespace Affine.Simplex

open TauCeti

variable {R V W : Type*} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {d k : ℕ}

/-- The Lagrange node indexed by `α`, with weighted-sum coefficients `α i / k`,
which are barycentric weights at positive degree in characteristic zero.
At degree zero this is the origin. -/
def node (K : Affine.Simplex R V d) (k : ℕ) (α : LatticeIndex d k) : V :=
  ∑ i, ((α.val i : R) / k) • K.points i

/-- The explicit weighted-sum formula for a Lagrange node. -/
theorem node_def (K : Affine.Simplex R V d) (k : ℕ) (α : LatticeIndex d k) :
    K.node k α = ∑ i, ((α.val i : R) / k) • K.points i := (rfl)

/-- At positive degree the node is the affine combination with normalized integer weights. -/
theorem node_eq_affineCombination [CharZero R] (K : Affine.Simplex R V d) (hk : 0 < k)
    (α : LatticeIndex d k) :
    K.node k α = univ.affineCombination R K.points (fun i ↦ (α.val i : R) / k) := by
  symm
  simpa [node] using univ.affineCombination_eq_linear_combination K.points
    (fun i ↦ (α.val i : R) / k) (by simpa using α.sum_div_eq_one (R := R) hk)

/-- Degree-zero nodes are at the origin, including for translated simplices. -/
@[simp]
theorem node_zero (K : Affine.Simplex R V d) (α : LatticeIndex d 0) :
    K.node 0 α = 0 := by
  simp [node]

/-- The nodes of degree one are the vertices. -/
@[simp]
theorem range_node_one (K : Affine.Simplex R V d) :
    Set.range (K.node 1) = Set.range K.points := by
  apply Set.Subset.antisymm
  · rintro _ ⟨α, rfl⟩
    -- A multi-index of degree one has a single nonzero entry, equal to one.
    obtain ⟨i, hi⟩ : ∃ i, α.val i ≠ 0 := by
      by_contra! h
      simpa [h] using α.sum_eq
    have hsum := (add_sum_erase univ α.val (mem_univ i)).trans α.sum_eq
    have hj : ∀ j ∈ univ.erase i, α.val j = 0 := sum_eq_zero_iff.1 (by omega)
    have hi1 : α.val i = 1 := by rwa [sum_eq_zero hj, add_zero] at hsum
    refine ⟨i, ?_⟩
    rw [node_def, sum_eq_single i (fun j _ h ↦ by simp [hj j (mem_erase.2 ⟨h, mem_univ j⟩)])
      (by simp), hi1]
    simp
  · rintro _ ⟨i, rfl⟩
    refine ⟨⟨Pi.single i 1, Finset.Nat.mem_antidiagonalTuple.2 (by simp)⟩, ?_⟩
    simp [node_def, Pi.single_apply, ite_smul]

/-- Positive-degree nodes lie in the closed simplex. -/
theorem node_mem_closedInterior [LinearOrder R] [IsStrictOrderedRing R]
    (K : Affine.Simplex R V d) (hk : 0 < k)
    (α : LatticeIndex d k) : K.node k α ∈ K.closedInterior := by
  rw [K.node_eq_affineCombination hk α,
    K.affineCombination_mem_closedInterior_iff (α.sum_div_eq_one (R := R) hk)]
  exact α.div_mem_Icc (R := R)

/-- At positive degree, the barycentric coordinates of the node indexed by `α` relative to a
spanning simplex are `α i / k`. -/
@[simp]
theorem coord_affineBasis_node [CharZero R] (K : Affine.Simplex R V d)
    (hK : affineSpan R (Set.range K.points) = ⊤) (hk : 0 < k) (α : LatticeIndex d k)
    (i : Fin (d + 1)) : (K.affineBasis hK).coord i (K.node k α) = (α.val i : R) / k := by
  rw [K.node_eq_affineCombination hk α,
    K.coord_affineBasis_affineCombination hK (α.sum_div_eq_one (R := R) hk)]

/-- Lagrange nodes commute with injective affine maps at positive degree. -/
@[simp]
theorem node_map [CharZero R] (K : Affine.Simplex R V d) (hk : 0 < k) (α : LatticeIndex d k)
    (A : V →ᵃ[R] W) (hA : Function.Injective A) :
    (K.map A hA).node k α = A (K.node k α) := by
  rw [(K.map A hA).node_eq_affineCombination hk α, K.node_eq_affineCombination hk α,
    univ.map_affineCombination K.points _ (α.sum_div_eq_one (R := R) hk) A, map_points]

/-- Distinct multi-indices give distinct nodes. At degree zero there is only one index. -/
theorem node_injective [CharZero R] (K : Affine.Simplex R V d) (k : ℕ) :
    Function.Injective (K.node k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact fun α β _ ↦ Subsingleton.elim α β
  intro α β h
  rw [K.node_eq_affineCombination hk α, K.node_eq_affineCombination hk β] at h
  have hweights := (affineIndependent_iff_eq_of_fintype_affineCombination_eq R K.points).mp
    K.independent _ _ (α.sum_div_eq_one (R := R) hk) (β.sum_div_eq_one (R := R) hk) h
  apply Subtype.ext
  funext i
  have hi := congrFun hweights i
  have hk' : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact Nat.cast_injective (R := R) ((div_left_inj₀ hk').mp hi)

/-- Two nodes of the same degree agree exactly when their indices agree. -/
@[simp]
theorem node_inj [CharZero R] (K : Affine.Simplex R V d)
    (α β : LatticeIndex d k) : K.node k α = K.node k β ↔ α = β :=
  (K.node_injective k).eq_iff

/-- A positive-degree node lies on a face exactly when entries outside that face vanish. -/
@[simp]
theorem node_mem_closedInterior_face_iff [LinearOrder R] [IsStrictOrderedRing R]
    (K : Affine.Simplex R V d) (hk : 0 < k)
    (α : LatticeIndex d k) {fs : Finset (Fin (d + 1))} {m : ℕ} (h : #fs = m + 1) :
    K.node k α ∈ (K.face h).closedInterior ↔ ∀ i ∉ fs, α.val i = 0 := by
  rw [K.node_eq_affineCombination hk α,
    K.affineCombination_mem_closedInterior_face_iff_mem_Icc h (α.sum_div_eq_one (R := R) hk)]
  have hk' : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [α.div_mem_Icc (R := R), div_eq_zero_iff, hk']

/-- A positive-degree node lies on the opposite facet exactly when the corresponding entry
vanishes. -/
@[simp]
theorem node_mem_closedInterior_faceOpposite_iff [LinearOrder R] [IsStrictOrderedRing R]
    [NeZero d] (K : Affine.Simplex R V d) (hk : 0 < k) (α : LatticeIndex d k) (i : Fin (d + 1)) :
    K.node k α ∈ (K.faceOpposite i).closedInterior ↔ α.val i = 0 := by
  simp [faceOpposite, K.node_mem_closedInterior_face_iff hk α]

/-- A face node is the parent node obtained by extending its multi-index by zero.
This identity also holds at degree zero, where both nodes are the origin. -/
theorem node_face (K : Affine.Simplex R V d) {fs : Finset (Fin (d + 1))} {m : ℕ}
    (h : #fs = m + 1) (α : LatticeIndex m k) :
    (K.face h).node k α = K.node k (α.extend (fs.orderEmbOfFin h).toEmbedding) := by
  classical
  simp only [node_def, face_points]
  apply Fintype.sum_of_injective (fs.orderEmbOfFin h) (fs.orderEmbOfFin h).injective
  · intro i hi
    rw [α.extend_apply_of_notMem_range _ hi]
    simp
  · intro i
    congr 3
    exact (α.extend_apply (fs.orderEmbOfFin h).toEmbedding i).symm

/-- Reindexing the vertices transports the node by the same permutation of its index. -/
theorem node_reindex (K : Affine.Simplex R V d) {m : ℕ} (e : Fin (d + 1) ≃ Fin (m + 1))
    (α : LatticeIndex d k) : (K.reindex e).node k (α.extend e.toEmbedding) = K.node k α := by
  simp only [node_def, reindex_points]
  rw [← e.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  apply sum_congr rfl
  intro i _
  congr 3
  exact α.extend_apply e.toEmbedding i

/-- The set of nodes is independent of vertex ordering, including at degree zero. -/
@[simp]
theorem range_node_reindex (K : Affine.Simplex R V d) {m : ℕ}
    (e : Fin (d + 1) ≃ Fin (m + 1)) : Set.range ((K.reindex e).node k) = Set.range (K.node k) := by
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α.extend e.symm.toEmbedding, by
      simpa only [reindex_reindex_symm] using (K.reindex e).node_reindex e.symm α⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α.extend e.toEmbedding, K.node_reindex e α⟩

/-- At positive degree, the nodes on a face are exactly the parent-cell nodes lying on that face.
In particular, their positions are intrinsic to the face rather than to its containing cell. -/
theorem range_node_face [LinearOrder R] [IsStrictOrderedRing R]
    (K : Affine.Simplex R V d) (hk : 0 < k)
    {fs : Finset (Fin (d + 1))} {m : ℕ} (h : #fs = m + 1) :
    Set.range ((K.face h).node k) = Set.range (K.node k) ∩ (K.face h).closedInterior := by
  classical
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨⟨α.extend (fs.orderEmbOfFin h).toEmbedding, (K.node_face h α).symm⟩,
      (K.face h).node_mem_closedInterior hk α⟩
  · rintro ⟨⟨α, rfl⟩, hx⟩
    have hα := (K.node_mem_closedInterior_face_iff hk α h).mp hx
    have hsupp : ∀ i ∉ Set.range (fs.orderEmbOfFin h).toEmbedding, α.val i = 0 := by
      simpa only [RelEmbedding.coe_toEmbedding, range_orderEmbOfFin, mem_coe] using hα
    refine ⟨α.restrict (fs.orderEmbOfFin h).toEmbedding hsupp, ?_⟩
    rw [K.node_face, LatticeIndex.extend_restrict]

/-- Simplices with the same vertices have the same nodes, even when their vertices are ordered
differently. -/
theorem range_node_eq_of_range_points_eq (K : Affine.Simplex R V d) {m : ℕ}
    (L : Affine.Simplex R V m) (h : Set.range K.points = Set.range L.points) :
    Set.range (K.node k) = Set.range (L.node k) := by
  obtain ⟨e, rfl⟩ := K.exists_reindex_eq_of_range_points_eq L h
  exact (K.range_node_reindex e).symm

/-- For positive degree, the nodes on the convex hull of a common subset of vertices
depend only on that subset, not on the containing simplex. -/
theorem range_node_inter_convexHull_eq [LinearOrder R] [IsStrictOrderedRing R]
    (K : Affine.Simplex R V d) {m : ℕ} (L : Affine.Simplex R V m)
    (hk : 0 < k) {t : Set V} (hK : t ⊆ Set.range K.points) (hL : t ⊆ Set.range L.points) :
    Set.range (K.node k) ∩ convexHull R t = Set.range (L.node k) ∩ convexHull R t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  obtain ⟨fs, n, hn, hfs⟩ := K.exists_face_range_points ht hK
  obtain ⟨gs, l, hl, hgs⟩ := L.exists_face_range_points ht hL
  have hface := (K.face hn).range_node_eq_of_range_points_eq (k := k) (L.face hl)
    (hfs.trans hgs.symm)
  rw [K.range_node_face hk hn, L.range_node_face hk hl] at hface
  simpa only [← convexHull_eq_closedInterior, hfs, hgs] using hface

end Affine.Simplex
