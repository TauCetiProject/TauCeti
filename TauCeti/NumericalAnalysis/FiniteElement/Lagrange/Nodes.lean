/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Lagrange nodes on simplices

The degree-`k` Lagrange nodes have barycentric coordinates `α i / k`, where `α` is a
nonnegative integer multi-index of sum `k`. Different multi-indices give distinct nodes.
At positive degree the nodes lie in the closed simplex and commute with injective affine maps;
a node belongs to a face exactly when its coordinates outside that face vanish. These facts identify
the degrees of freedom shared by adjacent simplicial finite elements.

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

/-- The entries of a Lagrange multi-index sum to its degree. -/
@[simp]
theorem sum_eq (α : LatticeIndex d k) : ∑ i, α.val i = k :=
  Finset.Nat.mem_antidiagonalTuple.mp α.property

/-- Every entry of a Lagrange multi-index is at most its degree. -/
theorem entry_le (α : LatticeIndex d k) (i : Fin (d + 1)) : α.val i ≤ k := by
  calc
    α.val i ≤ ∑ j, α.val j := single_le_sum (fun j _ ↦ Nat.zero_le (α.val j)) (mem_univ i)
    _ = k := α.sum_eq

/-- The normalized entries are barycentric weights when the degree is positive. -/
theorem sum_div_eq_one (α : LatticeIndex d k) (hk : 0 < k) :
    ∑ i, (α.val i : ℝ) / k = 1 := by
  rw [← sum_div, ← Nat.cast_sum, α.sum_eq]
  exact div_self (Nat.cast_ne_zero.mpr hk.ne')

/-- Each normalized entry lies in the unit interval. -/
theorem div_mem_Icc (α : LatticeIndex d k) (i : Fin (d + 1)) :
    (α.val i : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (α.entry_le i)) (Nat.cast_nonneg _)⟩

/-- Extend an index to a larger vertex set by putting zero at the added vertices. -/
def extend {m : ℕ} (α : LatticeIndex m k) (e : Fin (m + 1) ↪ Fin (d + 1)) :
    LatticeIndex d k :=
  ⟨Function.extend e α.val 0, Finset.Nat.mem_antidiagonalTuple.mpr (by
    calc
      ∑ i, Function.extend e α.val 0 i = ∑ i, α.val i :=
        (Fintype.sum_of_injective e e.injective α.val (Function.extend e α.val 0)
          (fun i hi ↦ Function.extend_apply' _ _ _ hi)
          (fun i ↦ (e.injective.extend_apply _ _ i).symm)).symm
      _ = k := α.sum_eq)⟩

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

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {d k : ℕ}

/-- The Lagrange node indexed by `α`, with barycentric weights `α i / k`.
At degree zero this is the origin. -/
def node (K : Affine.Simplex ℝ V d) (k : ℕ) (α : LatticeIndex d k) : V :=
  ∑ i, ((α.val i : ℝ) / k) • K.points i

/-- The explicit weighted-sum formula for a Lagrange node. -/
theorem node_def (K : Affine.Simplex ℝ V d) (k : ℕ) (α : LatticeIndex d k) :
    K.node k α = ∑ i, ((α.val i : ℝ) / k) • K.points i := (rfl)

/-- At positive degree the node is the affine combination with normalized integer weights. -/
theorem node_eq_affineCombination (K : Affine.Simplex ℝ V d) (hk : 0 < k)
    (α : LatticeIndex d k) :
    K.node k α = univ.affineCombination ℝ K.points (fun i ↦ (α.val i : ℝ) / k) := by
  symm
  simpa [node] using univ.affineCombination_eq_linear_combination K.points
    (fun i ↦ (α.val i : ℝ) / k) (by simpa using α.sum_div_eq_one hk)

/-- Degree-zero nodes are at the origin, including for translated simplices. -/
@[simp]
theorem node_zero (K : Affine.Simplex ℝ V d) (α : LatticeIndex d 0) :
    K.node 0 α = 0 := by
  simp [node]

/-- Positive-degree nodes lie in the closed simplex. -/
theorem node_mem_closedInterior (K : Affine.Simplex ℝ V d) (hk : 0 < k)
    (α : LatticeIndex d k) : K.node k α ∈ K.closedInterior := by
  rw [K.node_eq_affineCombination hk α,
    K.affineCombination_mem_closedInterior_iff (α.sum_div_eq_one hk)]
  exact α.div_mem_Icc

/-- Lagrange nodes commute with injective affine maps at positive degree. -/
@[simp]
theorem node_map (K : Affine.Simplex ℝ V d) (hk : 0 < k) (α : LatticeIndex d k)
    (A : V →ᵃ[ℝ] W) (hA : Function.Injective A) :
    (K.map A hA).node k α = A (K.node k α) := by
  rw [(K.map A hA).node_eq_affineCombination hk α, K.node_eq_affineCombination hk α,
    univ.map_affineCombination K.points _ (α.sum_div_eq_one hk) A]
  rfl

/-- Distinct multi-indices give distinct nodes. At degree zero there is only one index. -/
theorem node_injective (K : Affine.Simplex ℝ V d) (k : ℕ) :
    Function.Injective (K.node k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · intro α β _
    apply Subtype.ext
    have hα : α.val = 0 := by
      simpa only [Finset.Nat.antidiagonalTuple_zero_right, mem_singleton] using α.property
    have hβ : β.val = 0 := by
      simpa only [Finset.Nat.antidiagonalTuple_zero_right, mem_singleton] using β.property
    exact hα.trans hβ.symm
  intro α β h
  rw [K.node_eq_affineCombination hk α, K.node_eq_affineCombination hk β] at h
  have hweights := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ K.points).mp
    K.independent _ _ (α.sum_div_eq_one hk) (β.sum_div_eq_one hk) h
  apply Subtype.ext
  funext i
  have hi := congrFun hweights i
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact Nat.cast_injective (R := ℝ) ((div_left_inj₀ hk').mp hi)

/-- Two nodes of the same degree agree exactly when their indices agree. -/
@[simp]
theorem node_eq_node_iff (K : Affine.Simplex ℝ V d)
    (α β : LatticeIndex d k) : K.node k α = K.node k β ↔ α = β :=
  (K.node_injective k).eq_iff

/-- A node lies on a face exactly when the entries at vertices outside that face vanish. -/
@[simp]
theorem node_mem_closedInterior_face_iff (K : Affine.Simplex ℝ V d) (hk : 0 < k)
    (α : LatticeIndex d k) {fs : Finset (Fin (d + 1))} {m : ℕ} (h : #fs = m + 1) :
    K.node k α ∈ (K.face h).closedInterior ↔ ∀ i ∉ fs, α.val i = 0 := by
  rw [K.node_eq_affineCombination hk α,
    K.affineCombination_mem_closedInterior_face_iff_mem_Icc h (α.sum_div_eq_one hk)]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [α.div_mem_Icc, div_eq_zero_iff, hk']

/-- A node lies on the opposite facet exactly when the corresponding entry vanishes. -/
@[simp]
theorem node_mem_closedInterior_faceOpposite_iff [NeZero d]
    (K : Affine.Simplex ℝ V d) (hk : 0 < k) (α : LatticeIndex d k) (i : Fin (d + 1)) :
    K.node k α ∈ (K.faceOpposite i).closedInterior ↔ α.val i = 0 := by
  simp [faceOpposite, K.node_mem_closedInterior_face_iff hk α]

/-- A face node is the parent node obtained by extending its multi-index by zero.
This identity also holds at degree zero, where both nodes are the origin. -/
theorem node_face (K : Affine.Simplex ℝ V d) {fs : Finset (Fin (d + 1))} {m : ℕ}
    (h : #fs = m + 1) (α : LatticeIndex m k) :
    (K.face h).node k α = K.node k (α.extend (fs.orderEmbOfFin h).toEmbedding) := by
  classical
  simp only [node_def, face_points]
  apply Fintype.sum_of_injective (fs.orderEmbOfFin h) (fs.orderEmbOfFin h).injective
  · intro i hi
    rw [α.extend_apply_of_notMem_range _ hi]
    simp
  · intro i
    have hi := α.extend_apply (fs.orderEmbOfFin h).toEmbedding i
    simpa only [RelEmbedding.coe_toEmbedding] using
      congrArg (fun a : ℕ ↦ ((a : ℝ) / k) • K.points (fs.orderEmbOfFin h i)) hi.symm

/-- The nodes on a face are exactly the parent-cell nodes lying on that face.
In particular, their positions are intrinsic to the face rather than to its containing cell. -/
theorem range_node_face (K : Affine.Simplex ℝ V d) (hk : 0 < k)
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

end Affine.Simplex
