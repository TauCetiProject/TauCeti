/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Weighted

/-!
# Amalgamation of weighted ice quivers

A finite family of weighted ice quivers can be glued along frozen vertices. Each vertex set
embeds into a common set, whose positive integer weights restrict to the weights of each factor.
A mutable vertex of one factor must not occur in any other factor. Frozen vertices may occur in
several factors: their rational full-matrix entries add, rather than being discarded.

The mutable vertices of the amalgamation are the disjoint union of the mutable vertices of the
factors. Its full matrix is the sum of the whole factor matrices extended by zero. The resulting
matrix is integral in every mutable row and column, so `WeightedIceQuiver.ofFullMatrix` gives a
weighted ice quiver. Its extended exchange-matrix columns are precisely the corresponding
factor columns extended by zero. Neither the vertex sets nor the mutable sets need be finite.

This is the weighted quiver amalgamation of Fock and Goncharov, *Cluster X-varieties,
amalgamation, and Poisson–Lie groups*, §2.2.
-/

public section

namespace TauCeti.WeightedIceQuiver

variable {A J : Type*} {I K : A → Type*}

section Extension

variable {V L : Type*} {row : L ↪ V} (q : WeightedIceQuiver row) (e : V ↪ J)

/-- Extend the whole rational full matrix by zero along a vertex embedding. -/
noncomputable def extendFullMatrix : Matrix J J ℚ :=
  fun i j ↦ Function.extend e (fun x ↦ Function.extend e (q.fullMatrix x) 0 j) 0 i

/-- A row at an embedded vertex is the original row extended by zero. -/
theorem extendFullMatrix_apply_row (i : V) (j : J) :
    q.extendFullMatrix e (e i) j = Function.extend e (q.fullMatrix i) 0 j := by
  exact e.injective.extend_apply _ _ i

/-- Zero extension retains the entries between embedded vertices. -/
@[simp]
theorem extendFullMatrix_apply (i j : V) :
    q.extendFullMatrix e (e i) (e j) = q.fullMatrix i j := by
  rw [extendFullMatrix_apply_row, e.injective.extend_apply]

/-- A row outside the embedded vertex set vanishes. -/
theorem extendFullMatrix_apply_of_not_mem_left {i : J} (hi : i ∉ Set.range e) (j : J) :
    q.extendFullMatrix e i j = 0 := by
  exact Function.extend_apply' _ _ _ hi

/-- A column outside the embedded vertex set vanishes. -/
theorem extendFullMatrix_apply_of_not_mem_right (i : J) {j : J} (hj : j ∉ Set.range e) :
    q.extendFullMatrix e i j = 0 := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    rw [extendFullMatrix_apply_row, Function.extend_apply' _ _ _ hj]
    rfl
  · exact q.extendFullMatrix_apply_of_not_mem_left e hi j

end Extension

variable (row : ∀ a, K a ↪ I a) (e : ∀ a, I a ↪ J)
  (hd : ∀ a b, a ≠ b → ∀ k i, e a (row a k) ≠ e b i)

/-- The mutable vertices of an amalgamation, embedded in the common vertex set. The separation
hypothesis excludes every mutable vertex of one factor from the whole of every other factor. -/
def amalgamateRow : (Σ a, K a) ↪ J where
  toFun k := e k.1 (row k.1 k.2)
  inj' := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    by_cases hab : a = b
    · subst b
      have hkl : k = l := (row a).injective ((e a).injective h)
      exact congrArg (Sigma.mk a) hkl
    · exact (hd a b hab k (row b l) h).elim

@[simp]
theorem amalgamateRow_apply (a : A) (k : K a) :
    amalgamateRow row e hd ⟨a, k⟩ = e a (row a k) := (rfl)

/-- The mutable set is the union of the embedded mutable sets of the factors. -/
theorem mem_range_amalgamateRow_iff (j : J) :
    j ∈ Set.range (amalgamateRow row e hd) ↔ ∃ a k, e a (row a k) = j := by
  constructor
  · rintro ⟨⟨a, k⟩, h⟩
    exact ⟨a, k, h⟩
  · rintro ⟨a, k, h⟩
    exact ⟨⟨a, k⟩, h⟩

variable (q : ∀ a, WeightedIceQuiver (row a))

section Finite

variable [Fintype A]

include hd

private theorem sum_extendFullMatrix_apply_row (a : A) (k : K a) (j : J) :
    (∑ b, (q b).extendFullMatrix (e b)) (e a (row a k)) j =
      (q a).extendFullMatrix (e a) (e a (row a k)) j := by
  classical
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply (q b).extendFullMatrix_apply_of_not_mem_left
    rintro ⟨i, hi⟩
    exact hd a b hba.symm k i hi.symm
  · simp

private theorem sum_extendFullMatrix_apply_col (i : J) (a : A) (k : K a) :
    (∑ b, (q b).extendFullMatrix (e b)) i (e a (row a k)) =
      (q a).extendFullMatrix (e a) i (e a (row a k)) := by
  classical
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply (q b).extendFullMatrix_apply_of_not_mem_right
    rintro ⟨i, hi⟩
    exact hd a b hba.symm k i hi.symm
  · simp

variable (s : J → ℤ) (hs : ∀ j, 0 < s j)
  (hw : ∀ a i, s (e a i) = (q a).weight i)

include hs hw

private theorem isFullMatrix_sum_extendFullMatrix :
    IsFullMatrix (amalgamateRow row e hd) s (∑ a, (q a).extendFullMatrix (e a)) := by
  classical
  refine ⟨⟨fun j ↦ by exact_mod_cast hs j, ?_⟩, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hi : i ∈ Set.range (e a)
    · obtain ⟨i, rfl⟩ := hi
      by_cases hj : j ∈ Set.range (e a)
      · obtain ⟨j, rfl⟩ := hj
        rw [extendFullMatrix_apply, extendFullMatrix_apply, hw, hw]
        exact (q a).weight_mul_fullMatrix i j
      · rw [(q a).extendFullMatrix_apply_of_not_mem_right _ _ hj,
          (q a).extendFullMatrix_apply_of_not_mem_left _ hj]
        simp
    · rw [(q a).extendFullMatrix_apply_of_not_mem_left _ hi,
        (q a).extendFullMatrix_apply_of_not_mem_right _ _ hi]
      simp
  · rintro ⟨a, k⟩ j
    rw [amalgamateRow_apply, sum_extendFullMatrix_apply_row row e hd q]
    by_cases hj : j ∈ Set.range (e a)
    · obtain ⟨j, rfl⟩ := hj
      rw [extendFullMatrix_apply]
      exact (q a).exists_intCast_eq_fullMatrix_row k j
    · rw [(q a).extendFullMatrix_apply_of_not_mem_right _ _ hj]
      exact ⟨0, by simp⟩
  · rintro i ⟨a, k⟩
    rw [amalgamateRow_apply, sum_extendFullMatrix_apply_col row e hd q]
    by_cases hi : i ∈ Set.range (e a)
    · obtain ⟨i, rfl⟩ := hi
      rw [extendFullMatrix_apply]
      exact (q a).exists_intCast_eq_fullMatrix_col i k
    · rw [(q a).extendFullMatrix_apply_of_not_mem_left _ hi]
      exact ⟨0, by simp⟩

/-- Amalgamate weighted ice quivers along their embedded frozen vertices, retaining the chosen
common weights and adding the whole rational matrices. -/
noncomputable def amalgamate : WeightedIceQuiver (amalgamateRow row e hd) :=
  ofFullMatrix s (∑ a, (q a).extendFullMatrix (e a))
    (isFullMatrix_sum_extendFullMatrix row e hd q s hs hw)

/-- The common vertex weights are retained, including weights at vertices outside all factors. -/
@[simp]
theorem weight_amalgamate : (amalgamate row e hd q s hs hw).weight = s :=
  weight_ofFullMatrix _ _ _

/-- Whole full matrices add, including the rational entries between shared frozen vertices. -/
@[simp]
theorem fullMatrix_amalgamate :
    (amalgamate row e hd q s hs hw).fullMatrix = ∑ a, (q a).extendFullMatrix (e a) :=
  fullMatrix_ofFullMatrix _ _ _

/-- Each extended exchange-matrix column is the corresponding factor column extended by zero. -/
theorem amalgamate_matrix (j : J) (a : A) (k : K a) :
    (amalgamate row e hd q s hs hw).matrix j ⟨a, k⟩ =
      Function.extend (e a) (fun i ↦ (q a).matrix i k) 0 j := by
  classical
  rw [amalgamate, ofFullMatrix_matrix, amalgamateRow_apply]
  rw [sum_extendFullMatrix_apply_col row e hd q]
  by_cases hj : j ∈ Set.range (e a)
  · obtain ⟨j, rfl⟩ := hj
    rw [extendFullMatrix_apply, fullMatrix_apply_col, Rat.num_intCast,
      (e a).injective.extend_apply]
  · rw [(q a).extendFullMatrix_apply_of_not_mem_left _ hj,
      Function.extend_apply' _ _ _ hj]
    rfl

/-- Embedded factor entries in a mutable column are retained. -/
@[simp]
theorem amalgamate_matrix_apply (a : A) (i : I a) (k : K a) :
    (amalgamate row e hd q s hs hw).matrix (e a i) ⟨a, k⟩ = (q a).matrix i k := by
  rw [amalgamate_matrix, (e a).injective.extend_apply]

/-- The chosen symmetrizer on each mutable factor is retained. -/
@[simp]
theorem amalgamate_symmetrizer (a : A) (k : K a) :
    (amalgamate row e hd q s hs hw).symmetrizer ⟨a, k⟩ = (q a).symmetrizer k := by
  rw [amalgamate, ofFullMatrix_symmetrizer, amalgamateRow_apply, hw, weight_row]

end Finite

end TauCeti.WeightedIceQuiver
