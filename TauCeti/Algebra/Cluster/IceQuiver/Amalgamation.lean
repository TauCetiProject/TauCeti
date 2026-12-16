/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Weighted
public import TauCeti.Data.Matrix.ExtendByZero

import Mathlib.Tactic.Ring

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

Mutation at a mutable vertex commutes with amalgamation of the family with the corresponding
factor mutated (`WeightedIceQuiver.mutation_amalgamate`).

This is the weighted quiver amalgamation of Fock and Goncharov, *Cluster X-varieties,
amalgamation, and Poisson–Lie groups*, §2.2.
-/

public section

namespace TauCeti.WeightedIceQuiver

variable {A J : Type*} {I K : A → Type*}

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
  simp only [Set.mem_range, Sigma.exists, amalgamateRow_apply]

/-- A zero-extended full matrix satisfies weighted skew-symmetry for weights that agree on its
image. -/
theorem weight_mul_extendByZero {I₀ K₀ : Type*} {row₀ : K₀ ↪ I₀}
    (q₀ : WeightedIceQuiver row₀) (e₀ : I₀ ↪ J) (s : J → ℤ)
    (hw : ∀ i, s (e₀ i) = q₀.weight i) (i j : J) :
    (s i : ℚ) * q₀.fullMatrix.extendByZero e₀ e₀ i j =
      -((s j : ℚ) * q₀.fullMatrix.extendByZero e₀ e₀ j i) := by
  by_cases hi : i ∈ Set.range e₀
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range e₀
    · obtain ⟨j, rfl⟩ := hj
      rw [Matrix.extendByZero_apply, Matrix.extendByZero_apply, hw, hw]
      exact q₀.weight_mul_fullMatrix i j
    · rw [q₀.fullMatrix.extendByZero_apply_of_notMem_range_right _ _ _ hj,
        q₀.fullMatrix.extendByZero_apply_of_notMem_range_left _ _ hj]
      simp
  · rw [q₀.fullMatrix.extendByZero_apply_of_notMem_range_left _ _ hi,
      q₀.fullMatrix.extendByZero_apply_of_notMem_range_right _ _ _ hi]
    simp

variable (q : ∀ a, WeightedIceQuiver (row a))

section Finite

variable [Fintype A]

include hd

private theorem sum_extendByZero_apply_row (a : A) (k : K a) (j : J) :
    (∑ b, (q b).fullMatrix.extendByZero (e b) (e b)) (e a (row a k)) j =
      (q a).fullMatrix.extendByZero (e a) (e a) (e a (row a k)) j := by
  classical
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply (q b).fullMatrix.extendByZero_apply_of_notMem_range_left
    rintro ⟨i, hi⟩
    exact hd a b hba.symm k i hi.symm
  · simp

private theorem sum_extendByZero_apply_col (i : J) (a : A) (k : K a) :
    (∑ b, (q b).fullMatrix.extendByZero (e b) (e b)) i (e a (row a k)) =
      (q a).fullMatrix.extendByZero (e a) (e a) i (e a (row a k)) := by
  classical
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply (q b).fullMatrix.extendByZero_apply_of_notMem_range_right
    rintro ⟨i, hi⟩
    exact hd a b hba.symm k i hi.symm
  · simp

variable (s : J → ℤ) (hs : ∀ j, 0 < s j)
  (hw : ∀ a i, s (e a i) = (q a).weight i)

include hs hw

private theorem isFullMatrix_sum_extendByZero :
    IsFullMatrix (amalgamateRow row e hd) s (∑ a, (q a).fullMatrix.extendByZero (e a) (e a)) := by
  classical
  refine ⟨⟨fun j ↦ by exact_mod_cast hs j, ?_⟩, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact weight_mul_extendByZero (q a) (e a) s (hw a) i j
  · rintro ⟨a, k⟩ j
    rw [amalgamateRow_apply, sum_extendByZero_apply_row row e hd q]
    by_cases hj : j ∈ Set.range (e a)
    · obtain ⟨j, rfl⟩ := hj
      rw [Matrix.extendByZero_apply]
      exact (q a).exists_intCast_eq_fullMatrix_row k j
    · rw [(q a).fullMatrix.extendByZero_apply_of_notMem_range_right _ _ _ hj]
      exact ⟨0, by simp⟩
  · rintro i ⟨a, k⟩
    rw [amalgamateRow_apply, sum_extendByZero_apply_col row e hd q]
    by_cases hi : i ∈ Set.range (e a)
    · obtain ⟨i, rfl⟩ := hi
      rw [Matrix.extendByZero_apply]
      exact (q a).exists_intCast_eq_fullMatrix_col i k
    · rw [(q a).fullMatrix.extendByZero_apply_of_notMem_range_left _ _ hi]
      exact ⟨0, by simp⟩

/-- Amalgamate weighted ice quivers along their embedded frozen vertices, retaining the chosen
common weights and adding the whole rational matrices. -/
noncomputable def amalgamate : WeightedIceQuiver (amalgamateRow row e hd) :=
  ofFullMatrix s (∑ a, (q a).fullMatrix.extendByZero (e a) (e a))
    (isFullMatrix_sum_extendByZero row e hd q s hs hw)

/-- The common vertex weights are retained, including weights at vertices outside all factors. -/
@[simp]
theorem weight_amalgamate : (amalgamate row e hd q s hs hw).weight = s :=
  weight_ofFullMatrix _ _ _

/-- Whole full matrices add, including the rational entries between shared frozen vertices.
Use this equation explicitly; entry simplification retains the mutable row/column normal forms. -/
theorem fullMatrix_amalgamate :
    (amalgamate row e hd q s hs hw).fullMatrix = ∑ a, (q a).fullMatrix.extendByZero (e a) (e a) :=
  fullMatrix_ofFullMatrix _ _ _

/-- A mutable full-matrix row receives only its own factor's contribution. -/
theorem fullMatrix_amalgamate_apply_row (a : A) (k : K a) (j : J) :
    (amalgamate row e hd q s hs hw).fullMatrix (e a (row a k)) j =
      (q a).fullMatrix.extendByZero (e a) (e a) (e a (row a k)) j := by
  rw [fullMatrix_amalgamate]
  exact sum_extendByZero_apply_row row e hd q a k j

/-- A mutable full-matrix column receives only its own factor's contribution. -/
theorem fullMatrix_amalgamate_apply_col (i : J) (a : A) (k : K a) :
    (amalgamate row e hd q s hs hw).fullMatrix i (e a (row a k)) =
      (q a).fullMatrix.extendByZero (e a) (e a) i (e a (row a k)) := by
  rw [fullMatrix_amalgamate]
  exact sum_extendByZero_apply_col row e hd q i a k

/-- A mutable row retains the full-matrix entries at the vertices of its factor. -/
@[simp]
theorem fullMatrix_amalgamate_apply_row_image (a : A) (k : K a) (j : I a) :
    (amalgamate row e hd q s hs hw).fullMatrix (e a (row a k)) (e a j) =
      (q a).fullMatrix (row a k) j := by
  rw [fullMatrix_amalgamate_apply_row, Matrix.extendByZero_apply]

/-- A mutable column retains the full-matrix entries at the vertices of its factor. -/
@[simp]
theorem fullMatrix_amalgamate_apply_col_image (a : A) (i : I a) (k : K a) :
    (amalgamate row e hd q s hs hw).fullMatrix (e a i) (e a (row a k)) =
      ((q a).matrix i k : ℚ) := by
  rw [fullMatrix_amalgamate_apply_col, Matrix.extendByZero_apply, fullMatrix_apply_col]

/-- A mutable full-matrix row vanishes outside its own factor's vertex image. -/
@[simp]
theorem fullMatrix_amalgamate_apply_row_of_notMem_range (a : A) (k : K a) {j : J}
    (hj : j ∉ Set.range (e a)) :
    (amalgamate row e hd q s hs hw).fullMatrix (e a (row a k)) j = 0 := by
  rw [fullMatrix_amalgamate_apply_row,
    Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hj]

/-- A mutable full-matrix column vanishes outside its own factor's vertex image. -/
@[simp]
theorem fullMatrix_amalgamate_apply_col_of_notMem_range {i : J} (a : A)
    (hi : i ∉ Set.range (e a)) (k : K a) :
    (amalgamate row e hd q s hs hw).fullMatrix i (e a (row a k)) = 0 := by
  rw [fullMatrix_amalgamate_apply_col,
    Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hi]

/-- Each extended exchange-matrix column is the corresponding factor column extended by zero. -/
theorem amalgamate_matrix (j : J) (a : A) (k : K a) :
    (amalgamate row e hd q s hs hw).matrix j ⟨a, k⟩ =
      Function.extend (e a) (fun i ↦ (q a).matrix i k) 0 j := by
  classical
  rw [amalgamate, ofFullMatrix_matrix, amalgamateRow_apply]
  rw [sum_extendByZero_apply_col row e hd q, Matrix.extendByZero_apply_col]
  by_cases hj : j ∈ Set.range (e a)
  · obtain ⟨j, rfl⟩ := hj
    rw [(e a).injective.extend_apply, fullMatrix_apply_col, Rat.num_intCast,
      (e a).injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    simp only [Rat.num_zero, Pi.zero_apply]

/-- Embedded factor entries in a mutable column are retained. -/
@[simp]
theorem amalgamate_matrix_apply (a : A) (i : I a) (k : K a) :
    (amalgamate row e hd q s hs hw).matrix (e a i) ⟨a, k⟩ = (q a).matrix i k := by
  rw [amalgamate_matrix, (e a).injective.extend_apply]

/-- A mutable column vanishes outside the vertex image of its factor. -/
@[simp]
theorem amalgamate_matrix_of_notMem_range {j : J} (a : A)
    (hj : j ∉ Set.range (e a)) (k : K a) :
    (amalgamate row e hd q s hs hw).matrix j ⟨a, k⟩ = 0 := by
  rw [amalgamate_matrix, Function.extend_apply' _ _ _ hj, Pi.zero_apply]

/-- The chosen symmetrizer on each mutable factor is retained. -/
@[simp]
theorem amalgamate_symmetrizer (a : A) (k : K a) :
    (amalgamate row e hd q s hs hw).symmetrizer ⟨a, k⟩ = (q a).symmetrizer k := by
  rw [amalgamate, ofFullMatrix_symmetrizer, amalgamateRow_apply, hw, weight_row]

omit hd hs hw in
private theorem sum_update_extendByZero_apply [DecidableEq A]
    (a : A) [DecidableEq (I a)] (k : K a) (i j : J) :
    (∑ b, (Function.update q a ((q a).mutation k) b).fullMatrix.extendByZero (e b) (e b) i j) =
      (∑ b, (q b).fullMatrix.extendByZero (e b) (e b) i j) -
        (q a).fullMatrix.extendByZero (e a) (e a) i j +
        ((q a).mutation k).fullMatrix.extendByZero (e a) (e a) i j := by
  classical
  let f (b : A) := (q b).fullMatrix.extendByZero (e b) (e b) i j
  let m := ((q a).mutation k).fullMatrix.extendByZero (e a) (e a) i j
  have hup (b : A) :
      (Function.update q a ((q a).mutation k) b).fullMatrix.extendByZero (e b) (e b) i j =
        Function.update f a m b := by
    by_cases h : b = a
    · subst b
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  rw [Finset.sum_congr rfl (fun b _ ↦ hup b), Finset.sum_update_of_mem (Finset.mem_univ a),
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase
      (f := fun b ↦ (q b).fullMatrix.extendByZero (e b) (e b) i j) _ (Finset.mem_univ a)]
  dsimp only [f, m]
  ring

private theorem fullMatrix_mutation_amalgamate_apply [DecidableEq J] [DecidableEq A]
    (a : A) [DecidableEq (I a)] (k : K a) (i j : J) :
    ((amalgamate row e hd q s hs hw).mutation ⟨a, k⟩).fullMatrix i j =
      (amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs
        (fun b i ↦ by
          by_cases hb : b = a
          · subst hb; simp [hw]
          · simp [Function.update_of_ne hb, hw])).fullMatrix i j := by
  classical
  have hsum_eq := sum_update_extendByZero_apply row e q a k i j
  have hcol := sum_extendByZero_apply_col row e hd q i a k
  have hrow := sum_extendByZero_apply_row row e hd q a k j
  simp only [fullMatrix_mutation_apply, amalgamateRow_apply, fullMatrix_amalgamate,
    Matrix.sum_apply] at hcol hrow ⊢
  rw [hsum_eq, hcol, hrow]
  by_cases hi : i = e a (row a k) ∨ j = e a (row a k)
  · simp only [hi, ↓reduceIte]
    rcases hi with rfl | rfl
    · rw [hrow]
      by_cases hj : j ∈ Set.range (e a)
      · obtain ⟨j, rfl⟩ := hj
        simp only [Matrix.extendByZero_apply, fullMatrix_mutation_apply_row]
        ring
      · simp [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hj]
    · rw [hcol]
      by_cases hi' : i ∈ Set.range (e a)
      · obtain ⟨i, rfl⟩ := hi'
        simp only [Matrix.extendByZero_apply, fullMatrix_mutation_apply_col]
        ring
      · simp [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hi']
  · simp only [hi, ↓reduceIte]
    push Not at hi
    by_cases hi' : i ∈ Set.range (e a) <;> by_cases hj' : j ∈ Set.range (e a)
    · obtain ⟨i₀, rfl⟩ := hi'
      obtain ⟨j₀, rfl⟩ := hj'
      simp only [Matrix.extendByZero_apply, fullMatrix_mutation_apply_of_ne (q a) k
        (fun h ↦ hi.1 (congrArg (e a) h)) (fun h ↦ hi.2 (congrArg (e a) h))]
      ring
    · simp [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hj']
    · simp [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hi']
    · simp [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hi']

/-- Mutation at a mutable vertex of one amalgamated factor mutates only that factor and leaves
every other factor unchanged. -/
@[simp]
theorem mutation_amalgamate [DecidableEq J] [DecidableEq A] (a : A) [DecidableEq (I a)]
    (k : K a) :
    (amalgamate row e hd q s hs hw).mutation ⟨a, k⟩ =
      amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs
        (fun b i ↦ by
          by_cases hb : b = a
          · subst hb; simp [hw]
          · simp [Function.update_of_ne hb, hw]) :=
  ext_weight_fullMatrix (by simp) (by
    ext i j
    exact fullMatrix_mutation_amalgamate_apply row e hd q s hs hw a k i j)

end Finite

end TauCeti.WeightedIceQuiver
