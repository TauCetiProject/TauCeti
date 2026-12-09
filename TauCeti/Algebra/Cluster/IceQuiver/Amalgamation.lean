/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Weighted
public import TauCeti.Data.Matrix.ExtendByZero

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
factor columns extended by zero, and mutation at a mutable vertex of one factor commutes with
amalgamation. Neither the vertex sets nor the mutable sets need be finite.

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

private theorem sum_erase_fullMatrix_extendByZero_row [DecidableEq A]
    (a : A) (k : K a) (v : J) :
    (∑ b ∈ Finset.univ.erase a, (q b).fullMatrix.extendByZero (e b) (e b))
      (e a (row a k)) v = 0 := by
  classical
  simp only [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun b hb ↦
    (q b).fullMatrix.extendByZero_apply_of_notMem_range_left (e b) (e b) ?_ v
  rintro ⟨u, hu⟩
  exact hd a b (Finset.ne_of_mem_erase hb).symm k u hu.symm

private theorem sum_erase_fullMatrix_extendByZero_col [DecidableEq A]
    (a : A) (u : J) (k : K a) :
    (∑ b ∈ Finset.univ.erase a, (q b).fullMatrix.extendByZero (e b) (e b))
      u (e a (row a k)) = 0 := by
  classical
  simp only [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun b hb ↦
    (q b).fullMatrix.extendByZero_apply_of_notMem_range_right (e b) (e b) u ?_
  rintro ⟨v, hv⟩
  exact hd a b (Finset.ne_of_mem_erase hb).symm k v hv.symm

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

omit hw in
private theorem fullMatrix_amalgamate_update_mutation [DecidableEq A]
    (a : A) [DecidableEq (I a)] (k : K a) (i j : J)
    (hw' : ∀ b x, s (e b x) = (Function.update q a ((q a).mutation k) b).weight x) :
    (amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs hw').fullMatrix i j =
      ((q a).mutation k).fullMatrix.extendByZero (e a) (e a) i j +
        (∑ b ∈ Finset.univ.erase a, (q b).fullMatrix.extendByZero (e b) (e b)) i j := by
  classical
  rw [fullMatrix_amalgamate, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Matrix.add_apply]
  congr 1
  · simp
  · simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp [Finset.ne_of_mem_erase hb]

private theorem fullMatrix_mutation_amalgamate_apply [DecidableEq A] [DecidableEq J]
    (a : A) [DecidableEq (I a)] (k : K a) (i j : J)
    (hw' : ∀ b x, s (e b x) = (Function.update q a ((q a).mutation k) b).weight x) :
    ((amalgamate row e hd q s hs hw).mutation ⟨a, k⟩).fullMatrix i j =
      (amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs hw').fullMatrix i j := by
  classical
  set m := e a (row a k)
  rw [fullMatrix_amalgamate_update_mutation row e hd q s hs a k i j hw',
    fullMatrix_mutation_apply, amalgamateRow_apply]
  set R : Matrix J J ℚ := ∑ b ∈ Finset.univ.erase a, (q b).fullMatrix.extendByZero (e b) (e b)
  have hM (u v : J) : (amalgamate row e hd q s hs hw).fullMatrix u v =
      (q a).fullMatrix.extendByZero (e a) (e a) u v + R u v := by
    rw [fullMatrix_amalgamate, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Matrix.add_apply]
  by_cases him : i = m ∨ j = m
  · have hRij : R i j = 0 := by
      rcases him with rfl | rfl
      · exact sum_erase_fullMatrix_extendByZero_row row e hd q a k j
      · exact sum_erase_fullMatrix_extendByZero_col row e hd q a i k
    rw [ite_eq_left him, hM i j, hRij, add_zero, add_zero]
    by_cases hi : i ∈ Set.range (e a) <;> by_cases hj : j ∈ Set.range (e a)
    · obtain ⟨i', rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hj
      have h' : i' = row a k ∨ j' = row a k := by simpa [m, (e a).injective.eq_iff] using him
      simp [matrixMutation_apply, h']
    · simp [hj]
    · simp [hi]
    · simp [hi]
  · have hRim : R i m = 0 := sum_erase_fullMatrix_extendByZero_col row e hd q a i k
    have hRmj : R m j = 0 := sum_erase_fullMatrix_extendByZero_row row e hd q a k j
    rw [ite_eq_right him, hM i j, hM i m, hM m j, hRim, hRmj, add_zero, add_zero]
    by_cases hi : i ∈ Set.range (e a) <;> by_cases hj : j ∈ Set.range (e a)
    · obtain ⟨i', rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hj
      have hi' : i' ≠ row a k := fun h ↦ him (Or.inl (by simp [m, h]))
      have hj' : j' ≠ row a k := fun h ↦ him (Or.inr (by simp [m, h]))
      simp only [Matrix.extendByZero_apply, m, fullMatrix_mutation_apply_of_ne _ k hi' hj', R,
        add_sub_right_comm, add_right_comm]
    · simp [R, hj]
    · simp [R, hi]
    · simp [R, hi]

/-- Mutating an amalgamated weighted ice quiver at a mutable vertex of factor `a` equals
mutating factor `a` first and then amalgamating with the remaining factors unchanged. -/
theorem mutation_amalgamate [DecidableEq A] [DecidableEq J] (a : A) [DecidableEq (I a)]
    (k : K a) :
    (amalgamate row e hd q s hs hw).mutation ⟨a, k⟩ =
      amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs
        (fun b i ↦ by
          by_cases hba : b = a
          · subst hba
            simp [hw]
          · simp [hba, hw]) := by
  apply ext_weight_fullMatrix (by simp)
  ext i j
  exact fullMatrix_mutation_amalgamate_apply row e hd q s hs hw a k i j _

/-- Mutating an amalgamated quiver at a mutable vertex of factor `a` leaves every full-matrix
row outside the image of factor `a` unchanged. -/
theorem fullMatrix_mutation_amalgamate_apply_of_notMem_range_row [DecidableEq J]
    (a : A) (k : K a) {i : J} (hi : i ∉ Set.range (e a)) (j : J) :
    ((amalgamate row e hd q s hs hw).mutation ⟨a, k⟩).fullMatrix i j =
      (amalgamate row e hd q s hs hw).fullMatrix i j := by
  have him : i ≠ amalgamateRow row e hd ⟨a, k⟩ := fun h ↦ hi ⟨row a k, h.symm⟩
  have him_zero : (amalgamate row e hd q s hs hw).fullMatrix
      i (amalgamateRow row e hd ⟨a, k⟩) = 0 := by
    rw [amalgamateRow_apply]
    exact fullMatrix_amalgamate_apply_col_of_notMem_range row e hd q s hs hw a hi k
  rw [fullMatrix_mutation_apply]
  by_cases hj : j = amalgamateRow row e hd ⟨a, k⟩
  · rw [ite_eq_left (Or.inr hj), hj, him_zero, neg_zero]
  · rw [ite_eq_right (not_or.mpr ⟨him, hj⟩), him_zero]
    simp

/-- Mutating an amalgamated quiver at a mutable vertex of factor `a` leaves every full-matrix
column outside the image of factor `a` unchanged. -/
theorem fullMatrix_mutation_amalgamate_apply_of_notMem_range_col [DecidableEq J]
    (a : A) (k : K a) (i : J) {j : J} (hj : j ∉ Set.range (e a)) :
    ((amalgamate row e hd q s hs hw).mutation ⟨a, k⟩).fullMatrix i j =
      (amalgamate row e hd q s hs hw).fullMatrix i j := by
  have hjm : j ≠ amalgamateRow row e hd ⟨a, k⟩ := fun h ↦ hj ⟨row a k, h.symm⟩
  have hmj_zero : (amalgamate row e hd q s hs hw).fullMatrix
      (amalgamateRow row e hd ⟨a, k⟩) j = 0 := by
    rw [amalgamateRow_apply]
    exact fullMatrix_amalgamate_apply_row_of_notMem_range row e hd q s hs hw a k hj
  rw [fullMatrix_mutation_apply]
  by_cases hi : i = amalgamateRow row e hd ⟨a, k⟩
  · rw [ite_eq_left (Or.inl hi), hi, hmj_zero, neg_zero]
  · rw [ite_eq_right (not_or.mpr ⟨hi, hjm⟩), hmj_zero]
    simp

/-- Mutating a defrosted amalgamation at a mutable vertex of factor `a` equals mutating factor
`a` before amalgamating and defrosting the same vertices. -/
theorem mutation_defrost_amalgamate [DecidableEq A] [DecidableEq J]
    {K' : Type*} (sub : (Σ a, K a) ↪ K') (row' : K' ↪ J)
    (hrow : ∀ p, row' (sub p) = amalgamateRow row e hd p)
    (hint : ∀ k', k' ∉ Set.range sub → (amalgamate row e hd q s hs hw).IsIntegralAt (row' k'))
    (a : A) [DecidableEq (I a)] (k : K a) :
    ((amalgamate row e hd q s hs hw).defrost sub row' hrow hint).mutation (sub ⟨a, k⟩) =
      (amalgamate row e hd (Function.update q a ((q a).mutation k)) s hs
        (fun b i ↦ by
          by_cases hba : b = a
          · subst hba
            simp [hw]
          · simp [hba, hw])).defrost
        sub row' hrow
        (fun k' hk' ↦ by
          have hmut := mutation_amalgamate row e hd q s hs hw a k
          have hl := (amalgamate row e hd q s hs hw).isIntegralAt_mutation_iff ⟨a, k⟩
            (i := row' k')
          rw [hmut] at hl
          exact hl.mpr (hint k' hk')) := by
  rw [← defrost_mutation]
  congr 1
  exact mutation_amalgamate row e hd q s hs hw a k

end Finite

end TauCeti.WeightedIceQuiver
