/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases

/-!
# Partition regularity and Rado's columns condition

A system `A x = 0` with rational coefficients `A : Matrix ι κ ℚ` is *partition regular* when every
colouring of the positive integers with finitely many colours has a monochromatic positive
solution. Rado's theorem says that this happens exactly when `A` satisfies the *columns
condition*: the columns of `A` split into blocks `B₁, …, B_t` such that the columns of each block
sum to a rational combination of the columns of the earlier blocks. This file defines both
properties and proves the invariances and the examples that the proof of Rado's theorem uses.

## Main definitions

* `Matrix.IsPartitionRegular`: every colouring `χ : ℕ → Fin r` has a monochromatic solution
  `x : κ → ℕ` with every `x i > 0`.
* `Matrix.ColumnsCondition`: there are `t` and `b : κ → Fin t` such that for every block `s`, the
  columns `i` with `b i = s` sum into the span of the columns `i` with `b i < s`. Columns are
  `Matrix.col`, so `A.col i = Aᵀ i`.

## Main results

* `Matrix.isPartitionRegular_mul_left_iff`, `Matrix.columnsCondition_mul_left_iff`: both
  properties are unchanged by multiplying `A` on the left by a matrix whose `mulVec` is injective,
  for example an invertible matrix.
* `Matrix.isPartitionRegular_submatrix_equiv_iff`, `Matrix.columnsCondition_submatrix_equiv_iff`:
  both properties are unchanged by reindexing the columns.
* `Matrix.isPartitionRegular_submatrix_left_iff`, `Matrix.columnsCondition_submatrix_left_iff`:
  both properties are unchanged by dropping zero rows.
* `Matrix.columnsCondition_iff_exists_le_card`: at most `Fintype.card κ` blocks are needed, so
  the columns condition is a condition on finitely many partitions of the columns.
* `Matrix.isPartitionRegular_iff_int`: partition regularity in the positive integers is
  partition regularity in the nonzero integers.
* `Matrix.columnsCondition_schur`, `Matrix.columnsCondition_dilation_iff`,
  `Matrix.not_isPartitionRegular_two_neg_one`: the equation `x + y = z` of Schur satisfies the
  columns condition; `λ x = y` satisfies it exactly when `λ = 1`, and `2 x = y` is not partition
  regular.
* `Matrix.columnsCondition_brauer`: Brauer's system `a + j d = x_j` satisfies the columns
  condition.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, pp. 27–29.
-/

public section

open Finset

namespace Matrix

variable {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- A rational system `A x = 0` is *partition regular* when every colouring of the positive
integers with finitely many colours has a monochromatic solution in positive integers. -/
def IsPartitionRegular (A : Matrix ι κ ℚ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ x : κ → ℕ, (∀ i, 0 < x i) ∧
    A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j)

/-- *Rado's columns condition*: the columns of `A` split into blocks indexed by `Fin t` such that
the columns of each block sum to a rational combination of the columns of the earlier blocks.
Empty blocks are allowed. -/
def ColumnsCondition (A : Matrix ι κ ℚ) : Prop :=
  ∃ (t : ℕ) (b : κ → Fin t), ∀ s : Fin t,
    ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s})

/-! ### Left multiplication -/

/-- Multiplying `A` on the left by a matrix with injective `mulVec`, for example an invertible
matrix, does not change partition regularity. -/
theorem isPartitionRegular_mul_left_iff [Fintype ι] {M : Matrix ι' ι ℚ}
    (hM : Function.Injective M.mulVec) (A : Matrix ι κ ℚ) :
    (M * A).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have h (x : κ → ℚ) : (M * A) *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
    rw [← mulVec_mulVec, ← M.mulVec_zero]
    exact hM.eq_iff
  simp only [IsPartitionRegular, h]

/-- Multiplying `A` on the left by a matrix with injective `mulVec`, for example an invertible
matrix, does not change the columns condition. -/
theorem columnsCondition_mul_left_iff [Fintype ι] {M : Matrix ι' ι ℚ}
    (hM : Function.Injective M.mulVec) (A : Matrix ι κ ℚ) :
    (M * A).ColumnsCondition ↔ A.ColumnsCondition := by
  have hinj : Function.Injective M.mulVecLin := hM
  have h (S : Set κ) (T : Finset κ) : ∑ i ∈ T, (M * A).col i ∈ Submodule.span ℚ ((M * A).col '' S) ↔
      ∑ i ∈ T, A.col i ∈ Submodule.span ℚ (A.col '' S) := by
    have himg : (M * A).col '' S = M.mulVecLin '' (A.col '' S) := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨A.col i, ⟨i, hi, rfl⟩, (col_mul_eq_mulVec_col).symm⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, col_mul_eq_mulVec_col⟩
    have hsum : ∑ i ∈ T, (M * A).col i = M.mulVecLin (∑ i ∈ T, A.col i) := by
      exact (sum_congr rfl fun i _ ↦ col_mul_eq_mulVec_col).trans (mulVec_sum M T _).symm
    rw [himg, hsum, ← Submodule.map_span]
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hinj hwv ▸ hw, Submodule.mem_map_of_mem⟩
  simp only [ColumnsCondition, h]

/-! ### Reindexing the columns -/

/-- Reindexing the columns along an equivalence does not change partition regularity. -/
theorem isPartitionRegular_submatrix_equiv_iff (A : Matrix ι κ ℚ) (e : κ' ≃ κ) :
    (A.submatrix id e).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have h (x : κ → ℕ) : A.submatrix id e *ᵥ (fun i ↦ (x (e i) : ℚ)) = A *ᵥ (fun i ↦ (x i : ℚ)) := by
    ext j
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact e.sum_comp fun i ↦ A j i * x i
  refine ⟨fun hA r χ ↦ ?_, fun hA r χ ↦ ?_⟩
  · obtain ⟨y, hy0, hy, hχ⟩ := hA r χ
    refine ⟨y ∘ e.symm, fun i ↦ hy0 _, ?_, fun i j ↦ hχ _ _⟩
    rw [← h]
    simpa using hy
  · obtain ⟨x, hx0, hx, hχ⟩ := hA r χ
    exact ⟨x ∘ e, fun i ↦ hx0 _, by rw [← hx, ← h]; rfl, fun i j ↦ hχ _ _⟩

/-- Reindexing the columns along an equivalence preserves the columns condition. -/
theorem ColumnsCondition.submatrix_equiv {A : Matrix ι κ ℚ} (hA : A.ColumnsCondition)
    (e : κ' ≃ κ) : (A.submatrix id e).ColumnsCondition := by
  obtain ⟨t, b, hb⟩ := hA
  refine ⟨t, b ∘ e, fun s ↦ ?_⟩
  have hsum : ∑ i with (b ∘ e) i = s, (A.submatrix id e).col i = ∑ i with b i = s, A.col i := by
    exact (sum_filter _ _).trans
      ((e.sum_comp fun i ↦ if b i = s then A.col i else 0).trans (sum_filter _ _).symm)
  have himg : (A.submatrix id e).col '' {i | (b ∘ e) i < s} = A.col '' {i | b i < s} := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨e.symm i, by simpa using hi, ?_⟩
      ext j
      simp
  rw [hsum, himg]
  exact hb s

/-- Reindexing the columns along an equivalence does not change the columns condition. -/
theorem columnsCondition_submatrix_equiv_iff (A : Matrix ι κ ℚ) (e : κ' ≃ κ) :
    (A.submatrix id e).ColumnsCondition ↔ A.ColumnsCondition :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-! ### Dropping zero rows -/

/-- Keeping the rows along `f : ι' → ι` does not change partition regularity when every row
outside the range of `f` is zero; for example, dropping a zero row. -/
theorem isPartitionRegular_submatrix_left_iff (A : Matrix ι κ ℚ) {f : ι' → ι}
    (hf : ∀ i, i ∉ Set.range f → A i = 0) :
    (A.submatrix f id).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have h (x : κ → ℚ) : A.submatrix f id *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ funext fun j ↦ congrFun hx (f j)⟩
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun hx j
    · simp [mulVec, hf i hi]
  simp only [IsPartitionRegular, h]

/-- Keeping the rows along `f : ι' → ι` does not change the columns condition when every row
outside the range of `f` is zero; for example, dropping a zero row. -/
theorem columnsCondition_submatrix_left_iff (A : Matrix ι κ ℚ) {f : ι' → ι}
    (hf : ∀ i, i ∉ Set.range f → A i = 0) :
    (A.submatrix f id).ColumnsCondition ↔ A.ColumnsCondition := by
  -- Restriction to the rows `f` is injective on the vectors that vanish off the range of `f`.
  let W : Submodule ℚ (ι → ℚ) :=
    { carrier := {v | ∀ i, i ∉ Set.range f → v i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c v hv i hi ↦ by simp [hv i hi] }
  let π : (ι → ℚ) →ₗ[ℚ] ι' → ℚ := LinearMap.funLeft ℚ ℚ f
  have hcol (i : κ) : A.col i ∈ W := fun j hj ↦ by simp [hf j hj]
  have hπ (i : κ) : (A.submatrix f id).col i = π (A.col i) := rfl
  have h (S : Set κ) (T : Finset κ) :
      ∑ i ∈ T, (A.submatrix f id).col i ∈ Submodule.span ℚ ((A.submatrix f id).col '' S) ↔
        ∑ i ∈ T, A.col i ∈ Submodule.span ℚ (A.col '' S) := by
    have hsum : ∑ i ∈ T, (A.submatrix f id).col i = π (∑ i ∈ T, A.col i) :=
      (sum_congr rfl fun i _ ↦ hπ i).trans (map_sum π _ T).symm
    have himg : (A.submatrix f id).col '' S = π '' (A.col '' S) := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨A.col i, ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
    rw [hsum, himg, ← Submodule.map_span]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, Submodule.mem_map_of_mem⟩
    have hwW : w ∈ W := Submodule.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact hcol i) hw
    have hvW : ∑ i ∈ T, A.col i ∈ W := W.sum_mem fun i _ ↦ hcol i
    have : w = ∑ i ∈ T, A.col i := funext fun i ↦ by
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun hwv j
      · rw [hwW i hi, hvW i hi]
    exact this ▸ hw
  simp only [ColumnsCondition, h]

/-! ### Bounding the number of blocks -/

/-- The columns condition needs at most `Fintype.card κ` blocks: deleting the empty blocks and
renumbering the others in order changes nothing. -/
theorem columnsCondition_iff_exists_le_card (A : Matrix ι κ ℚ) :
    A.ColumnsCondition ↔ ∃ t ≤ Fintype.card κ, ∃ b : κ → Fin t, ∀ s : Fin t,
      ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}) := by
  refine ⟨fun ⟨t, b, hb⟩ ↦ ?_, fun ⟨t, _, b, hb⟩ ↦ ⟨t, b, hb⟩⟩
  classical
  set T := univ.image b
  let e := T.orderIsoOfFin rfl
  let b' : κ → Fin T.card := fun i ↦ e.symm ⟨b i, mem_image_of_mem b (mem_univ i)⟩
  have heq (i : κ) (s : Fin T.card) : b' i = s ↔ b i = e s := by
    rw [← e.apply_eq_iff_eq, OrderIso.apply_symm_apply, Subtype.ext_iff]
  have hlt (i : κ) (s : Fin T.card) : b' i < s ↔ b i < e s := by
    rw [← e.lt_iff_lt, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
  refine ⟨T.card, card_image_le.trans_eq (card_univ), b', fun s ↦ ?_⟩
  simp only [heq, hlt]
  exact hb (e s)

/-! ### Examples -/

/-- With no columns, both properties hold. -/
theorem isPartitionRegular_of_isEmpty [IsEmpty κ] (A : Matrix ι κ ℚ) : A.IsPartitionRegular :=
  fun _ _ ↦ ⟨isEmptyElim, isEmptyElim, funext fun _ ↦ by simp [mulVec, dotProduct], isEmptyElim⟩

/-- With no columns, both properties hold. -/
theorem columnsCondition_of_isEmpty [IsEmpty κ] (A : Matrix ι κ ℚ) : A.ColumnsCondition :=
  ⟨0, isEmptyElim, fun s ↦ s.elim0⟩

/-- **Schur's equation** `x + y - z = 0` satisfies the columns condition, with blocks `{x, z}`
and `{y}`. -/
theorem columnsCondition_schur : (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ).ColumnsCondition := by
  refine ⟨2, ![0, 1, 0], fun s ↦ ?_⟩
  rw [sum_filter, Fin.sum_univ_three]
  fin_cases s
  · convert (Submodule.span ℚ _).zero_mem
    ext j
    fin_cases j
    simp
  · refine Submodule.subset_span ⟨0, by simp, ?_⟩
    ext j
    fin_cases j
    simp

/-- The equation `λ x - y = 0` satisfies the columns condition exactly when `λ = 1`. -/
theorem columnsCondition_dilation_iff (l : ℚ) :
    (!![l, -1] : Matrix (Fin 1) (Fin 2) ℚ).ColumnsCondition ↔ l = 1 := by
  refine ⟨fun ⟨t, b, hb⟩ ↦ ?_, ?_⟩
  · have hs (s : Fin t) : ∑ i with b i = s, (!![l, -1] : Matrix (Fin 1) (Fin 2) ℚ).col i =
        ![(if b 0 = s then l else 0) + if b 1 = s then -1 else 0] := by
      rw [sum_filter, Fin.sum_univ_two]
      ext j
      fin_cases j
      split_ifs <;> simp
    rcases lt_trichotomy (b 0) (b 1) with h | h | h
    · -- The block of the first column is alone and first, so that column is `0`; then the second
      -- column would lie in the span of `0`.
      have h0 := hb (b 0)
      have h1 := hb (b 1)
      have himg0 : {i | b i < b 0} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
        fin_cases i <;> simp_all [Set.mem_ofPred_eq, lt_asymm h]
      have himg1 : {i | b i < b 1} = {0} := by
        ext i
        fin_cases i <;> simp [h]
      rw [hs, himg0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h0
      rw [hs, himg1, Set.image_singleton, Submodule.mem_span_singleton] at h1
      simp only [h.ne, h.ne', ite_true, ite_false, add_zero, zero_add] at h0 h1
      obtain ⟨a, ha⟩ := h1
      have hl : l = 0 := by simpa using congrFun h0 0
      have := congrFun ha 0
      simp [hl] at this
    · have h0 := hb (b 0)
      have himg : {i | b i < b 0} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
        fin_cases i <;> simp_all [Set.mem_ofPred_eq]
      rw [hs, himg, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h0
      have := congrFun h0 0
      simp only [h, ite_true, Matrix.cons_val_zero, Pi.zero_apply] at this
      linarith
    · have h1 := hb (b 1)
      have himg : {i | b i < b 1} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
        fin_cases i <;> simp_all [Set.mem_ofPred_eq, lt_asymm h]
      rw [hs, himg, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h1
      have := congrFun h1 0
      simp only [ite_true, h.ne', ite_false] at this
      norm_num at this
  · rintro rfl
    refine ⟨1, 0, fun s ↦ ?_⟩
    convert (Submodule.span ℚ _).zero_mem
    ext j
    simp [Fin.sum_univ_two, Subsingleton.elim s 0]

/-- **Brauer's system** `a + (j + 1) d - x_j = 0` for `j < k`, in the variables `a`, `d` (the
columns `Sum.inl 0`, `Sum.inl 1`) and `x_j` (the column `Sum.inr j`), satisfies the columns
condition: the first block is every column except that of `d`, and the column of `d` is a
combination of the columns of the `x_j`. -/
theorem columnsCondition_brauer (k : ℕ) :
    (Matrix.of fun (j : Fin k) (i : Fin 2 ⊕ Fin k) ↦
      Sum.elim ![(1 : ℚ), (j : ℚ) + 1] (fun l ↦ if l = j then -1 else 0) i).ColumnsCondition := by
  set B : Matrix (Fin k) (Fin 2 ⊕ Fin k) ℚ := Matrix.of fun j i ↦
    Sum.elim ![(1 : ℚ), (j : ℚ) + 1] (fun l ↦ if l = j then -1 else 0) i with hB
  have ha : B.col (Sum.inl 0) = fun _ ↦ 1 := by
    ext j
    simp [hB]
  have hd : B.col (Sum.inl 1) = fun j : Fin k ↦ (j : ℚ) + 1 := by
    ext j
    simp [hB]
  have hx (l : Fin k) : B.col (Sum.inr l) = fun j ↦ if l = j then -1 else 0 := by
    ext j
    simp [hB]
  refine ⟨2, Sum.elim ![0, 1] fun _ ↦ 0, fun s ↦ ?_⟩
  rw [sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two]
  fin_cases s
  · convert (Submodule.span ℚ _).zero_mem
    ext j
    simp [ha, hx, Finset.sum_apply]
  · -- The column of `d` is `∑ l, -(l + 1) • (column of x_l)`.
    have hd' : B.col (Sum.inl 1) = ∑ l : Fin k, (-((l : ℚ) + 1)) • B.col (Sum.inr l) := by
      rw [hd]
      ext j
      simp [hx, Finset.sum_apply]
    have hmem : ∑ l : Fin k, (-((l : ℚ) + 1)) • B.col (Sum.inr l) ∈
        Submodule.span ℚ (B.col '' {i | (Sum.elim ![(0 : Fin 2), 1] fun _ ↦ 0) i < 1}) :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr l, by simp, rfl⟩)
    convert hmem using 1
    all_goals simp [hd']

/-- The equation `2 x - y = 0` is not partition regular: colour `n` by the parity of the exponent
of `2` in `n` (its `multiplicity`); then `x` and `2 x` have different colours. -/
theorem not_isPartitionRegular_two_neg_one :
    ¬ (!![2, -1] : Matrix (Fin 1) (Fin 2) ℚ).IsPartitionRegular := by
  intro h
  obtain ⟨x, hx0, hx, hχ⟩ := h 2 fun n ↦ ⟨multiplicity 2 n % 2, Nat.mod_lt _ two_pos⟩
  have h2 : x 1 = 2 * x 0 := by
    have := congrFun hx 0
    simp only [mulVec, dotProduct, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two,
      cons_val_zero, cons_val_one, neg_mul, one_mul, Pi.zero_apply] at this
    exact_mod_cast (by linarith : (x 1 : ℚ) = 2 * x 0)
  have hv := congrArg Fin.val (hχ 0 1)
  simp only [h2] at hv
  rw [Nat.multiplicity_mul two_ne_zero (hx0 0).ne', Nat.Prime.multiplicity_self] at hv
  omega

/-- Partition regularity in the positive integers is partition regularity in the nonzero
integers: colour `x ≠ 0` by the colour of `|x|` and the sign of `x`; a monochromatic solution then
has all entries of one sign, and the system is homogeneous. -/
theorem isPartitionRegular_iff_int (A : Matrix ι κ ℚ) :
    A.IsPartitionRegular ↔ ∀ (r : ℕ) (χ : ℤ → Fin r), ∃ x : κ → ℤ, (∀ i, x i ≠ 0) ∧
      A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j) := by
  refine ⟨fun hA r χ ↦ ?_, fun hA r χ ↦ ?_⟩
  · obtain ⟨x, hx0, hx, hχ⟩ := hA r fun n ↦ χ n
    exact ⟨fun i ↦ x i, fun i ↦ by simpa using (hx0 i).ne', by simpa using hx, hχ⟩
  · -- Colour `x` by the colour of `|x|` and whether `x` is positive.
    obtain ⟨x, hx0, hx, hχ⟩ :=
      hA (r * 2) fun z ↦ finProdFinEquiv (χ z.natAbs, if 0 < z then 1 else 0)
    have hχ' (i j : κ) : χ (x i).natAbs = χ (x j).natAbs ∧ (0 < x i ↔ 0 < x j) := by
      have := finProdFinEquiv.injective (hχ i j)
      simp only [Prod.mk.injEq] at this
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      by_cases hi : 0 < x i <;> by_cases hj : 0 < x j <;> simp [hi, hj] at h2 ⊢
    refine ⟨fun i ↦ (x i).natAbs, fun i ↦ Int.natAbs_pos.2 (hx0 i), ?_,
      fun i j ↦ (hχ' i j).1⟩
    by_cases hpos : ∀ i, 0 < x i
    · have : (fun i ↦ ((x i).natAbs : ℚ)) = fun i ↦ (x i : ℚ) := by
        ext i
        simp [abs_of_pos (hpos i)]
      rw [this, hx]
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hneg (i : κ) : x i < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h ↦ hi₀.not_gt ((hχ' i i₀).2.1 h)) (hx0 i)
      have : (fun i ↦ ((x i).natAbs : ℚ)) = -fun i ↦ (x i : ℚ) := by
        ext i
        simp [abs_of_neg (hneg i)]
      rw [this, mulVec_neg, hx, neg_zero]

end Matrix
