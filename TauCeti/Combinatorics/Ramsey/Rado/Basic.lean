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

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Order.Preorder.StrictRank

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

* `Matrix.isPartitionRegular_iff`, `Matrix.columnsCondition_iff`: the definitions unfolded.
* `Matrix.isPartitionRegular_congr`: partition regularity depends only on the solutions of
  `A x = 0`. `Matrix.IsPartitionRegular.of_comp`: it passes from `B` to `A` when solutions of
  `B x = 0` restrict to solutions of `A y = 0`. `Matrix.columnsCondition_congr_linearMap`: the
  columns condition is unchanged by a linear map applied to the columns that is injective on their
  span.
* `Matrix.isPartitionRegular_mul_left_iff`, `Matrix.columnsCondition_mul_left_iff`: both
  properties are unchanged by multiplying `A` on the left by a matrix whose `mulVec` is injective,
  for example an invertible matrix.
* `Matrix.isPartitionRegular_submatrix_equiv_iff`, `Matrix.columnsCondition_submatrix_equiv_iff`:
  both properties are unchanged by reindexing the columns.
* `Matrix.isPartitionRegular_submatrix_left_iff`, `Matrix.columnsCondition_submatrix_left_iff`:
  both properties are unchanged by dropping zero rows.
* `Matrix.columnsCondition_iff_exists_le_card`: at most `Fintype.card κ` blocks are needed, so
  the columns condition is a condition on finitely many partitions of the columns.
  `Matrix.sum_col_mem_span_castLE`: empty blocks can be added at the end.
* `Matrix.isPartitionRegular_iff_int`: partition regularity in the positive integers is
  partition regularity in the nonzero integers.
* `Matrix.columnsCondition_schur`, `Matrix.columnsCondition_dilation_iff`,
  `Matrix.not_isPartitionRegular_two_neg_one`: the equation `x + y = z` of Schur satisfies the
  columns condition; `λ x = y` satisfies it exactly when `λ = 1`, and `2 x = y` is not partition
  regular.
* `Matrix.columnsCondition_brauer`: Brauer's system `a + (j + 1) d = x_j` for `j < k` satisfies the
  columns condition.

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

/-- The defining condition for partition regularity. -/
theorem isPartitionRegular_iff {A : Matrix ι κ ℚ} : A.IsPartitionRegular ↔
    ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ x : κ → ℕ, (∀ i, 0 < x i) ∧
      A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j) :=
  Iff.rfl

/-- The defining condition for the columns condition. -/
theorem columnsCondition_iff {A : Matrix ι κ ℚ} : A.ColumnsCondition ↔
    ∃ (t : ℕ) (b : κ → Fin t), ∀ s : Fin t,
      ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}) :=
  Iff.rfl

/-! ### Changing the matrix -/

/-- Partition regularity depends only on the solutions of `A x = 0`. -/
theorem isPartitionRegular_congr {A : Matrix ι κ ℚ} {B : Matrix ι' κ ℚ}
    (h : ∀ x : κ → ℚ, B *ᵥ x = 0 ↔ A *ᵥ x = 0) :
    B.IsPartitionRegular ↔ A.IsPartitionRegular := by
  simp only [isPartitionRegular_iff, h]

/-- If every solution of `B x = 0` restricts along `f` to a solution of `A y = 0`, then `A` is
partition regular when `B` is. -/
theorem IsPartitionRegular.of_comp {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ}
    (hB : B.IsPartitionRegular) (f : κ → κ')
    (h : ∀ x : κ' → ℚ, B *ᵥ x = 0 → A *ᵥ (x ∘ f) = 0) : A.IsPartitionRegular :=
  isPartitionRegular_iff.2 fun r χ ↦
    let ⟨x, hx, hBx, hχ⟩ := isPartitionRegular_iff.1 hB r χ
    ⟨x ∘ f, fun _ ↦ hx _, h _ hBx, fun _ _ ↦ hχ _ _⟩

/-- The columns condition is unchanged by a linear map applied to the columns that is injective on
their span. -/
theorem columnsCondition_congr_linearMap {A : Matrix ι κ ℚ} {B : Matrix ι' κ ℚ}
    (L : (ι → ℚ) →ₗ[ℚ] ι' → ℚ) (hL : Set.InjOn L (Submodule.span ℚ (Set.range A.col)))
    (hB : ∀ i, B.col i = L (A.col i)) : B.ColumnsCondition ↔ A.ColumnsCondition := by
  have hBL : B.col = L ∘ A.col := funext hB
  have h (S : Set κ) (T : Finset κ) : ∑ i ∈ T, B.col i ∈ Submodule.span ℚ (B.col '' S) ↔
      ∑ i ∈ T, A.col i ∈ Submodule.span ℚ (A.col '' S) := by
    rw [hBL, Set.image_comp, ← Submodule.map_span]
    simp only [Function.comp_apply, ← map_sum]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, Submodule.mem_map_of_mem⟩
    have hspan : Submodule.span ℚ (A.col '' S) ≤ Submodule.span ℚ (Set.range A.col) :=
      Submodule.span_mono (Set.image_subset_range _ _)
    rwa [← hL (hspan hw) (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩) hwv]
  simp only [columnsCondition_iff, h]

/-! ### Left multiplication -/

/-- Multiplying `A` on the left by a matrix with injective `mulVec`, for example an invertible
matrix, does not change partition regularity. -/
theorem isPartitionRegular_mul_left_iff [Fintype ι] {M : Matrix ι' ι ℚ}
    (hM : Function.Injective M.mulVec) (A : Matrix ι κ ℚ) :
    (M * A).IsPartitionRegular ↔ A.IsPartitionRegular :=
  isPartitionRegular_congr fun x ↦ by
    rw [← mulVec_mulVec, ← M.mulVec_zero]
    exact hM.eq_iff

/-- Multiplying `A` on the left by a matrix with injective `mulVec`, for example an invertible
matrix, does not change the columns condition. -/
theorem columnsCondition_mul_left_iff [Fintype ι] {M : Matrix ι' ι ℚ}
    (hM : Function.Injective M.mulVec) (A : Matrix ι κ ℚ) :
    (M * A).ColumnsCondition ↔ A.ColumnsCondition :=
  columnsCondition_congr_linearMap M.mulVecLin
    (fun v _ w _ h ↦ hM (by simpa only [mulVecLin_apply] using h))
    fun i ↦ by rw [mulVecLin_apply, col_mul_eq_mulVec_col]

/-! ### Reindexing the columns -/

/-- Reindexing the columns along an equivalence does not change partition regularity. -/
@[simp]
theorem isPartitionRegular_submatrix_equiv_iff (A : Matrix ι κ ℚ) (e : κ' ≃ κ) :
    (A.submatrix id e).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have h (x : κ → ℕ) : A.submatrix id e *ᵥ (fun i ↦ (x (e i) : ℚ)) = A *ᵥ (fun i ↦ (x i : ℚ)) := by
    rw [submatrix_mulVec_equiv]
    ext j
    simp [Function.comp_def]
  refine ⟨fun hA ↦ isPartitionRegular_iff.2 fun r χ ↦ ?_,
    fun hA ↦ isPartitionRegular_iff.2 fun r χ ↦ ?_⟩
  · obtain ⟨y, hy0, hy, hχ⟩ := isPartitionRegular_iff.1 hA r χ
    refine ⟨y ∘ e.symm, fun i ↦ hy0 _, ?_, fun i j ↦ hχ _ _⟩
    rw [← h]
    simpa using hy
  · obtain ⟨x, hx0, hx, hχ⟩ := isPartitionRegular_iff.1 hA r χ
    exact ⟨x ∘ e, fun i ↦ hx0 _, (h x).trans hx, fun i j ↦ hχ _ _⟩

/-- Reindexing the columns along an equivalence preserves the columns condition. -/
theorem ColumnsCondition.submatrix_equiv {A : Matrix ι κ ℚ} (hA : A.ColumnsCondition)
    (e : κ' ≃ κ) : (A.submatrix id e).ColumnsCondition := by
  obtain ⟨t, b, hb⟩ := columnsCondition_iff.1 hA
  refine columnsCondition_iff.2 ⟨t, b ∘ e, fun s ↦ ?_⟩
  have hcol : (A.submatrix id e).col = A.col ∘ e := by
    ext i j
    simp
  have hsum : ∑ i with (b ∘ e) i = s, (A.submatrix id e).col i = ∑ i with b i = s, A.col i := by
    rw [hcol]
    exact (sum_filter _ _).trans
      ((e.sum_comp fun i ↦ if b i = s then A.col i else 0).trans (sum_filter _ _).symm)
  have himg : (A.submatrix id e).col '' {i | (b ∘ e) i < s} = A.col '' {i | b i < s} := by
    rw [hcol, Set.image_comp]
    exact congrArg _ (e.image_preimage {i | b i < s})
  rw [hsum, himg]
  exact hb s

/-- Reindexing the columns along an equivalence does not change the columns condition. -/
@[simp]
theorem columnsCondition_submatrix_equiv_iff (A : Matrix ι κ ℚ) (e : κ' ≃ κ) :
    (A.submatrix id e).ColumnsCondition ↔ A.ColumnsCondition :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-! ### Dropping zero rows -/

/-- Keeping the rows along `f : ι' → ι` does not change partition regularity when every row
outside the range of `f` is zero; for example, dropping a zero row. -/
theorem isPartitionRegular_submatrix_left_iff (A : Matrix ι κ ℚ) {f : ι' → ι}
    (hf : ∀ i, i ∉ Set.range f → A i = 0) :
    (A.submatrix f id).IsPartitionRegular ↔ A.IsPartitionRegular := by
  refine isPartitionRegular_congr fun x ↦
    ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ funext fun j ↦ congrFun hx (f j)⟩
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    exact congrFun hx j
  · simp [mulVec, hf i hi]

/-- Keeping the rows along `f : ι' → ι` does not change the columns condition when every row
outside the range of `f` is zero; for example, dropping a zero row. -/
theorem columnsCondition_submatrix_left_iff (A : Matrix ι κ ℚ) {f : ι' → ι}
    (hf : ∀ i, i ∉ Set.range f → A i = 0) :
    (A.submatrix f id).ColumnsCondition ↔ A.ColumnsCondition := by
  -- The columns vanish off the range of `f`, and restriction to the rows `f` is injective there.
  let W : Submodule ℚ (ι → ℚ) := Submodule.pi (Set.range f)ᶜ fun _ ↦ ⊥
  have hspan : Submodule.span ℚ (Set.range A.col) ≤ W := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_pi.2 fun j hj ↦ by simp [hf j hj]
  refine columnsCondition_congr_linearMap (LinearMap.funLeft ℚ ℚ f)
    (fun v hv w hw h ↦ funext fun i ↦ ?_) fun i ↦ by ext j; simp [LinearMap.funLeft_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    simpa [LinearMap.funLeft_apply] using congrFun h j
  · have hv' := Submodule.mem_bot ℚ |>.1 (Submodule.mem_pi.1 (hspan hv) i hi)
    have hw' := Submodule.mem_bot ℚ |>.1 (Submodule.mem_pi.1 (hspan hw) i hi)
    rw [hv', hw']

/-! ### Bounding the number of blocks -/

/-- A partition of the columns that witnesses the columns condition still does after adding empty
blocks at the end. -/
theorem sum_col_mem_span_castLE {A : Matrix ι κ ℚ} {t T : ℕ} {b : κ → Fin t}
    (hb : ∀ s, ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}))
    (h : t ≤ T) (s : Fin T) : ∑ i with (b i).castLE h = s, A.col i ∈
      Submodule.span ℚ (A.col '' {i | (b i).castLE h < s}) := by
  by_cases hs : (s : ℕ) < t
  · simpa [Fin.ext_iff, Fin.lt_def] using hb ⟨s, hs⟩
  · rw [filter_false_of_mem fun i _ hi ↦ hs (by rw [← hi]; exact (b i).isLt), sum_empty]
    exact zero_mem _

/-- The columns condition can always be witnessed with at most `Fintype.card κ` blocks. -/
theorem columnsCondition_iff_exists_le_card (A : Matrix ι κ ℚ) :
    A.ColumnsCondition ↔ ∃ t ≤ Fintype.card κ, ∃ b : κ → Fin t, ∀ s : Fin t,
      ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}) := by
  refine ⟨fun ⟨t, b, hb⟩ ↦ ?_, fun ⟨t, _, b, hb⟩ ↦ ⟨t, b, hb⟩⟩
  classical
  -- Delete the empty blocks and renumber the others in order.
  let b' (i : κ) : Fin (Fintype.card κ) := ⟨TauCeti.strictRank b i, TauCeti.strictRank_lt_card b i⟩
  refine ⟨_, le_rfl, b', fun s ↦ ?_⟩
  by_cases hne : ∃ i₀, b' i₀ = s
  · obtain ⟨i₀, rfl⟩ := hne
    simp only [b', Fin.mk.injEq, Fin.mk_lt_mk, TauCeti.strictRank_eq_strictRank_iff,
      TauCeti.strictRank_lt_strictRank_iff]
    exact hb (b i₀)
  · push Not at hne
    rw [filter_false_of_mem fun i _ ↦ hne i, sum_empty]
    exact Submodule.zero_mem _

/-! ### Examples -/

/-- A matrix with no columns is partition regular. -/
@[simp]
theorem isPartitionRegular_of_isEmpty [IsEmpty κ] (A : Matrix ι κ ℚ) : A.IsPartitionRegular :=
  fun _ _ ↦ ⟨isEmptyElim, isEmptyElim, funext fun _ ↦ by simp [mulVec, dotProduct], isEmptyElim⟩

/-- A matrix with no columns satisfies the columns condition. -/
@[simp]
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

/-- If block `s` satisfies the membership of the columns condition and no column lies in a block
before `s`, then the columns of block `s` sum to `0`. -/
theorem sum_col_eq_zero_of_forall_le {A : Matrix ι κ ℚ} {t : ℕ} {b : κ → Fin t} {s : Fin t}
    (hb : ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}))
    (hs : ∀ i, s ≤ b i) : ∑ i with b i = s, A.col i = 0 := by
  have h : {i | b i < s} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ (hs i).not_gt hi
  rwa [h, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hb

/-- The equation `λ x - y = 0` satisfies the columns condition exactly when `λ = 1`. -/
@[simp]
theorem columnsCondition_dilation_iff (l : ℚ) :
    (!![l, -1] : Matrix (Fin 1) (Fin 2) ℚ).ColumnsCondition ↔ l = 1 := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨t, b, hb⟩ := columnsCondition_iff.1 hA
    have hs (s : Fin t) : ∑ i with b i = s, (!![l, -1] : Matrix (Fin 1) (Fin 2) ℚ).col i =
        ![(if b 0 = s then l else 0) + if b 1 = s then -1 else 0] := by
      rw [sum_filter, Fin.sum_univ_two]
      ext j
      fin_cases j
      split_ifs <;> simp
    have hzero (s : Fin t) (h0 : s ≤ b 0) (h1 : s ≤ b 1) :
        (if b 0 = s then l else 0) + (if b 1 = s then -1 else 0) = 0 := by
      have h := sum_col_eq_zero_of_forall_le (hb s) fun i ↦ by
        fin_cases i
        exacts [h0, h1]
      rw [hs] at h
      simpa using congrFun h 0
    rcases lt_trichotomy (b 0) (b 1) with h | h | h
    · -- The first column is alone in the least block, so `l = 0`; the second column would then
      -- lie in the span of the zero column.
      have hl : l = 0 := by simpa [h.ne'] using hzero (b 0) le_rfl h.le
      have h1 := hb (b 1)
      have himg1 : {i | b i < b 1} = {0} := by
        ext i
        fin_cases i <;> simp [h]
      rw [hs, himg1, Set.image_singleton, Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      have := congrFun ha 0
      simp [hl] at this
    · have := hzero (b 0) le_rfl h.le
      simp only [h, ite_true] at this
      linarith
    · have := hzero (b 1) h.le le_rfl
      simp [h.ne'] at this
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
    -- `convert` leaves the block index `(fun i ↦ i) 1`, which is `1` by definition, and the
    -- block sum, which is the column of `d` alone.
    convert hmem using 1
    · rfl
    · simp [hd']

/-- The equation `2 x - y = 0` is not partition regular. -/
theorem not_isPartitionRegular_two_neg_one :
    ¬ (!![2, -1] : Matrix (Fin 1) (Fin 2) ℚ).IsPartitionRegular := by
  intro h
  -- Colour `n` by the parity of the exponent of `2` in `n`; then `x` and `2 x` differ.
  obtain ⟨x, hx0, hx, hχ⟩ :=
    isPartitionRegular_iff.1 h 2 fun n ↦ ⟨multiplicity 2 n % 2, Nat.mod_lt _ two_pos⟩
  have h2 : x 1 = 2 * x 0 := by
    have h : 2 * (x 0 : ℚ) - x 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using congrFun hx 0
    exact_mod_cast (by linarith : (x 1 : ℚ) = 2 * x 0)
  have hv := congrArg Fin.val (hχ 0 1)
  simp only [h2] at hv
  rw [Nat.multiplicity_mul two_ne_zero (hx0 0).ne', Nat.Prime.multiplicity_self] at hv
  omega

/-- Partition regularity in the positive integers is equivalent to partition regularity in the
nonzero integers. -/
theorem isPartitionRegular_iff_int (A : Matrix ι κ ℚ) :
    A.IsPartitionRegular ↔ ∀ (r : ℕ) (χ : ℤ → Fin r), ∃ x : κ → ℤ, (∀ i, x i ≠ 0) ∧
      A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j) := by
  refine ⟨fun hA r χ ↦ ?_, fun hA r χ ↦ ?_⟩
  · obtain ⟨x, hx0, hx, hχ⟩ := hA r fun n ↦ χ n
    exact ⟨fun i ↦ x i, fun i ↦ by simpa using (hx0 i).ne', by simpa using hx, hχ⟩
  · -- Colour `x` by the colour of `|x|` and whether `x` is positive. A monochromatic solution has
    -- all entries of one sign, and the system is homogeneous.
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
