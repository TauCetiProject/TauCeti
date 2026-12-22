/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Field.DivMul
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Growth factors of Gaussian elimination without pivoting

The *growth factor* of Gaussian elimination measures how much the entries of the reduced
matrices grow: it is the largest modulus of an entry of any of the reduced matrices, divided by
the largest modulus of an entry of `A`. This file defines it and proves the two classical cases in
which elimination without pivoting keeps it small.

* For a matrix that is (weakly) diagonally dominant by rows or by columns, every stage keeps the
  trailing part of the reduced matrix dominant in the same sense, and the growth factor is at
  most `2`. No nonsingularity is needed: a zero pivot of a dominant trailing part comes with a
  zero row or column, and the stage then changes nothing. If `A` is moreover nonsingular, its
  proper leading principal minors are nonzero.
* For a positive definite matrix of order `n ≥ 1` over `ℝ` or `ℂ`, the trailing block of order
  `n - k` of the matrix reduced by `k` stages is positive definite, being a Schur complement, and
  the growth factor is `1`.

Diagonal dominance by rows means `∑_{j ≠ i} ‖a_ij‖ ≤ ‖a_ii‖` for every `i`, and by columns the
same for the transpose; equality is allowed. The statements spell these conditions out as sums
over `Finset.univ.erase i`, and their trailing versions after `k` stages as sums over the indices
`j ≥ k`, `j ≠ i`.

## Main definitions

* `Matrix.entryMax A`: the largest norm of an entry, in `ℝ≥0`, and `0` for a matrix without
  entries. It is the elementwise supremum norm `Matrix.seminormedAddCommGroup`
  (`Matrix.entryMax_eq_nnNorm`).
* `Matrix.growthFactor A B`: the largest `entryMax (B k)` over the stages `k ≤ n`, divided by
  `entryMax A`; the junk value `0` for `A = 0`.

## Main results

* `Matrix.le_growthFactor`: every stage bounds the growth factor from below.
* `Matrix.norm_gaussStep_apply_le`: one stage changes an entry by at most the multiplier of its
  row times the pivot row entry.
* `Matrix.norm_gaussReduced_apply_le`: an entry of a reduced matrix is bounded by the same entry
  at the stage `min m (min i j)`, where it still lies in the trailing part.
* `Matrix.nnnorm_gaussReduced_apply_le_one_add_pow_mul`: if all multipliers have modulus at most
  `τ`, the entry `(i, j)` after `m` stages is at most `(1 + τ) ^ min m i` times the largest modulus
  of the entries `(l, j)` of `A` with `l ≤ i`.
* `Matrix.growthFactor_le_two_of_diagDominant`: elimination without pivoting keeps the trailing
  parts of a matrix diagonally dominant by rows (by columns) dominant by rows (by columns), and
  for a dominant matrix the growth factor is at most `2`.
* `Matrix.det_leadingBlock_ne_zero_of_diagDominant`: a nonsingular matrix diagonally dominant by
  rows or by columns has nonzero proper leading principal minors.
* `Matrix.growthFactor_eq_one_of_posDef`: for a positive definite matrix of order `n ≥ 1` the
  trailing block `trailingBlock (gaussReduced A k) k` of order `n - k` is positive definite for
  every `k ≤ n`, and the growth factor is `1`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §9.3, p. 177, and
  Theorem 9.8, p. 181.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, proof of Theorem 3.4.3, p. 120.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Theorem 1.2.4,
  p. 10 (the largest entry of a positive definite matrix lies on the diagonal).
-/

public section

open scoped NNReal ComplexOrder

namespace Matrix

/-! ### The largest entry and the growth factor -/

section EntryMax

variable {α : Type*} [SeminormedAddCommGroup α] {m n : Type*} [Fintype m] [Fintype n]

/-- The largest norm of an entry of a matrix, in `ℝ≥0`; it is `0` for a matrix without entries. -/
def entryMax (A : Matrix m n α) : ℝ≥0 :=
  Finset.univ.sup fun ij : m × n ↦ ‖A ij.1 ij.2‖₊

/-- The defining formula of `entryMax`. -/
theorem entryMax_def (A : Matrix m n α) :
    entryMax A = Finset.univ.sup fun ij : m × n ↦ ‖A ij.1 ij.2‖₊ :=
  (rfl)

/-- `entryMax A` is at most `c` exactly when every entry has norm at most `c`. -/
theorem entryMax_le_iff {A : Matrix m n α} {c : ℝ≥0} : entryMax A ≤ c ↔ ∀ i j, ‖A i j‖₊ ≤ c := by
  simp [entryMax_def, Finset.sup_le_iff, Prod.forall]

/-- Every entry has norm at most `entryMax A`. -/
theorem nnNorm_le_entryMax (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖₊ ≤ entryMax A :=
  entryMax_le_iff.1 le_rfl i j

/-- Every entry has norm at most `entryMax A`. -/
theorem norm_le_entryMax (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖ ≤ entryMax A :=
  NNReal.coe_le_coe.2 (nnNorm_le_entryMax A i j)

attribute [local instance] Matrix.seminormedAddCommGroup in
/-- `entryMax A` is the elementwise supremum norm of `A`. -/
theorem entryMax_eq_nnNorm (A : Matrix m n α) : entryMax A = ‖A‖₊ :=
  le_antisymm (entryMax_le_iff.2 fun _ _ ↦ nnNorm_apply_le_nnNorm A)
    (nnNorm_le_iff.2 (nnNorm_le_entryMax A))

/-- The zero matrix has largest entry `0`. -/
@[simp]
theorem entryMax_zero : entryMax (0 : Matrix m n α) = 0 :=
  le_antisymm (entryMax_le_iff.2 fun _ _ ↦ by simp) bot_le

/-- Over a normed group, `entryMax A = 0` exactly when `A = 0`. -/
@[simp]
theorem entryMax_eq_zero_iff {β : Type*} [NormedAddCommGroup β] {A : Matrix m n β} :
    entryMax A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ entryMax_zero⟩
  ext i j
  simpa [h] using nnNorm_le_entryMax A i j

/-- Every entry of a submatrix is an entry of the matrix, so its largest entry is no larger. -/
theorem entryMax_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n'] (A : Matrix m n α)
    (e : m' → m) (f : n' → n) : entryMax (A.submatrix e f) ≤ entryMax A :=
  entryMax_le_iff.2 fun i j ↦ nnNorm_le_entryMax A (e i) (f j)

/-- Permuting or repeating rows and columns does not change the largest entry. -/
theorem entryMax_submatrix {m' n' : Type*} [Fintype m'] [Fintype n'] (A : Matrix m n α)
    {e : m' → m} {f : n' → n} (he : Function.Surjective e) (hf : Function.Surjective f) :
    entryMax (A.submatrix e f) = entryMax A := by
  refine le_antisymm (entryMax_submatrix_le A e f) (entryMax_le_iff.2 fun i j ↦ ?_)
  obtain ⟨i, rfl⟩ := he i
  obtain ⟨j, rfl⟩ := hf j
  exact nnNorm_le_entryMax (A.submatrix e f) i j

end EntryMax

section GrowthFactor

variable {α : Type*} [SeminormedAddCommGroup α] {n : ℕ}

/-- The growth factor of a sequence `B 0, …, B n` of reduced matrices of `A`: the largest norm of
an entry of any of them, divided by that of `A`. It is the junk value `0` for `A = 0`. The growth
factor of elimination without pivoting is `growthFactor A (fun k ↦ gaussReduced A k)`. -/
noncomputable def growthFactor (A : Matrix (Fin n) (Fin n) α)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) α) : ℝ≥0 :=
  (Finset.univ.sup fun k ↦ entryMax (B k)) / entryMax A

/-- The defining formula of `growthFactor`. -/
theorem growthFactor_def (A : Matrix (Fin n) (Fin n) α)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) α) :
    growthFactor A B = (Finset.univ.sup fun k ↦ entryMax (B k)) / entryMax A :=
  (rfl)

/-- The growth factor of the zero matrix is the junk value `0`. -/
@[simp]
theorem growthFactor_zero_left (B : Fin (n + 1) → Matrix (Fin n) (Fin n) α) :
    growthFactor 0 B = 0 := by
  simp [growthFactor_def]

/-- If every stage has largest entry at most `c` times that of `A`, the growth factor is at most
`c`. -/
theorem growthFactor_le {A : Matrix (Fin n) (Fin n) α}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) α} {c : ℝ≥0}
    (h : ∀ k, entryMax (B k) ≤ c * entryMax A) : growthFactor A B ≤ c := by
  rcases eq_or_ne (entryMax A) 0 with h0 | h0
  · simp [growthFactor_def, h0]
  · exact (div_le_iff₀ (pos_iff_ne_zero.2 h0)).2 (Finset.sup_le fun k _ ↦ h k)

/-- If `B 0 = A`, every stage has largest entry at most that of `A`, and `A ≠ 0`, then the growth
factor is `1`. -/
theorem growthFactor_eq_one {A : Matrix (Fin n) (Fin n) α}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) α} (h0 : B 0 = A) (hA : entryMax A ≠ 0)
    (h : ∀ k, entryMax (B k) ≤ entryMax A) : growthFactor A B = 1 := by
  rw [growthFactor_def, div_eq_one_iff_eq hA]
  exact le_antisymm (Finset.sup_le fun k _ ↦ h k)
    (h0 ▸ Finset.le_sup (f := fun k ↦ entryMax (B k)) (Finset.mem_univ 0))

/-- Every stage bounds the growth factor from below:
`entryMax (B k) / entryMax A ≤ growthFactor A B` (both sides are `0` when `entryMax A = 0`). -/
theorem le_growthFactor (A : Matrix (Fin n) (Fin n) α)
    (B : Fin (n + 1) → Matrix (Fin n) (Fin n) α) (k : Fin (n + 1)) :
    entryMax (B k) / entryMax A ≤ growthFactor A B := by
  rw [growthFactor_def]
  gcongr
  exact Finset.le_sup (f := fun k ↦ entryMax (B k)) (Finset.mem_univ k)

end GrowthFactor

/-! ### Entries of the reduced matrices -/

section Reduced

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- A stage changes an entry by at most the multiplier of its row times the pivot row entry:
`‖c_ij‖ ≤ ‖b_ij‖ + ‖b_ik / b_kk‖ ‖b_kj‖`. -/
theorem norm_gaussStep_apply_le (B : Matrix (Fin n) (Fin n) K) (k i j : Fin n) :
    ‖gaussStep B k i j‖ ≤ ‖B i j‖ + ‖B i k / B k k‖ * ‖B k j‖ := by
  rw [gaussStep_apply, ← norm_mul]
  split_ifs
  · exact norm_sub_le _ _
  · exact le_add_of_nonneg_right (norm_nonneg _)

/-- An entry of a reduced matrix is bounded by the same entry at the stage `min m (min i j)`: the
rows above the current stage and the columns to its left are final, except that a stage clears
or keeps its pivot column below the diagonal. -/
theorem norm_gaussReduced_apply_le (A : Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin n) :
    ‖gaussReduced A m i j‖ ≤ ‖gaussReduced A (min m (min i j)) i j‖ := by
  by_cases hm : m ≤ i ∧ m ≤ j
  · rw [min_eq_left (le_min hm.1 hm.2)]
  rcases le_or_gt (i : ℕ) j with hij | hij
  · have hi : (i : ℕ) < m := by omega
    rw [min_eq_right (by omega : min (i : ℕ) j ≤ m), min_eq_left hij,
      gaussReduced_apply_of_le A hi.le]
  · have hj : (j : ℕ) < m := by omega
    rw [min_eq_right (by omega : min (i : ℕ) j ≤ m), min_eq_right hij.le,
      gaussReduced_apply_of_lt A hj, gaussReduced_succ A j.isLt, Fin.eta,
      gaussStep_apply_of_lt_of_le _ (Fin.lt_def.2 hij) le_rfl]
    exact TauCeti.norm_sub_div_mul_self_le _ _

/-- **Growth with bounded multipliers.** If the multipliers of elimination without pivoting on `A`
have modulus at most `τ`, then after `m` stages the entry `(i, j)` has modulus at most
`(1 + τ) ^ min m i` times the largest modulus of the entries of column `j` of `A` in the rows up
to `i`. -/
theorem nnnorm_gaussReduced_apply_le_one_add_pow_mul {A : Matrix (Fin n) (Fin n) K} {τ : ℝ≥0}
    (h : ∀ i j, j < i → ‖gaussLower A i j‖₊ ≤ τ) (m : ℕ) (i j : Fin n) :
    ‖gaussReduced A m i j‖₊ ≤
      (1 + τ) ^ min m i * (Finset.univ.filter (· ≤ i)).sup fun l ↦ ‖A l j‖₊ := by
  induction m generalizing i with
  | zero =>
    rw [gaussReduced_zero, Nat.zero_min, pow_zero, one_mul]
    exact Finset.le_sup (f := fun l ↦ ‖A l j‖₊) (by simp)
  | succ m ih =>
    rcases le_or_gt (i : ℕ) m with him | hmi
    · -- row `i` is final after `i` stages
      rw [gaussReduced_succ_apply_of_le A him, min_eq_right (him.trans m.le_succ)]
      simpa only [min_eq_right him] using ih i
    -- the stage adds to row `i` at most `τ` times the pivot row
    let k : Fin n := ⟨m, hmi.trans i.isLt⟩
    have hki : k < i := Fin.lt_def.2 hmi
    have hmul : ‖gaussReduced A m i k / gaussReduced A m k k‖₊ ≤ τ := by
      rw [gaussReduced_apply_self A (i := k) le_rfl]
      simpa only [gaussLower_apply_of_lt A hki] using h i k hki
    have hstep : ‖gaussReduced A (m + 1) i j‖₊ ≤
        ‖gaussReduced A m i j‖₊ + τ * ‖gaussReduced A m k j‖₊ := by
      have hle : ‖gaussStep (gaussReduced A m) k i j‖₊ ≤ ‖gaussReduced A m i j‖₊ +
          ‖gaussReduced A m i k / gaussReduced A m k k‖₊ * ‖gaussReduced A m k j‖₊ :=
        mod_cast norm_gaussStep_apply_le (gaussReduced A m) k i j
      rw [gaussReduced_succ A k.isLt]
      exact hle.trans (by gcongr)
    have hk := ih k
    have hi := ih i
    rw [min_eq_left hmi.le] at hi
    rw [min_eq_left (le_refl m)] at hk
    rw [min_eq_left (Nat.succ_le_of_lt hmi)]
    set S : Fin n → ℝ≥0 := fun r ↦ (Finset.univ.filter (· ≤ r)).sup fun l ↦ ‖A l j‖₊
    have hS : S k ≤ S i :=
      Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ hl ↦ le_trans hl hki.le)
    calc ‖gaussReduced A (m + 1) i j‖₊
        ≤ (1 + τ) ^ m * S i + τ * ((1 + τ) ^ m * S i) := by
          refine hstep.trans (add_le_add hi ?_)
          gcongr
          exact hk.trans (by gcongr)
      _ = (1 + τ) ^ (m + 1) * S i := by ring

end Reduced

/-! ### Diagonal dominance -/

section Dominance

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The indices `j` with `k ≤ j`: the trailing part after `k` stages. -/
private abbrev trail (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ j

private theorem trail_zero (n : ℕ) : trail n 0 = Finset.univ :=
  Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _

private theorem trail_succ {n k : ℕ} (hk : k < n) :
    trail n (k + 1) = (trail n k).erase ⟨k, hk⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
  omega

private theorem mem_trail {n k : ℕ} {j : Fin n} : j ∈ trail n k ↔ k ≤ j := by
  simp

private theorem trail_succ_subset {n k : ℕ} : trail n (k + 1) ⊆ trail n k :=
  fun _ hj ↦ mem_trail.2 (Nat.le_of_succ_le (mem_trail.1 hj))

/-- One stage of elimination on a trailing part dominant by rows: the next trailing part is
dominant by rows, and no trailing row sum increases. -/
private theorem rows_step (B : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (hdom : ∀ i : Fin n, k ≤ i → ∑ j ∈ (trail n k).erase i, ‖B i j‖ ≤ ‖B i i‖) :
    (∀ i : Fin n, k + 1 ≤ (i : ℕ) →
        ∑ j ∈ (trail n (k + 1)).erase i, ‖gaussStep B k i j‖ ≤ ‖gaussStep B k i i‖) ∧
      ∀ i : Fin n, ∑ j ∈ trail n (k + 1), ‖gaussStep B k i j‖ ≤ ∑ j ∈ trail n k, ‖B i j‖ := by
  have hkk : k ∈ trail n k := mem_trail.2 le_rfl
  have hT : trail n (k + 1) = (trail n k).erase k := trail_succ k.isLt
  -- the stage changes each row by at most its multiplier times the pivot row
  have h1 (i : Fin n) (S : Finset (Fin n)) : ∑ j ∈ S, ‖gaussStep B k i j‖ ≤
      ∑ j ∈ S, ‖B i j‖ + ‖B i k / B k k‖ * ∑ j ∈ S, ‖B k j‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ norm_gaussStep_apply_le B k i j
  -- the trailing part of the pivot row has norm sum at most that of the pivot
  have hrow : ∑ j ∈ trail n (k + 1), ‖B k j‖ ≤ ‖B k k‖ := hT ▸ hdom k le_rfl
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
  · have hik : k < i := Fin.lt_def.2 (by omega)
    have h2 : ‖B k i‖ + ∑ j ∈ (trail n (k + 1)).erase i, ‖B k j‖ =
        ∑ j ∈ trail n (k + 1), ‖B k j‖ :=
      Finset.add_sum_erase _ (fun j ↦ ‖B k j‖) (mem_trail.2 hi)
    have h3 : ‖B i k‖ + ∑ j ∈ ((trail n k).erase i).erase k, ‖B i j‖ =
        ∑ j ∈ (trail n k).erase i, ‖B i j‖ :=
      Finset.add_sum_erase _ (fun j ↦ ‖B i j‖) (Finset.mem_erase.2 ⟨hik.ne, hkk⟩)
    rw [Finset.erase_right_comm, ← hT] at h3
    have h4 := norm_sub_norm_le (B i i) (B i k / B k k * B k i)
    rw [norm_mul] at h4
    have h5 := TauCeti.norm_div_mul_norm_le (B i k) (B k k)
    have h6 := mul_le_mul_of_nonneg_left (show ∑ j ∈ (trail n (k + 1)).erase i, ‖B k j‖ ≤
      ‖B k k‖ - ‖B k i‖ by linarith) (norm_nonneg (B i k / B k k))
    have h7 := hdom i hik.le
    rw [gaussStep_apply_of_lt_of_le _ hik hik.le]
    nlinarith [h1 i ((trail n (k + 1)).erase i)]
  · have h2 : ‖B i k‖ + ∑ j ∈ (trail n k).erase k, ‖B i j‖ = ∑ j ∈ trail n k, ‖B i j‖ :=
      Finset.add_sum_erase _ (fun j ↦ ‖B i j‖) hkk
    rw [← hT] at h2
    have h5 := TauCeti.norm_div_mul_norm_le (B i k) (B k k)
    have h6 := mul_le_mul_of_nonneg_left hrow (norm_nonneg (B i k / B k k))
    linarith [h1 i (trail n (k + 1))]

/-- One stage of elimination on a trailing part dominant by columns: the next trailing part is
dominant by columns, and no trailing column sum increases. -/
private theorem cols_step (B : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (hdom : ∀ j : Fin n, k ≤ j → ∑ i ∈ (trail n k).erase j, ‖B i j‖ ≤ ‖B j j‖) :
    (∀ j : Fin n, k + 1 ≤ (j : ℕ) →
        ∑ i ∈ (trail n (k + 1)).erase j, ‖gaussStep B k i j‖ ≤ ‖gaussStep B k j j‖) ∧
      ∀ j : Fin n, ∑ i ∈ trail n (k + 1), ‖gaussStep B k i j‖ ≤ ∑ i ∈ trail n k, ‖B i j‖ := by
  have hkk : k ∈ trail n k := mem_trail.2 le_rfl
  have hT : trail n (k + 1) = (trail n k).erase k := trail_succ k.isLt
  -- the stage changes each column by at most the pivot row entry times the multipliers
  have h1 (j : Fin n) (S : Finset (Fin n)) : ∑ i ∈ S, ‖gaussStep B k i j‖ ≤
      ∑ i ∈ S, ‖B i j‖ + ‖B k j‖ * ∑ i ∈ S, ‖B i k / B k k‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (norm_gaussStep_apply_le B k i j).trans_eq
      (by rw [mul_comm])
  -- the multipliers of the stage have norm sum at most one
  have hcol : ∑ i ∈ trail n (k + 1), ‖B i k / B k k‖ ≤ 1 := by
    have h := hT ▸ hdom k le_rfl
    rcases eq_or_ne (B k k) 0 with hp | hp
    · simp [hp]
    · simp only [norm_div, ← Finset.sum_div]
      exact (div_le_one (norm_pos_iff.2 hp)).2 h
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · have hjk : k < j := Fin.lt_def.2 (by omega)
    have h2 : ‖B j k / B k k‖ + ∑ i ∈ (trail n (k + 1)).erase j, ‖B i k / B k k‖ =
        ∑ i ∈ trail n (k + 1), ‖B i k / B k k‖ :=
      Finset.add_sum_erase _ (fun i ↦ ‖B i k / B k k‖) (mem_trail.2 hj)
    have h3 : ‖B k j‖ + ∑ i ∈ ((trail n k).erase j).erase k, ‖B i j‖ =
        ∑ i ∈ (trail n k).erase j, ‖B i j‖ :=
      Finset.add_sum_erase _ (fun i ↦ ‖B i j‖) (Finset.mem_erase.2 ⟨hjk.ne, hkk⟩)
    rw [Finset.erase_right_comm, ← hT] at h3
    have h4 := norm_sub_norm_le (B j j) (B j k / B k k * B k j)
    rw [norm_mul] at h4
    have h6 := mul_le_mul_of_nonneg_left (show ∑ i ∈ (trail n (k + 1)).erase j,
      ‖B i k / B k k‖ ≤ 1 - ‖B j k / B k k‖ by linarith) (norm_nonneg (B k j))
    have h7 := hdom j hjk.le
    rw [gaussStep_apply_of_lt_of_le _ hjk hjk.le]
    nlinarith [h1 j ((trail n (k + 1)).erase j)]
  · have h2 : ‖B k j‖ + ∑ i ∈ (trail n k).erase k, ‖B i j‖ = ∑ i ∈ trail n k, ‖B i j‖ :=
      Finset.add_sum_erase _ (fun i ↦ ‖B i j‖) hkk
    rw [← hT] at h2
    have h6 := mul_le_mul_of_nonneg_left hcol (norm_nonneg (B k j))
    linarith [h1 j (trail n (k + 1))]

/-- Elimination keeps the trailing parts of a matrix dominant by rows dominant by rows; the rows
above the trailing part, which are final, stay dominant as well. -/
private theorem rows_dominant (A : Matrix (Fin n) (Fin n) K)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) (k : ℕ) (i : Fin n) :
    ∑ j ∈ (trail n k).erase i, ‖gaussReduced A k i j‖ ≤ ‖gaussReduced A k i i‖ := by
  induction k generalizing i with
  | zero => simpa [trail_zero] using hrow i
  | succ k ih =>
    rcases le_or_gt (k + 1) (i : ℕ) with hi | hi
    · have hk : k < n := by omega
      rw [gaussReduced_succ A hk]
      exact (rows_step _ ⟨k, hk⟩ fun i _ ↦ ih i).1 i hi
    -- a row `i ≤ k` is final, and its sum over the next trailing part has fewer terms
    have hrow' (j : Fin n) : gaussReduced A (k + 1) i j = gaussReduced A k i j :=
      gaussReduced_succ_apply_of_le A (by omega) j
    simp only [hrow']
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ trail_succ_subset)
      fun _ _ _ ↦ norm_nonneg _).trans (ih i)

/-- Elimination keeps the trailing parts of a matrix dominant by columns dominant by columns; the
columns to the left of the trailing part, which no later stage enlarges, stay dominant as well. -/
private theorem cols_dominant (A : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖) (k : ℕ) (j : Fin n) :
    ∑ i ∈ (trail n k).erase j, ‖gaussReduced A k i j‖ ≤ ‖gaussReduced A k j j‖ := by
  induction k generalizing j with
  | zero => simpa [trail_zero] using hcol j
  | succ k ih =>
    rcases le_or_gt (k + 1) (j : ℕ) with hj | hj
    · have hk : k < n := by omega
      rw [gaussReduced_succ A hk]
      exact (cols_step _ ⟨k, hk⟩ fun j _ ↦ ih j).1 j hj
    -- in a column `j ≤ k` the stage `k` enlarges no entry, and the diagonal entry is final
    have hle (i : Fin n) : ‖gaussReduced A (k + 1) i j‖ ≤ ‖gaussReduced A k i j‖ := by
      rcases lt_or_ge k n with hk | hk
      · rcases lt_or_eq_of_le (show (j : ℕ) ≤ k by omega) with hjk | hjk
        · rw [gaussReduced_succ_apply_of_lt A hjk]
        · rw [gaussReduced_succ A hk, show j = ⟨k, hk⟩ from Fin.ext hjk, gaussStep_apply]
          split_ifs
          · exact TauCeti.norm_sub_div_mul_self_le _ _
          · exact le_rfl
      · rw [gaussReduced_succ_of_le A hk]
    calc ∑ i ∈ (trail n (k + 1)).erase j, ‖gaussReduced A (k + 1) i j‖
        ≤ ∑ i ∈ (trail n (k + 1)).erase j, ‖gaussReduced A k i j‖ :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ ≤ ∑ i ∈ (trail n k).erase j, ‖gaussReduced A k i j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ trail_succ_subset)
            fun _ _ _ ↦ norm_nonneg _
      _ ≤ ‖gaussReduced A k j j‖ := ih j
      _ = ‖gaussReduced A (k + 1) j j‖ := by rw [gaussReduced_succ_apply_of_le A (by omega)]

/-- For a matrix dominant by rows, the trailing entries of row `i` after `m` stages have norm sum
at most `2 ‖a_ii‖`. -/
private theorem rows_sum_le (A : Matrix (Fin n) (Fin n) K)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) (m : ℕ) (i : Fin n) :
    ∑ j ∈ trail n m, ‖gaussReduced A m i j‖ ≤ 2 * ‖A i i‖ := by
  induction m with
  | zero =>
    have h : ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ = ∑ j, ‖A i j‖ :=
      Finset.add_sum_erase _ (fun j ↦ ‖A i j‖) (Finset.mem_univ i)
    rw [trail_zero, gaussReduced_zero]
    linarith [hrow i]
  | succ m ih =>
    refine le_trans ?_ ih
    rcases lt_or_ge m n with hm | hm
    · rw [gaussReduced_succ A hm]
      exact (rows_step _ ⟨m, hm⟩ fun i _ ↦ rows_dominant A hrow m i).2 i
    · rw [gaussReduced_succ_of_le A hm]
      exact Finset.sum_le_sum_of_subset_of_nonneg trail_succ_subset fun _ _ _ ↦ norm_nonneg _

/-- For a matrix dominant by columns, the trailing entries of column `j` after `m` stages have
norm sum at most `2 ‖a_jj‖`. -/
private theorem cols_sum_le (A : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖) (m : ℕ) (j : Fin n) :
    ∑ i ∈ trail n m, ‖gaussReduced A m i j‖ ≤ 2 * ‖A j j‖ := by
  induction m with
  | zero =>
    have h : ‖A j j‖ + ∑ i ∈ Finset.univ.erase j, ‖A i j‖ = ∑ i, ‖A i j‖ :=
      Finset.add_sum_erase _ (fun i ↦ ‖A i j‖) (Finset.mem_univ j)
    rw [trail_zero, gaussReduced_zero]
    linarith [hcol j]
  | succ m ih =>
    refine le_trans ?_ ih
    rcases lt_or_ge m n with hm | hm
    · rw [gaussReduced_succ A hm]
      exact (cols_step _ ⟨m, hm⟩ fun j _ ↦ cols_dominant A hcol m j).2 j
    · rw [gaussReduced_succ_of_le A hm]
      exact Finset.sum_le_sum_of_subset_of_nonneg trail_succ_subset fun _ _ _ ↦ norm_nonneg _

/-- For a matrix dominant by rows or by columns, every entry of every reduced matrix has norm at
most `2 entryMax A`. -/
private theorem norm_gaussReduced_le_two_mul (A : Matrix (Fin n) (Fin n) K)
    (hdd : (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) ∨
      (∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖)) (m : ℕ) (i j : Fin n) :
    ‖gaussReduced A m i j‖ ≤ 2 * entryMax A := by
  refine (norm_gaussReduced_apply_le A m i j).trans ?_
  set m' := min m (min (i : ℕ) j)
  have hi : m' ≤ i := (min_le_right _ _).trans (min_le_left _ _)
  have hj : m' ≤ j := (min_le_right _ _).trans (min_le_right _ _)
  rcases hdd with hrow | hcol
  · calc ‖gaussReduced A m' i j‖ ≤ ∑ j ∈ trail n m', ‖gaussReduced A m' i j‖ :=
          Finset.single_le_sum (f := fun j ↦ ‖gaussReduced A m' i j‖)
            (fun _ _ ↦ norm_nonneg _) (mem_trail.2 hj)
      _ ≤ 2 * ‖A i i‖ := rows_sum_le A hrow m' i
      _ ≤ 2 * entryMax A := by linarith [norm_le_entryMax A i i]
  · calc ‖gaussReduced A m' i j‖ ≤ ∑ i ∈ trail n m', ‖gaussReduced A m' i j‖ :=
          Finset.single_le_sum (f := fun i ↦ ‖gaussReduced A m' i j‖)
            (fun _ _ ↦ norm_nonneg _) (mem_trail.2 hi)
      _ ≤ 2 * ‖A j j‖ := cols_sum_le A hcol m' j
      _ ≤ 2 * entryMax A := by linarith [norm_le_entryMax A j j]

/-- **Diagonal dominance and growth.** Elimination without pivoting keeps the trailing part of
every reduced matrix of a matrix diagonally dominant by rows dominant by rows, and likewise for
columns; for a matrix dominant by rows or by columns the growth factor is at most `2`. No
nonsingularity is needed. -/
theorem growthFactor_le_two_of_diagDominant (A : Matrix (Fin n) (Fin n) K) :
    ((∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) →
        ∀ k : ℕ, ∀ i : Fin n, k ≤ i →
          ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ k ≤ j).erase i, ‖gaussReduced A k i j‖ ≤
            ‖gaussReduced A k i i‖) ∧
      ((∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖) →
        ∀ k : ℕ, ∀ j : Fin n, k ≤ j →
          ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ k ≤ i).erase j, ‖gaussReduced A k i j‖ ≤
            ‖gaussReduced A k j j‖) ∧
      ((∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) ∨
          (∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖) →
        growthFactor A (fun k ↦ gaussReduced A k) ≤ 2) :=
  ⟨fun h k i _ ↦ rows_dominant A h k i, fun h k j _ ↦ cols_dominant A h k j,
    fun hdd ↦ growthFactor_le fun k ↦ entryMax_le_iff.2 fun i j ↦ by
      exact_mod_cast norm_gaussReduced_le_two_mul A hdd k i j⟩

end Dominance

section Minors

variable {K : Type*} [NormedField K] {n : ℕ}

/-- The rows case of `det_leadingBlock_ne_zero_of_diagDominant`. -/
private theorem det_leadingBlock_ne_zero_of_rows {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) :
    ∀ k (hk : k < n), (leadingBlock A k hk.le).det ≠ 0 := by
  refine (gaussPivot_ne_zero_iff A).1 fun k _ ↦ ?_
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    replace ih : ∀ j < k, gaussPivot A j ≠ 0 := fun j hj ↦ ih j hj (by omega)
    intro hp
    -- a zero pivot makes the whole pivot row of the reduced matrix vanish
    have hdom := rows_dominant A hrow k k
    rw [gaussReduced_apply_self A le_rfl, hp] at hdom
    have hzero : ∀ j, gaussReduced A k k j = 0 := by
      intro j
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact gaussReduced_apply_eq_zero A hjk (Fin.lt_def.1 hjk) (ih j hjk)
      · rw [gaussReduced_apply_self A le_rfl, hp]
      · exact norm_eq_zero.1 <| le_antisymm (le_trans (Finset.single_le_sum
          (f := fun j ↦ ‖gaussReduced A k k j‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_erase.2 ⟨hjk.ne', mem_trail.2 (Fin.le_def.1 hjk.le)⟩)) hdom
          |>.trans_eq norm_zero) (norm_nonneg _)
    refine hA ?_
    rw [← det_gaussReduced A (m := k) fun j hj ↦ ih j (Fin.lt_def.2 (by omega))]
    exact det_eq_zero_of_row_eq_zero k hzero

/-- **Nonzero leading minors.** A nonsingular matrix that is diagonally dominant by rows or by
columns, in the weak sense, has nonzero proper leading principal minors. -/
theorem det_leadingBlock_ne_zero_of_diagDominant {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0)
    (hdd : (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) ∨
      (∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖)) :
    ∀ k (hk : k < n), (leadingBlock A k hk.le).det ≠ 0 := by
  rcases hdd with hrow | hcol
  · exact det_leadingBlock_ne_zero_of_rows hA hrow
  · intro k hk
    -- the transpose is dominant by rows, with the same determinant and transposed leading blocks
    have h := det_leadingBlock_ne_zero_of_rows (A := Aᵀ) (by rwa [det_transpose]) hcol k hk
    rwa [leadingBlock_eq_submatrix, ← transpose_submatrix, det_transpose,
      ← leadingBlock_eq_submatrix] at h

end Minors

/-! ### Positive definite matrices -/

section PosDef

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- After `k` stages of elimination on a positive definite matrix, the trailing block is the Schur
complement `D - C A₁₁⁻¹ Cᴴ` of the leading block `A₁₁` of order `k`, which is positive definite. -/
private theorem posDef_trailingBlock_gaussReduced {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef)
    (k : ℕ) :
    (trailingBlock (gaussReduced A k) k).PosDef ∧
      ∀ l, trailingBlock (gaussReduced A k) k l l ≤ trailingBlock A k l l := by
  rcases le_or_gt k n with hk | hk
  swap
  · -- past the last stage the trailing block is empty
    have : IsEmpty (Fin (n - k)) := by rw [Nat.sub_eq_zero_of_le hk.le]; infer_instance
    exact ⟨.of_isEmpty _, isEmptyElim⟩
  set A₁₁ := A.leadingBlock k hk
  set C : Matrix (Fin (n - k)) (Fin k) 𝕜 :=
    A.submatrix (fun i ↦ ⟨k + i, by omega⟩) (Fin.castLE hk)
  have hlead (j : ℕ) (hj : j ≤ k) : (A.leadingBlock j (hj.trans hk)).det ≠ 0 := by
    rw [leadingBlock_eq_submatrix]
    exact (hA.submatrix (Fin.castLE_injective _)).det_pos.ne'
  have h₁₁ : A₁₁.PosDef := by
    rw [show A₁₁ = A.submatrix (Fin.castLE hk) (Fin.castLE hk) from
      leadingBlock_eq_submatrix A k hk]
    exact hA.submatrix (Fin.castLE_injective hk)
  let _ := invertibleOfIsUnitDet A₁₁ (isUnit_iff_ne_zero.2 (hlead k le_rfl))
  have hS : trailingBlock (gaussReduced A k) k = trailingBlock A k - C * A₁₁⁻¹ * Cᴴ := by
    ext i j
    rw [trailingBlock_apply, gaussReduced_eq_schurComplement A k hk hlead _ _
      (by simp only; omega), Matrix.sub_apply, trailingBlock_apply]
    simp only [C, A₁₁, Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply, submatrix_apply,
      hA.isHermitian.apply]
    rw [Finset.sum_comm]
  -- the block matrix with the trailing block first is positive definite
  let e : Fin (n - k) ⊕ Fin k → Fin n := Sum.elim (fun i ↦ ⟨k + i, by omega⟩) (Fin.castLE hk)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_castLE, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega
  have hM : (fromBlocks (trailingBlock A k) C Cᴴ A₁₁).PosDef := by
    convert hA.submatrix he using 1
    ext (a | a) (b | b) <;> simp [e, C, A₁₁, leadingBlock_apply, hA.isHermitian.apply]
  refine ⟨hS ▸ (posDef_fromBlocks₂₂_iff _ _ h₁₁).1 hM, fun l ↦ ?_⟩
  rw [hS, Matrix.sub_apply, sub_le_self_iff]
  exact (h₁₁.posSemidef.inv.mul_mul_conjTranspose_same C).diag_nonneg

/-- On a positive definite matrix, every entry of every reduced matrix has norm at most
`entryMax A`. -/
private theorem norm_gaussReduced_le_of_posDef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef)
    (m : ℕ) (i j : Fin n) : ‖gaussReduced A m i j‖ ≤ entryMax A := by
  refine (norm_gaussReduced_apply_le A m i j).trans ?_
  set m' := min m (min (i : ℕ) j)
  have hi : m' ≤ i := (min_le_right _ _).trans (min_le_left _ _)
  have hj : m' ≤ j := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hpd, hdiag⟩ := posDef_trailingBlock_gaussReduced hA m'
  have hentry := hpd.posSemidef.norm_le_of_norm_apply_self_le (C := entryMax A) (fun l ↦ ?_)
    ⟨i - m', by omega⟩ ⟨j - m', by omega⟩
  · simpa only [trailingBlock_apply, Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj] using hentry
  · have h0 := hpd.diag_pos (i := l)
    have hle : ‖trailingBlock (gaussReduced A m') m' l l‖ ≤ ‖trailingBlock A m' l l‖ := by
      refine (RCLike.ofReal_le_ofReal (K := 𝕜)).1 ?_
      rw [RCLike.norm_of_nonneg' h0.le, RCLike.norm_of_nonneg' (h0.le.trans (hdiag l))]
      exact hdiag l
    rw [trailingBlock_apply A] at hle
    exact hle.trans (norm_le_entryMax A _ _)

/-- **Positive definite matrices.** For a positive definite matrix of order `n ≥ 1`, after `k ≤ n`
stages of elimination without pivoting the trailing block of order `n - k`,
`trailingBlock (gaussReduced A k) k`, is positive definite, and the growth factor is `1`. -/
theorem growthFactor_eq_one_of_posDef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef)
    (hn : 0 < n) :
    (∀ k ≤ n, (trailingBlock (gaussReduced A k) k).PosDef) ∧
      growthFactor A (fun k ↦ gaussReduced A k) = 1 := by
  refine ⟨fun k _ ↦ (posDef_trailingBlock_gaussReduced hA k).1,
    growthFactor_eq_one (by simp) ?_ fun k ↦ entryMax_le_iff.2 fun i j ↦ ?_⟩
  · intro h
    have h0 := (hA.diag_pos (i := ⟨0, hn⟩)).ne'
    exact h0 (by simpa using congrFun (congrFun (entryMax_eq_zero_iff.1 h) ⟨0, hn⟩) ⟨0, hn⟩)
  · exact_mod_cast norm_gaussReduced_le_of_posDef hA k i j

end PosDef

end Matrix
