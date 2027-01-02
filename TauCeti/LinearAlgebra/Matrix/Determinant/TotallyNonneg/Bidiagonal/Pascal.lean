/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Bidiagonal.Factorization

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Data.List.OfFn

/-!
# The bidiagonal factorization of the Pascal matrices

The lower triangular Pascal matrix `(C(i, j))` is the product of the lower elementary bidiagonal
matrices along the word `Matrix.imaxWord n` with all parameters equal to `1`. With all parameters
equal to `t` the product is `(C(i, j) t ^ (i - j))`. The upper product is its transpose. By
Vandermonde's identity `∑ₖ C(i, k) C(j, k) = C(i + j, i)`, the product `Matrix.imaxProduct` with all
parameters equal to `1` is therefore the symmetric Pascal matrix `(C(i + j, i))`. As positive
parameters give totally positive matrices, every minor of the symmetric Pascal matrix is positive.

## Main results

* `Matrix.lowerBidiagProd_imaxWord_map_const`, `Matrix.upperBidiagProd_imaxWord_map_const`: the
  products along `Matrix.imaxWord n` with constant parameter `t` are the scaled triangular Pascal
  matrices.
* `Matrix.imaxProduct_one`: the product with all parameters equal to `1` is the symmetric Pascal
  matrix.
* `Matrix.isTotallyPos_choose_add`: the symmetric Pascal matrix, indexed by `ℕ`, is totally
  positive.

## References

* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33.
-/

public section

namespace Matrix

/-- The pairs for the word of order `n + 1` with a constant parameter are the shifted pairs for the
word of order `n`, followed by those for the last block. -/
private theorem imaxWord_succ_map_const {α : Type*} (n : ℕ) (t : α) :
    (imaxWord (n + 1)).map (fun i ↦ (i, t)) =
      ((imaxWord n).map fun i ↦ (i, t)).map (Prod.map Fin.succ id) ++
        List.ofFn fun i ↦ (i, t) := by
  simp [imaxWord_succ, List.ofFn_eq_map, Function.comp_def, -List.ofFn_succ]

section CommRing

variable {R : Type*} [CommRing R]

/-- Pascal's rule for the entries `C(a, b) t ^ (a - b)`. -/
private theorem choose_mul_pow_sub_add (a b : ℕ) (t : R) :
    (a.choose b : R) * t ^ (a - b) + a.choose (b + 1) * t ^ (a - (b + 1)) * t =
      (a + 1).choose (b + 1) * t ^ (a + 1 - (b + 1)) := by
  rcases le_or_gt a b with h | h
  · simp [Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h)]
  · rw [mul_assoc, ← pow_succ, Nat.choose_succ_succ, Nat.add_sub_add_right,
      show a - (b + 1) + 1 = a - b by omega]
    push_cast
    ring

/-- The product of the lower elementary bidiagonal matrices along `Matrix.imaxWord n` with all
parameters equal to `t` is the scaled lower triangular Pascal matrix `(C(i, j) t ^ (i - j))`. -/
theorem lowerBidiagProd_imaxWord_map_const (n : ℕ) (t : R) :
    lowerBidiagProd ((imaxWord n).map fun i ↦ (i, t)) =
      of fun i j : Fin (n + 1) ↦ ((i : ℕ).choose j : R) * t ^ ((i : ℕ) - j) := by
  induction n with
  | zero =>
    ext i j
    simp [Fin.fin_one_eq_zero]
  | succ n ih =>
    rw [imaxWord_succ_map_const, lowerBidiagProd_append, lowerBidiagProd_map_succ, ih]
    ext i j
    cases j using Fin.lastCases with
    | last =>
      rw [mul_lowerBidiagProd_apply_last, ← Fin.succ_last]
      cases i using Fin.cases with
      | zero => rw [cornerBlockSucc_zero_succ]; simp
      | succ i =>
        rw [cornerBlockSucc_succ_succ]
        simp [Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le i.is_le)]
    | cast j =>
      rw [mul_lowerBidiagProd_ofFn_apply_castSucc]
      cases i using Fin.cases with
      | zero =>
        rw [cornerBlockSucc_zero_succ]
        cases j using Fin.cases with
        | zero => simp
        | succ j => rw [Fin.castSucc_succ, cornerBlockSucc_zero_succ]; simp
      | succ i =>
        rw [cornerBlockSucc_succ_succ]
        cases j using Fin.cases with
        | zero => simp [pow_succ]
        | succ j =>
          rw [Fin.castSucc_succ, cornerBlockSucc_succ_succ]
          simpa using choose_mul_pow_sub_add (i : ℕ) j t

/-- The product of the upper elementary bidiagonal matrices along `Matrix.imaxWord n` with all
parameters equal to `t` is the scaled upper triangular Pascal matrix `(C(j, i) t ^ (j - i))`. -/
theorem upperBidiagProd_imaxWord_map_const (n : ℕ) (t : R) :
    upperBidiagProd ((imaxWord n).map fun i ↦ (i, t)) =
      of fun i j : Fin (n + 1) ↦ ((j : ℕ).choose i : R) * t ^ ((j : ℕ) - i) := by
  induction n with
  | zero =>
    ext i j
    simp [Fin.fin_one_eq_zero]
  | succ n ih =>
    rw [imaxWord_succ_map_const, upperBidiagProd_append, upperBidiagProd_map_succ, ih]
    ext i j
    induction j using Fin.induction with
    | zero =>
      rw [mul_upperBidiagProd_apply_zero]
      cases i using Fin.cases <;> simp
    | succ j ihj =>
      rw [mul_upperBidiagProd_ofFn_apply_succ, ihj]
      cases i using Fin.cases with
      | zero => simp [pow_succ']
      | succ i =>
        rw [cornerBlockSucc_succ_succ, mul_comm t]
        simpa using choose_mul_pow_sub_add (j : ℕ) i t

/-- The product `Matrix.imaxProduct` with all parameters equal to `1` is the symmetric Pascal matrix
`(C(i + j, i))`. -/
theorem imaxProduct_one (n : ℕ) : imaxProduct (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) =
    of fun i j : Fin (n + 1) ↦ (((i : ℕ) + j).choose i : R) := by
  have hzip : (imaxWord n).zip (List.ofFn fun _ : Fin (imaxWord n).length ↦ (1 : R)) =
      (imaxWord n).map fun i ↦ (i, 1) := by
    rw [List.zip_ofFn_eq_map_finRange]
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [imaxProduct_def, hzip, lowerBidiagProd_imaxWord_map_const, upperBidiagProd_imaxWord_map_const]
  ext i j
  have hsum : ((i : ℕ) + j).choose i = ∑ k : Fin (n + 1), (i : ℕ).choose k * (j : ℕ).choose k := by
    rw [Fin.sum_univ_eq_sum_range fun k ↦ (i : ℕ).choose k * (j : ℕ).choose k,
      Finset.eventually_constant_sum (fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt hk]) i.isLt,
      add_comm, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), mul_comm]
  simp [Matrix.mul_apply, hsum]

end CommRing

section OrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [Nontrivial R]

/-- **The symmetric Pascal matrix is totally positive**: every minor of `(C(i + j, i))`, for
`i, j ∈ ℕ`, with strictly increasing rows and columns is positive. -/
theorem isTotallyPos_choose_add :
    (of fun i j : ℕ ↦ ((i + j).choose i : R)).IsTotallyPos := by
  refine isTotallyPos_iff.2 fun k rows cols hrows hcols ↦ ?_
  -- The minor is one of a finite Pascal matrix over `ℤ`.
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, rows i < n + 1 ∧ cols i < n + 1 := by
    refine ⟨Finset.univ.sup rows ⊔ Finset.univ.sup cols, fun i ↦ ?_⟩
    have := Finset.le_sup (f := rows) (Finset.mem_univ i)
    have := Finset.le_sup (f := cols) (Finset.mem_univ i)
    omega
  have hpos := (isTotallyPos_imaxProduct (R := ℤ) (n := n) (s := fun _ ↦ 1) (d := fun _ ↦ 1)
    (u := fun _ ↦ 1) (by simp) (by simp) (by simp)).det_submatrix_pos
      (rows := fun i ↦ ⟨rows i, (hn i).1⟩) (cols := fun i ↦ ⟨cols i, (hn i).2⟩)
      (fun _ _ h ↦ hrows h) (fun _ _ h ↦ hcols h)
  rw [imaxProduct_one] at hpos
  rw [← Int.cast_pos (R := R), Int.cast_det] at hpos
  convert hpos using 2
  ext i j
  simp

end OrderedRing

/-! ### Examples -/

/-- The symmetric Pascal matrix of order three. -/
example : imaxProduct (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) =
    !![(1 : ℤ), 1, 1; 1, 2, 3; 1, 3, 6] := by
  rw [imaxProduct_one]
  decide

end Matrix
