/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.Matrix.Determinant.Column
public import TauCeti.LinearAlgebra.Matrix.Manin
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.AdjacentSwap.Closure

/-!
# Column determinants of Manin matrices

The column determinant `Matrix.columnDet` of a matrix over a noncommutative ring is alternating in
the rows, but not in the columns. For a Manin matrix (`Matrix.IsManin`) it is alternating in the
columns too, because the ordered `2 × 2` minors in two adjacent columns change sign when the columns
are exchanged. This gives a left adjugate `Matrix.columnAdjugate`, whose entries are the column
determinants of `M` with a column replaced by a standard basis vector, and Cramer's rule
`adj(M) * M = det(M) • 1`.

Applied to the Manin matrix `X + M` over `R[X]`, where `X` is a central variable, Cramer's rule
yields the **Newton identities**: if `P = det (X + M) = ∑ⱼ Pⱼ Xʲ`, then

`j • Pⱼ = ∑ᵢ (-1)ⁱ Pⱼ₊ᵢ tr (Mⁱ)`

for all `j`, where the coefficients of `P` stand to the left of the traces. For `j = 0` this is the
trace of the Cayley--Hamilton theorem.

## Main definitions

* `Matrix.columnAdjugate`: the matrix of the column determinants with a column replaced by a
  standard basis vector.

## Main results

* `Matrix.IsManin.columnDet_permute'`, `Matrix.IsManin.columnDet_eq_zero_of_column_eq`: the
  column determinant of a Manin matrix is alternating in the columns. In particular this holds for a
  matrix with pairwise-commuting entries (`Matrix.isManin_of_forall_commute`).
* `Matrix.IsManin.columnAdjugate_mul`: Cramer's rule for Manin matrices.
* `Matrix.IsManin.sum_coeff_columnDet_smul_pow_eq_zero`: the Cayley--Hamilton theorem for
  Manin matrices.
* `Matrix.IsManin.nsmul_coeff_columnDet_eq_sum`: the Newton identities for Manin matrices.

## References

* A. Chervov, G. Falqui, *Manin matrices and Talalaev's formula*, J. Phys. A 41 (2008), 194006.
* A. Chervov, G. Falqui, V. Rubtsov, *Algebraic properties of Manin matrices 1*,
  Adv. in Appl. Math. 43 (2009), 239–315, for Cramer's rule, the Cayley--Hamilton theorem and the
  Newton identities.
-/

public section

open Equiv Equiv.Perm Finset

namespace Matrix

variable {R : Type*} [Ring R] {n : ℕ}

/-! ### The column determinant is alternating in the columns -/

namespace IsManin

variable {M : Matrix (Fin n) (Fin n) R}

private theorem columnDet_submatrix_swap {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : M.IsManin) (i : Fin n) :
    (M.submatrix id (swap i.castSucc i.succ)).columnDet = -M.columnDet := by
  rw [← neg_one_smul ℤ]
  refine columnDet_eq_zsmul_of_adjacent _ _ _ (i := i.castSucc) (j := i.succ) (by simp)
    (fun r k hi hj ↦ by simp [swap_apply_of_ne_of_ne hi hj]) fun r s _ ↦ ?_
  have h := hM.cross r i.castSucc s i.succ
  simp only [submatrix_apply, id_eq, swap_apply_left, swap_apply_right, neg_one_smul]
  linear_combination (norm := abel) h

/-- **Permuting the columns of a Manin matrix** multiplies its column determinant by the sign of the
permutation. -/
theorem columnDet_permute' (hM : M.IsManin) (e : Perm (Fin n)) :
    (M.submatrix id e).columnDet = sign e • M.columnDet := by
  cases n with
  | zero => simp [Subsingleton.elim e 1]
  | succ n =>
    simpa using TauCeti.apply_comp_eq_sign_smul_of_comp_swap
      (f := fun v ↦ (M.submatrix id v).columnDet)
      (fun v i ↦ by simpa using (hM.submatrix id v).columnDet_submatrix_swap i) e id

/-- The column determinant of a submatrix of a Manin matrix vanishes whenever its column index map
is not injective. -/
theorem columnDet_submatrix_eq_zero_of_not_injective {m k : Type*} {M : Matrix m k R}
    (hM : M.IsManin) (a : Fin n → m) {s : Fin n → k} (hs : ¬ Function.Injective s) :
    (M.submatrix a s).columnDet = 0 := by
  cases n with
  | zero => exact absurd (Function.injective_of_subsingleton s) hs
  | succ n =>
    refine TauCeti.apply_eq_zero_of_not_injective_of_comp_swap
      (f := fun v ↦ (M.submatrix a v).columnDet)
      (fun v i ↦ by simpa using (hM.submatrix a v).columnDet_submatrix_swap i) (fun v i hv ↦ ?_) hs
    refine (columnDet_eq_zsmul_of_adjacent _ (M.submatrix a v) 0 (i := i.castSucc) (j := i.succ)
      (by simp) (fun _ _ _ _ ↦ rfl) fun r s _ ↦ ?_).trans (zero_smul _ _)
    simp only [submatrix_apply, ← hv, zero_smul, (hM.commute_col (a r) (a s) _).eq, sub_self]

/-- **The column determinant of a Manin matrix with two equal columns vanishes.** -/
theorem columnDet_eq_zero_of_column_eq (hM : M.IsManin) {i j : Fin n} (hij : i ≠ j)
    (h : ∀ r, M r i = M r j) : M.columnDet = 0 := by
  have hsub : M.submatrix id (Function.update id i j) = M := by
    ext r s
    by_cases hs : s = i <;> simp [hs, h]
  rw [← hsub]
  exact hM.columnDet_submatrix_eq_zero_of_not_injective id fun hinj ↦
    hij (hinj (by simp [hij.symm]))

end IsManin

/-! ### Cramer's rule -/

/-- **The left adjugate** of a matrix over a noncommutative ring for the column determinant: its
entry `(k, i)` is the column determinant of the matrix with column `k` replaced by the `i`-th
standard basis vector. For a Manin matrix `M` it satisfies `adj(M) * M = det(M) • 1`
(`Matrix.IsManin.columnAdjugate_mul`). -/
def columnAdjugate (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  of fun k i ↦ (M.updateCol k (Pi.single i 1)).columnDet

/-- The entries of the left adjugate are column determinants. -/
theorem columnAdjugate_apply (M : Matrix (Fin n) (Fin n) R) (k i : Fin n) :
    M.columnAdjugate k i = (M.updateCol k (Pi.single i 1)).columnDet :=
  (rfl)

/-- Over a commutative ring the left adjugate is the adjugate. -/
@[simp]
theorem columnAdjugate_eq_adjugate {S : Type*} [CommRing S] (M : Matrix (Fin n) (Fin n) S) :
    M.columnAdjugate = M.adjugate := by
  ext k i
  rw [columnAdjugate_apply, columnDet_eq_det, ← cramer_apply, cramer_eq_adjugate_mulVec]
  simp

namespace IsManin

variable {M : Matrix (Fin n) (Fin n) R}

/-- **Linearity of the column determinant in a column.** If replacing the column `k` of a matrix `M`
by `v` gives a Manin matrix, then its column determinant is `∑ᵢ adj(M)ₖᵢ vᵢ`. The matrix `M` itself
need not be a Manin matrix. -/
theorem columnDet_updateCol {k : Fin n} {v : Fin n → R} (hv : (M.updateCol k v).IsManin) :
    (M.updateCol k v).columnDet = ∑ i, M.columnAdjugate k i * v i := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    let e := swap k (Fin.last n)
    -- Move the column `k` to the end, and expand along it.
    let c (i : Fin (n + 1)) : R := (sign e : ℤ) • (-1 : ℤ) ^ (n - i.val) •
      ((M.submatrix id e).submatrix i.succAbove Fin.castSucc).columnDet
    have hexp {w : Fin (n + 1) → R} (hw : (M.updateCol k w).IsManin) :
        (M.updateCol k w).columnDet = ∑ i, c i * w i := by
      have h := hw.columnDet_permute' e
      have hminor (i : Fin (n + 1)) : ((M.updateCol k w).submatrix id e).submatrix i.succAbove
          Fin.castSucc = (M.submatrix id e).submatrix i.succAbove Fin.castSucc := by
        ext r s
        have hs : e s.castSucc ≠ k := fun hs ↦ s.castSucc_lt_last.ne <| by
          rw [← e.injective.eq_iff, hs, swap_apply_right]
        simp [updateCol_ne hs]
      rw [columnDet_succ_column_last] at h
      simp only [hminor, submatrix_apply, id_eq, e, swap_apply_right, updateCol_self] at h
      have h' := congrArg (fun x ↦ (sign e : ℤ) • x) h
      simp only [Units.smul_def, smul_smul, e, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul] at h'
      rw [← h', Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [c, e, smul_mul_assoc]
    have hc (i : Fin (n + 1)) : c i = M.columnAdjugate k i := by
      have hw : (M.updateCol k (Pi.single i 1)).IsManin := by
        rw [← M.updateCol_idem k v]
        have h (j : Fin (n + 1)) (x : R) : Commute ((Pi.single i 1 : Fin (n + 1) → R) j) x := by
          rw [Pi.single_apply]
          split_ifs
          exacts [Commute.one_left x, Commute.zero_left x]
        exact hv.updateCol k (fun _ _ ↦ h _ _) fun _ _ _ _ ↦ h _ _
      rw [columnAdjugate_apply, hexp hw]
      simp [Pi.single_apply]
    simp only [hexp hv, hc]

/-- **Cramer's rule for Manin matrices**: `adj(M) * M = det(M) • 1`. -/
theorem columnAdjugate_mul (hM : M.IsManin) :
    M.columnAdjugate * M = scalar (Fin n) M.columnDet := by
  ext k j
  -- The matrix with column `k` replaced by column `j` is a submatrix with a repeated column.
  have hsub : M.updateCol k (fun i ↦ M i j) = M.submatrix id (Function.update id k j) := by
    ext r s
    by_cases hs : s = k <;> simp [hs]
  have hk : (M.updateCol k fun i ↦ M i j).IsManin := hsub ▸ hM.submatrix _ _
  have h := hk.columnDet_updateCol
  rw [Matrix.mul_apply, ← h, scalar_apply, diagonal_apply]
  split_ifs with hkj
  · subst hkj
    rw [updateCol_eq_self]
  · refine hk.columnDet_eq_zero_of_column_eq hkj fun r ↦ ?_
    rw [updateCol_self, updateCol_ne (Ne.symm hkj)]

end IsManin

/-! ### The Newton identities -/

section Newton

open Polynomial

variable (M : Matrix (Fin n) (Fin n) R)

/-- The derivative of `det (X + M)` is the trace of the left adjugate of `X + M`. -/
theorem derivative_columnDet_scalar_X_add :
    derivative (scalar (Fin n) X + M.map C).columnDet =
      (scalar (Fin n) X + M.map C).columnAdjugate.trace := by
  rw [← LinearMap.toAddMonoidHom_coe,
    AddMonoidHom.map_columnDet_of_leibniz _ (fun a b ↦ by simp [derivative_mul])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diag_apply, columnAdjugate_apply]
  congr 2
  ext i : 1
  by_cases h : i = k <;> simp [h]

private theorem natDegree_scalar_X_add_apply_le (i j : Fin n) :
    ((scalar (Fin n) X + M.map C : Matrix (Fin n) (Fin n) R[X]) i j).natDegree ≤ 1 := by
  rw [Matrix.add_apply, map_apply, scalar_apply, diagonal_apply]
  split_ifs <;> compute_degree!

/-- The polynomial `det (X + M)` of a matrix of order `n` has degree at most `n`. -/
theorem natDegree_columnDet_scalar_X_add_le :
    (scalar (Fin n) X + M.map C).columnDet.natDegree ≤ n :=
  (natDegree_columnDet_le (natDegree_scalar_X_add_apply_le M)).trans (by simp)

namespace IsManin

variable {M}

local notation "P" => columnDet (scalar (Fin n) X + Matrix.map M C)

/-- The coefficients of the left adjugate of `X + M`, with the index shifted by one. -/
private noncomputable def adjugateCoeff (M : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 0
  | j + 1 => (scalar (Fin n) X + M.map C).columnAdjugate.map fun p ↦ p.coeff j

private theorem adjugateCoeff_succ_apply (j : ℕ) (k i : Fin n) :
    adjugateCoeff M (j + 1) k i =
      ((scalar (Fin n) X + M.map C).updateCol k (Pi.single i 1)).columnDet.coeff j := by
  rw [adjugateCoeff, map_apply, columnAdjugate_apply]

/-- The coefficients of Cramer's rule for `X + M`. -/
private theorem adjugateCoeff_add_mul (hM : M.IsManin) (j : ℕ) :
    adjugateCoeff M j + adjugateCoeff M (j + 1) * M = scalar (Fin n) ((P).coeff j) := by
  have hN : (scalar (Fin n) X + M.map C : Matrix (Fin n) (Fin n) R[X]).IsManin :=
    (hM.map C).scalar_add fun _ _ ↦ X_mul
  have h := hN.columnAdjugate_mul
  ext k i
  have hki := congrArg (fun p : R[X] ↦ p.coeff j) (congrFun (congrFun h k) i)
  rw [Matrix.mul_add, Matrix.add_apply, coeff_add] at hki
  have hP : (scalar (Fin n) P k i).coeff j = scalar (Fin n) ((P).coeff j) k i := by
    simp only [scalar_apply, diagonal_apply]
    split_ifs <;> simp
  rw [← hP, ← hki, Matrix.add_apply]
  congr 1
  · cases j <;> simp [adjugateCoeff, coeff_mul_X]
  · simp [adjugateCoeff, Matrix.mul_apply]

/-- The partial sums of the powers of `M` weighted by the coefficients of `det (X + M)`. -/
private theorem sum_range_coeff_smul_pow (hM : M.IsManin) (j N : ℕ) :
    ∑ i ∈ range N, (-1 : ℤ) ^ i • ((P).coeff (j + i) • M ^ i) =
      adjugateCoeff M j - (-1 : ℤ) ^ N • (adjugateCoeff M (j + N) * M ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (P).coeff (j + N) • M ^ N = adjugateCoeff M (j + N) * M ^ N +
        adjugateCoeff M (j + (N + 1)) * M ^ (N + 1) := by
      rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.add_mul, ← add_assoc, hM.adjugateCoeff_add_mul,
        smul_eq_diagonal_mul, ← scalar_apply]
    rw [sum_range_succ, ih, h, pow_succ (-1 : ℤ)]
    simp only [mul_neg, mul_one, neg_smul, smul_add]
    abel

/-- The powers of `M` weighted by the coefficients of `det (X + M)` from the index `j` on add up to
the coefficient of index `j - 1` of the left adjugate of `X + M`. -/
private theorem sum_coeff_smul_pow (hM : M.IsManin) (j : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i • ((P).coeff (j + i) • M ^ i) = adjugateCoeff M j := by
  have hz : (P).coeff (j + (n + 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_columnDet_scalar_X_add_le M).trans_lt (by omega))
  have hadj : adjugateCoeff M (j + (n + 2)) = 0 := by
    ext k i
    rw [← add_assoc j (n + 1) 1, adjugateCoeff_succ_apply, Matrix.zero_apply]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (natDegree_columnDet_le (d := fun _ ↦ 1) fun r s ↦ ?_) (by simp; omega))
    rw [updateCol_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact natDegree_scalar_X_add_apply_le M r s
  have h := hM.sum_range_coeff_smul_pow j (n + 2)
  rwa [sum_range_succ, hz, zero_smul, smul_zero, add_zero, hadj, Matrix.zero_mul, smul_zero,
    sub_zero] at h

/-- **The Cayley--Hamilton theorem for Manin matrices**: if `det (X + M) = ∑ᵢ Pᵢ Xⁱ`, then
`∑ᵢ (-1)ⁱ Pᵢ Mⁱ = 0`. -/
theorem sum_coeff_columnDet_smul_pow_eq_zero (hM : M.IsManin) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i • ((P).coeff i • M ^ i) = 0 := by
  simpa [adjugateCoeff] using hM.sum_coeff_smul_pow 0

/-- **The Newton identities for Manin matrices**: if `det (X + M) = ∑ᵢ Pᵢ Xⁱ`, then
`j Pⱼ = ∑ᵢ (-1)ⁱ Pⱼ₊ᵢ tr (Mⁱ)`. The coefficients are on the left of the traces. -/
theorem nsmul_coeff_columnDet_eq_sum (hM : M.IsManin) (j : ℕ) :
    j • (P).coeff j =
      ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i • ((P).coeff (j + i) * (M ^ i).trace) := by
  have h := congrArg trace (hM.sum_coeff_smul_pow j)
  simp only [trace_sum, trace_smul, smul_eq_mul] at h
  rw [h]
  cases j with
  | zero => simp [adjugateCoeff]
  | succ j =>
    have hd := congrArg (fun p ↦ p.coeff j) (derivative_columnDet_scalar_X_add M)
    simp only [coeff_derivative, trace, finsetSum_coeff] at hd
    rw [nsmul_eq_mul, (Nat.cast_commute _ _).eq, Nat.cast_succ, hd]
    simp [adjugateCoeff, trace]

end IsManin

end Newton

end Matrix
