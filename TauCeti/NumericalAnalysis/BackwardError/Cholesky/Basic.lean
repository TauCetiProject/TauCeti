/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumericalAnalysis.BackwardError.Residual

/-!
# Backward error of Cholesky factorization

The Cholesky factorization `A = Rᵀ R` of a symmetric positive-definite matrix computes
the upper triangular factor `R` column by column. For `i < j`,
`rᵢⱼ = (aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ) / rᵢᵢ`, and
`rⱼⱼ = √(aⱼⱼ - ∑_{p<j} rₚⱼ²)`. In floating-point arithmetic each residual is a computed residual
in the sense of `TauCeti.IsComputedResidual` (rounded products, additions in any order), each
quotient one more rounding, and each square root a rounding of the exact square root of a
positive computed residual (`TauCeti.IsRoundedCholesky`).

For symmetric `A` and `(n + 1) u < 1`, the computed factor is the exact factor of a nearby
matrix for any summation order. The bound is `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` entrywise
(`TauCeti.IsRoundedCholesky.abs_residual_le`). For `i < j` the formula for `rᵢⱼ` is the residual
quotient `rᵢᵢ rᵢⱼ (1 + η) = aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ (1 + θₚ)` with `|η|, |θₚ| ≤ γ_(i+1)`
(`TauCeti.IsComputedResidualQuotient.exists_eq`). For `i = j`, the residual
`s (1 + η) = aⱼⱼ - ∑_{p<j} rₚⱼ² (1 + θₚ)` with `|η|, |θₚ| ≤ γ_j` and `rⱼⱼ = √s (1 + δ)` give
`aⱼⱼ = rⱼⱼ² (1 + η) (1 + δ)⁻² + ∑_{p<j} rₚⱼ² (1 + θₚ)`, whose factor on `rⱼⱼ²` is within
`γ_(j+2) ≤ γ_(n+1)` of `1`. The entries below the diagonal follow by symmetry.

## Main definitions

* `TauCeti.IsRoundedCholeskyUpTo rnd u A R k`: the entries of `R` on and above the diagonal in the
  columns `j < k`, and strictly above the diagonal in column `k`, are computed Cholesky entries.
* `TauCeti.IsRoundedCholesky rnd u A R`: `R` is a computed Cholesky factor of `A`.

## Main results

* `TauCeti.IsRoundedCholeskyUpTo.unitRoundoff_nonneg`,
  `TauCeti.IsRoundedCholesky.unitRoundoff_nonneg`: a computed pivot forces `0 ≤ u`.
* `TauCeti.IsRoundedCholeskyUpTo.diag_pos`: computed diagonal entries are positive for `u < 1`.
* `TauCeti.IsRoundedCholeskyUpTo.mul_sum_col_sq_le`,
  `TauCeti.IsRoundedCholeskyUpTo.sum_col_sq_le`, and their `TauCeti.IsRoundedCholesky` forms:
  columnwise diagonal bounds `(1 - γ_(n+1)) ∑ᵢ r̂ᵢⱼ² ≤ aⱼⱼ` and `∑ᵢ r̂ᵢⱼ² ≤ aⱼⱼ / (1 - γ_(n+1))`,
  without assuming symmetry of `A`.
* `TauCeti.IsRoundedCholesky.abs_residual_le`: **backward error of Cholesky factorization**,
  for symmetric `A` and `(n + 1) u < 1`, `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.3, equation (10.5), p. 206.

The definition of a rounded Cholesky factor and the statement of its backward error are adapted
from `IsRoundedCholesky` and `IsRoundedCholesky.abs_residual_le` in B. Braams, `lean-NASC`, file
`NASC/DirectMethods/BackwardError.lean` (<https://github.com/bjbraams/lean-NASC>), which fixes the
summation order; here the inner sums are computed residuals in any order.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {n : ℕ}

/-- The entries of `R` on and above the diagonal in the columns `j < k`, and strictly above the
diagonal in column `k`, are computed by the Cholesky formulas with inner sums in any order: `rᵢⱼ`
(`i < j`) is a computed residual quotient `(aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ) / rᵢᵢ`, and `rⱼⱼ` is a rounded
square root of a positive computed residual `aⱼⱼ - ∑_{p<j} rₚⱼ²`. Nothing is required of the
entries below the diagonal. -/
def IsRoundedCholeskyUpTo (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) : Prop :=
  (∀ i j : Fin n, i < j → (j : ℕ) ≤ k → IsComputedResidualQuotient rnd u (A i j)
      (fun p : Fin i ↦ R (Fin.castLE i.isLt.le p) i) (fun p ↦ R (Fin.castLE i.isLt.le p) j)
      (R i i) (R i j)) ∧
    ∀ j : Fin n, (j : ℕ) < k → ∃ s, IsComputedResidual rnd u (A j j)
      (fun p : Fin j ↦ R (Fin.castLE j.isLt.le p) j) (fun p ↦ R (Fin.castLE j.isLt.le p) j) s ∧
      0 < s ∧ HasRelativeError u (Real.sqrt s) (R j j)

/-- Unfolding `IsRoundedCholeskyUpTo`. -/
theorem isRoundedCholeskyUpTo_iff {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ}
    {k : ℕ} :
    IsRoundedCholeskyUpTo rnd u A R k ↔
      (∀ i j : Fin n, i < j → (j : ℕ) ≤ k → IsComputedResidualQuotient rnd u (A i j)
          (fun p : Fin i ↦ R (Fin.castLE i.isLt.le p) i) (fun p ↦ R (Fin.castLE i.isLt.le p) j)
          (R i i) (R i j)) ∧
        ∀ j : Fin n, (j : ℕ) < k → ∃ s, IsComputedResidual rnd u (A j j)
          (fun p : Fin j ↦ R (Fin.castLE j.isLt.le p) j)
          (fun p ↦ R (Fin.castLE j.isLt.le p) j) s ∧
          0 < s ∧ HasRelativeError u (Real.sqrt s) (R j j) :=
  Iff.rfl

/-- `R` is a computed Cholesky factor of `A`: upper triangular, all columns computed, every
square root of a positive argument. -/
def IsRoundedCholesky (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.IsUpperTriangular ∧ IsRoundedCholeskyUpTo rnd u A R n

/-- Unfolding `IsRoundedCholesky`. -/
theorem isRoundedCholesky_iff {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ} :
    IsRoundedCholesky rnd u A R ↔ R.IsUpperTriangular ∧ IsRoundedCholeskyUpTo rnd u A R n :=
  Iff.rfl

variable {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}

/-- Before the first pivot there are no entries to compute. -/
@[simp]
theorem isRoundedCholeskyUpTo_zero : IsRoundedCholeskyUpTo rnd u A R 0 := by
  rw [isRoundedCholeskyUpTo_iff]
  constructor
  · intro i j hij hj
    omega
  · intro j hj
    omega

/-- Each step computes the pivot in column `k` and the strict upper part of column `k + 1`,
when those columns exist. -/
theorem isRoundedCholeskyUpTo_succ_iff :
    IsRoundedCholeskyUpTo rnd u A R (k + 1) ↔ IsRoundedCholeskyUpTo rnd u A R k ∧
      (∀ j : Fin n, (j : ℕ) = k → ∃ s, IsComputedResidual rnd u (A j j)
        (fun p : Fin j ↦ R (Fin.castLE j.isLt.le p) j)
        (fun p ↦ R (Fin.castLE j.isLt.le p) j) s ∧
        0 < s ∧ HasRelativeError u (Real.sqrt s) (R j j)) ∧
      ∀ i j : Fin n, i < j → (j : ℕ) = k + 1 → IsComputedResidualQuotient rnd u (A i j)
        (fun p : Fin i ↦ R (Fin.castLE i.isLt.le p) i) (fun p ↦ R (Fin.castLE i.isLt.le p) j)
        (R i i) (R i j) := by
  rw [isRoundedCholeskyUpTo_iff, isRoundedCholeskyUpTo_iff]
  constructor
  · rintro ⟨hoff, hd⟩
    exact ⟨⟨fun i j hij hj ↦ hoff i j hij (by omega), fun j hj ↦ hd j (by omega)⟩,
      fun j hj ↦ hd j (by omega), fun i j hij hj ↦ hoff i j hij (by omega)⟩
  · rintro ⟨⟨hoff, hd⟩, hpivot, hnext⟩
    constructor
    · intro i j hij hj
      rcases hj.lt_or_eq with hj | hj
      · exact hoff i j hij (by omega)
      · exact hnext i j hij hj
    · intro j hj
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj | hj
      · exact hd j hj
      · exact hpivot j hj

namespace IsRoundedCholeskyUpTo

/-- A partial Cholesky run with a computed pivot has a nonnegative unit roundoff, because each
computed diagonal entry is a rounded square root under the standard model. -/
theorem unitRoundoff_nonneg (h : IsRoundedCholeskyUpTo rnd u A R k) {i : Fin n}
    (hi : (i : ℕ) < k) : 0 ≤ u := by
  obtain ⟨-, hd⟩ := isRoundedCholeskyUpTo_iff.mp h
  obtain ⟨_, -, -, herr⟩ := hd i hi
  exact herr.nonneg

/-- Each pivot already computed is positive when `u < 1`. -/
theorem diag_pos (h : IsRoundedCholeskyUpTo rnd u A R k) (hu : u < 1) {i : Fin n}
    (hi : (i : ℕ) < k) : 0 < R i i := by
  obtain ⟨s, -, hs, herr⟩ := (isRoundedCholeskyUpTo_iff.mp h).2 i hi
  obtain ⟨δ, hδ, hR⟩ := hasRelativeError_iff.mp herr
  rw [hR]
  exact mul_pos (Real.sqrt_pos.2 hs) (by linarith [(abs_le.1 hδ).1])

/-- The backward error bound holds on and above the diagonal through column `k`, excluding
the pivot in column `k`, provided `(n + 1) u < 1` and column `i` of `R` vanishes below the
diagonal. -/
theorem abs_residual_le_of_le (h : IsRoundedCholeskyUpTo rnd u A R k)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) {i j : Fin n} (hT : ∀ p, i < p → R p i = 0) (hij : i ≤ j)
    (hi : (i : ℕ) < k) (hj : (j : ℕ) ≤ k) :
    |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  obtain ⟨hoff, hd⟩ := isRoundedCholeskyUpTo_iff.mp h
  obtain ⟨s, hs, hpos, herr⟩ := hd i hi
  have hu := herr.nonneg
  have hi₀ : (i : ℕ) ≤ n + 1 := by omega
  have hi₁ : (i : ℕ) + 1 ≤ n + 1 := by omega
  have hi₂ : (i : ℕ) + 1 + 1 ≤ n + 1 := by omega
  have hk := natCast_mul_lt_one_of_le hi₁ hn
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn
  simp only [Matrix.mul_apply, transpose_apply, map_apply]
  rcases hij.lt_or_eq with hlt | rfl
  · -- Above the diagonal, the residual quotient contributes one rounding.
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := (hoff i j hlt hj).exists_eq (h.diag_pos hu1 hi).ne' hk
    have hγ := roundingGamma_mono hu hi₁ hn
    refine abs_sum_mul_sub_le i (fun p hp ↦ by rw [hT p hp, zero_mul])
      (hθ₀.trans hγ) (fun p ↦ (hθ p).trans hγ) ?_
    linarith
  · -- On the diagonal, the square root contributes two factors.
    obtain ⟨δ, hδ, hR⟩ := hasRelativeError_iff.mp herr
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := hs.exists_eq (natCast_mul_lt_one_of_le hi₀ hn)
    have hδ0 : 1 + δ ≠ 0 := by linarith [(abs_le.1 hδ).1]
    have hφ₁ := abs_one_add_mul_inv_one_add_sub_one_le hk hθ₀ hδ
    have hφ₂ := abs_one_add_mul_inv_one_add_sub_one_le
      (natCast_mul_lt_one_of_le hi₂ hn) hφ₁ hδ
    simp only [add_sub_cancel] at hφ₂
    refine abs_sum_mul_sub_le i (fun p hp ↦ by rw [hT p hp, zero_mul])
      (hφ₂.trans (roundingGamma_mono hu hi₂ hn))
      (fun p ↦ (hθ p).trans (roundingGamma_mono hu hi₀ hn)) ?_
    -- `rᵢᵢ² = s (1 + δ)²`
    have hRR : R i i * R i i = s * (1 + δ) * (1 + δ) := by
      rw [hR, mul_mul_mul_comm, Real.mul_self_sqrt hpos.le, mul_assoc]
    have hdiag : s * (1 + δ) * (1 + δ) * (1 + ((1 + θ₀) * (1 + δ)⁻¹ * (1 + δ)⁻¹ - 1)) =
        s * (1 + θ₀) := by
      field_simp
      ring
    rw [hRR, hdiag]
    linarith

/-- Columnwise diagonal bound for a partial Cholesky run: for `(n + 1) u < 1`, each computed
column `j < k` that vanishes below the diagonal satisfies `(1 - γ_(n+1)) ∑ᵢ rᵢⱼ² ≤ aⱼⱼ`,
without assuming symmetry of `A`. -/
theorem mul_sum_col_sq_le (h : IsRoundedCholeskyUpTo rnd u A R k)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) {j : Fin n} (hT : ∀ p, j < p → R p j = 0)
    (hj : (j : ℕ) < k) :
    (1 - roundingGamma u (n + 1)) * ∑ i, R i j ^ 2 ≤ A j j := by
  have hdiag := h.abs_residual_le_of_le hn hT le_rfl hj hj.le
  have hRR : (Rᵀ * R) j j = ∑ i, R i j ^ 2 := by
    simp [Matrix.mul_apply, sq]
  have habs : (Rᵀ.map abs * R.map abs) j j = ∑ i, R i j ^ 2 := by
    simp [Matrix.mul_apply, abs_mul_abs_self, sq]
  rw [hRR, habs] at hdiag
  linarith [le_abs_self ((∑ i, R i j ^ 2) - A j j)]

/-- Columnwise squared-norm bound for a partial Cholesky run: for `(n + 1) u < 1 / 2`, each
computed column `j < k` that vanishes below the diagonal satisfies
`∑ᵢ rᵢⱼ² ≤ aⱼⱼ / (1 - γ_(n+1))`, without assuming symmetry of `A`. -/
theorem sum_col_sq_le (h : IsRoundedCholeskyUpTo rnd u A R k)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) {j : Fin n} (hT : ∀ p, j < p → R p j = 0)
    (hj : (j : ℕ) < k) :
    ∑ i, R i j ^ 2 ≤ A j j / (1 - roundingGamma u (n + 1)) := by
  rw [le_div_iff₀ (sub_pos.2 (roundingGamma_lt_one hn)), mul_comm]
  exact h.mul_sum_col_sq_le (by linarith) hT hj

end IsRoundedCholeskyUpTo

/-- A computed Cholesky factor of positive dimension has a nonnegative unit roundoff, because each
diagonal entry is a rounded square root under the standard model. -/
theorem IsRoundedCholesky.unitRoundoff_nonneg (h : IsRoundedCholesky rnd u A R) (i : Fin n) :
    0 ≤ u := by
  obtain ⟨-, hrun⟩ := isRoundedCholesky_iff.mp h
  exact hrun.unitRoundoff_nonneg i.isLt

/-- **Backward error of Cholesky factorization.** For a symmetric `A` and `(n + 1) u < 1`, a
computed Cholesky factor `R̂`, with the inner sums in any order, satisfies
`|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` entrywise. -/
theorem IsRoundedCholesky.abs_residual_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) :
    ∀ i j, |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  intro i j
  rcases le_total i j with hij | hji
  · exact hrun.abs_residual_le_of_le hn (fun _ hp ↦ hT hp) hij i.isLt j.isLt.le
  · -- below the diagonal, by symmetry of `A`, `R̂ᵀ R̂` and `|R̂ᵀ| |R̂|`
    have h₁ := (isSymm_transpose_mul_self R).apply i j
    have h₂ := (isSymm_transpose_mul_self (R.map abs)).apply i j
    rw [← Matrix.transpose_map] at h₂
    rw [← h₁, ← h₂, ← hA.apply i j]
    exact hrun.abs_residual_le_of_le hn (fun _ hp ↦ hT hp) hji j.isLt i.isLt.le

/-- Columnwise diagonal bound for a computed Cholesky factor: for `(n + 1) u < 1`, each column `j`
satisfies `(1 - γ_(n+1)) ∑ᵢ rᵢⱼ² ≤ aⱼⱼ`, without assuming symmetry of `A`. -/
theorem IsRoundedCholesky.mul_sum_col_sq_le (h : IsRoundedCholesky rnd u A R)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) (j : Fin n) :
    (1 - roundingGamma u (n + 1)) * ∑ i, R i j ^ 2 ≤ A j j := by
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  exact hrun.mul_sum_col_sq_le hn (fun _ hp ↦ hT hp) j.isLt

/-- Columnwise squared-norm bound for a computed Cholesky factor: for `(n + 1) u < 1 / 2`, each
column `j` satisfies `∑ᵢ rᵢⱼ² ≤ aⱼⱼ / (1 - γ_(n+1))`, without assuming symmetry of `A`. -/
theorem IsRoundedCholesky.sum_col_sq_le (h : IsRoundedCholesky rnd u A R)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) (j : Fin n) :
    ∑ i, R i j ^ 2 ≤ A j j / (1 - roundingGamma u (n + 1)) := by
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  exact hrun.sum_col_sq_le hn (fun _ hp ↦ hT hp) j.isLt

end TauCeti
