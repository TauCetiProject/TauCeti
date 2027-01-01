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

* `TauCeti.IsRoundedCholeskyUpTo.diag_pos`: computed diagonal entries are positive for `u < 1`.
* `TauCeti.IsRoundedCholeskyUpTo.abs_residual_le`: for symmetric `A` and `(n + 1) u < 1`,
  a partial run with triangular completed columns satisfies the entrywise bound on the
  leading block through column `k`, except at the unfinished pivot.
* `TauCeti.IsRoundedCholesky.abs_residual_le`: **backward error of Cholesky factorization**,
  for symmetric `A` and `(n + 1) u < 1`, `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|`.
* `TauCeti.IsRoundedCholeskyUpTo.one_sub_roundingGamma_mul_sum_sq_le`: the diagonal of that
  bound, `(1 - γ_(n+1)) ∑ₚ r̂ₚⱼ² ≤ aⱼⱼ` for every column `j` already computed (also in a partial
  run), which controls the size of `R̂` by the diagonal of `A`.
* `TauCeti.IsRoundedCholeskyUpTo.apply_self_pos`: for `n u < 1/2`, every computed pivot forces a
  positive diagonal entry of `A`.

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

/-- For symmetric `A` and `(n + 1) u < 1`, the entrywise backward error bound holds
on the leading block through column `k` except at the unfinished pivot `(k, k)`.
Only completed columns must vanish below the diagonal. -/
theorem abs_residual_le (h : IsRoundedCholeskyUpTo rnd u A R k) (hA : A.IsSymm)
    (hT : ∀ q p : Fin n, q.val < k → q < p → R p q = 0)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1)
    (i j : Fin n) (hi : min i.val j.val < k) (hj : max i.val j.val ≤ k) :
    |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  rcases le_total i j with hij | hji
  · exact h.abs_residual_le_of_le hn (fun _ hp ↦ hT i _ (by omega) hp) hij
      (by omega) (by omega)
  · have he := (isSymm_transpose_mul_self (R.map abs)).apply i j
    rw [← Matrix.transpose_map] at he
    rw [← (isSymm_transpose_mul_self R).apply i j, ← he, ← hA.apply i j]
    exact h.abs_residual_le_of_le hn (fun _ hp ↦ hT j _ (by omega) hp) hji
      (by omega) (by omega)

/-- **The size of a computed Cholesky factor.** For `(n + 1) u < 1`, every column `j < k`
already computed, and vanishing below the diagonal, satisfies `(1 - γ_(n+1)) ∑ₚ r̂ₚⱼ² ≤ aⱼⱼ`:
this is the diagonal entry of `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|`, where both `R̂ᵀ R̂` and
`|R̂ᵀ| |R̂|` have `∑ₚ r̂ₚⱼ²` as their `(j, j)` entry. No symmetry of `A` is needed. -/
theorem one_sub_roundingGamma_mul_sum_sq_le (h : IsRoundedCholeskyUpTo rnd u A R k)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) {j : Fin n} (hT : ∀ p, j < p → R p j = 0)
    (hj : (j : ℕ) < k) :
    (1 - roundingGamma u (n + 1)) * ∑ p, R p j ^ 2 ≤ A j j := by
  have hjj := (abs_le.1 (h.abs_residual_le_of_le hn hT le_rfl hj hj.le)).2
  simp only [Matrix.mul_apply, transpose_apply, map_apply, ← sq, sq_abs] at hjj
  rw [sub_mul, one_mul]
  linarith

/-- For `n u < 1/2`, every pivot `r̂ⱼⱼ` already computed forces a positive diagonal entry of `A`:
its square-root argument `s > 0` satisfies `s (1 + θ₀) = aⱼⱼ - ∑_{p<j} r̂ₚⱼ² (1 + θₚ)` with all
`|θ| ≤ γ_j < 1`. -/
theorem apply_self_pos (h : IsRoundedCholeskyUpTo rnd u A R k) (hn : (n : ℝ) * u < 1 / 2)
    {j : Fin n} (hj : (j : ℕ) < k) : 0 < A j j := by
  obtain ⟨s, hs, hpos, herr⟩ := (isRoundedCholeskyUpTo_iff.mp h).2 j hj
  have hjn : ((j : ℕ) : ℝ) * u ≤ n * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) herr.nonneg
  obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := hs.exists_eq (hjn.trans_lt (by linarith))
  have hγ := roundingGamma_lt_one (hjn.trans_lt hn)
  have hsum : 0 ≤ ∑ p : Fin j, R (Fin.castLE j.isLt.le p) j * R (Fin.castLE j.isLt.le p) j *
      (1 + θ p) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_self_nonneg _) (by linarith [(abs_le.1 (hθ p)).1])
  nlinarith [mul_pos hpos (show 0 < 1 + θ₀ by linarith [(abs_le.1 hθ₀).1])]

end IsRoundedCholeskyUpTo

/-- **Backward error of Cholesky factorization.** For a symmetric `A` and `(n + 1) u < 1`, a
computed Cholesky factor `R̂`, with the inner sums in any order, satisfies
`|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` entrywise. -/
theorem IsRoundedCholesky.abs_residual_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) :
    ∀ i j, |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
  exact fun i j ↦ hrun.abs_residual_le hA (fun _ _ _ hp ↦ hT hp) hn i j
    (by omega) (by omega)

end TauCeti
