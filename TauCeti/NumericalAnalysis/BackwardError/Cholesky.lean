/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.Residual
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.BigOperators.Fin

/-!
# Backward error of Cholesky factorization

The Cholesky factorization `A = Rᵀ R` of a symmetric matrix computes the upper triangular factor
`R` column by column: for `i < j`, `rᵢⱼ = (aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ) / rᵢᵢ`, and
`rⱼⱼ = √(aⱼⱼ - ∑_{p<j} rₚⱼ²)`. In floating-point arithmetic each residual is a computed residual
in the sense of `TauCeti.IsComputedResidual` (rounded products, additions in any order), each
quotient one more rounding, and each square root a rounding of the exact square root of a
positive computed residual (`TauCeti.IsRoundedCholesky`).

Whatever the summation orders, the computed factor is the exact factor of a nearby matrix: for
`(n + 1) u < 1`, `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` entrywise
(`TauCeti.IsRoundedCholesky.abs_residual_le`). For `i < j` the formula for `rᵢⱼ` is the residual
quotient `rᵢᵢ rᵢⱼ (1 + θ₀) = aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ (1 + θₚ)` with `|θ| ≤ γ_(i+1)`
(`TauCeti.IsComputedResidualQuotient.exists_eq`). For `i = j`, the residual
`s (1 + θ₀) = aⱼⱼ - ∑_{p<j} rₚⱼ² (1 + θₚ)` with `|θ| ≤ γ_j` and `rⱼⱼ = √s (1 + δ)` give
`aⱼⱼ = rⱼⱼ² (1 + θ₀) (1 + δ)⁻² + ∑_{p<j} rₚⱼ² (1 + θₚ)`, whose factor on `rⱼⱼ²` is within
`γ_(j+2) ≤ γ_(n+1)` of `1`. The entries below the diagonal follow by symmetry.

## Main definitions

* `TauCeti.IsRoundedCholeskyUpTo rnd u A R k`: the columns `j < k` of `R` and the entries above
  the diagonal of column `k` are computed Cholesky entries.
* `TauCeti.IsRoundedCholesky rnd u A R`: `R` is a computed Cholesky factor of `A`.
* `TauCeti.unitDiagonalScaling A`: the scaled matrix `D⁻¹ A D⁻¹` with `D = diag(A)^{1/2}`.

## Main results

* `TauCeti.IsRoundedCholesky.diag_pos`: the diagonal of a computed Cholesky factor is positive.
* `TauCeti.IsRoundedCholesky.abs_residual_le`: **backward error of Cholesky factorization**,
  `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.3, p. 208.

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

/-- The columns `j < k` of `R`, and the entries above the diagonal of column `k`, are computed by
the Cholesky formulas with inner sums in any order: `rᵢⱼ` (`i < j`) is a computed residual
quotient `(aᵢⱼ - ∑_{p<i} rₚᵢ rₚⱼ) / rᵢᵢ`, and `rⱼⱼ` is a rounded square root of a positive
computed residual `aⱼⱼ - ∑_{p<j} rₚⱼ²`. -/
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

/-- The scaled matrix `H = D⁻¹ A D⁻¹`, `D = diag(A)^{1/2}`, of a matrix with positive
diagonal. -/
def unitDiagonalScaling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j / Real.sqrt (A i i * A j j)

/-- The entries of the unit diagonal scaling. -/
@[simp]
theorem unitDiagonalScaling_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    unitDiagonalScaling A i j = A i j / Real.sqrt (A i i * A j j) :=
  (rfl)

/-- The unit diagonal scaling has unit diagonal where `A` has a positive diagonal entry. -/
theorem unitDiagonalScaling_apply_self {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (h : 0 < A i i) : unitDiagonalScaling A i i = 1 := by
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self h.le, div_self h.ne']

/-- An entrywise perturbation bound for `Rᵀ R`: if
`aᵢⱼ = ∑_{p<i} rₚᵢ rₚⱼ (1 + θₚ) + rᵢᵢ rᵢⱼ (1 + φ)` with all `|θₚ|, |φ| ≤ g`, then
`|(Rᵀ R)ᵢⱼ - aᵢⱼ| ≤ g (|Rᵀ| |R|)ᵢⱼ`. -/
theorem abs_transpose_mul_self_sub_le {R A : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) {i j : Fin n} {g φ : ℝ} {θ : Fin i → ℝ} (hθ : ∀ p, |θ p| ≤ g)
    (hφ : |φ| ≤ g)
    (heq : A i j = ∑ p : Fin i, R (Fin.castLE i.isLt.le p) i * R (Fin.castLE i.isLt.le p) j *
      (1 + θ p) + R i i * R i j * (1 + φ)) :
    |(Rᵀ * R) i j - A i j| ≤ g * (Rᵀ.map abs * R.map abs) i j := by
  -- only the indices `p ≤ i` contribute to `(Sᵀ T)ᵢⱼ` for an upper triangular `S`
  have key : ∀ S T : Matrix (Fin n) (Fin n) ℝ, S.IsUpperTriangular → (Sᵀ * T) i j =
      ∑ p : Fin i, S (Fin.castLE i.isLt.le p) i * T (Fin.castLE i.isLt.le p) j +
        S i i * T i j := fun S T hS ↦ by
    have hzero : ∀ p ∈ Finset.univ, p ∉ Finset.Iic i → S p i * T p j = 0 := fun p _ hp ↦ by
      simp [hS (lt_of_not_ge (by simpa using hp))]
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, ← Finset.insert_Iio,
      Finset.sum_insert Finset.notMem_Iio_self, ← Fin.sum_castLE_eq_sum_Iio, add_comm]
  have hRa : (R.map abs).IsUpperTriangular := fun p q hpq ↦ by simp [hR hpq]
  rw [Matrix.transpose_map, key R R hR, key _ _ hRa, heq]
  simp only [map_apply]
  have hdiff : ∑ p : Fin i, R (Fin.castLE i.isLt.le p) i * R (Fin.castLE i.isLt.le p) j +
      R i i * R i j - (∑ p : Fin i, R (Fin.castLE i.isLt.le p) i *
        R (Fin.castLE i.isLt.le p) j * (1 + θ p) + R i i * R i j * (1 + φ)) =
      -(∑ p : Fin i, R (Fin.castLE i.isLt.le p) i * R (Fin.castLE i.isLt.le p) j * θ p +
        R i i * R i j * φ) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    ring
  rw [hdiff, abs_neg, mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ ?_)) ?_)
  · rw [abs_mul, abs_mul, mul_comm g]
    exact mul_le_mul_of_nonneg_left (hθ p) (by positivity)
  · rw [abs_mul, abs_mul, mul_comm g]
    exact mul_le_mul_of_nonneg_left hφ (by positivity)

namespace IsRoundedCholesky

variable {rnd : ℝ → ℝ} {u : ℝ} {A R : Matrix (Fin n) (Fin n) ℝ}

/-- The diagonal of a computed Cholesky factor is positive when `u < 1`. -/
theorem diag_pos (h : IsRoundedCholesky rnd u A R) (hu : u < 1) (i : Fin n) : 0 < R i i := by
  obtain ⟨s, -, hs, δ, hδ, hR⟩ := h.2.2 i i.isLt
  rw [hR]
  exact mul_pos (Real.sqrt_pos.2 hs) (by linarith [(abs_le.1 hδ).1])

/-- The entries of `R̂ᵀ R̂ - A` on and above the diagonal satisfy the backward error bound. -/
theorem abs_residual_le_of_le (h : IsRoundedCholesky rnd u A R) (hu : 0 ≤ u)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) {i j : Fin n} (hij : i ≤ j) :
    |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn
  rcases hij.lt_or_eq with hij | rfl
  · -- above the diagonal: a residual quotient with `γ_(i+1) ≤ γ_(n+1)`
    have hk : ((i + 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le (by omega) hn
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := (h.2.1 i j hij j.isLt.le).exists_eq
      (h.diag_pos hu1 i).ne' hk
    have hγ := roundingGamma_mono hu (show i + 1 ≤ n + 1 by omega) hn
    refine abs_transpose_mul_self_sub_le h.1 (fun p ↦ (hθ p).trans hγ) (hθ₀.trans hγ) ?_
    linarith
  · -- on the diagonal: a residual and a square root with `γ_(i+2) ≤ γ_(n+1)`
    obtain ⟨s, hs, hpos, δ, hδ, hR⟩ := h.2.2 i i.isLt
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := hs.exists_eq (natCast_mul_lt_one_of_le (by omega) hn)
    have hδ0 : 1 + δ ≠ 0 := by linarith [(abs_le.1 hδ).1]
    have hφ₁ := abs_one_add_mul_inv_one_add_sub_one_le
      (natCast_mul_lt_one_of_le (show i + 1 ≤ n + 1 by omega) hn) hθ₀ hδ
    have hφ₂ := abs_one_add_mul_inv_one_add_sub_one_le
      (natCast_mul_lt_one_of_le (show i + 1 + 1 ≤ n + 1 by omega) hn) hφ₁ hδ
    simp only [add_sub_cancel] at hφ₂
    have hγ := roundingGamma_mono hu (show i + 1 + 1 ≤ n + 1 by omega) hn
    refine abs_transpose_mul_self_sub_le h.1
      (fun p ↦ (hθ p).trans (roundingGamma_mono hu (show (i : ℕ) ≤ n + 1 by omega) hn))
      (hφ₂.trans hγ) ?_
    -- `rᵢᵢ² = s (1 + δ)²`
    have hRR : R i i * R i i = s * (1 + δ) * (1 + δ) := by
      rw [hR, mul_mul_mul_comm, Real.mul_self_sqrt hpos.le, mul_assoc]
    have hdiag : s * (1 + δ) * (1 + δ) * (1 + ((1 + θ₀) * (1 + δ)⁻¹ * (1 + δ)⁻¹ - 1)) =
        s * (1 + θ₀) := by
      field_simp
      ring
    rw [hRR, hdiag]
    linarith

/-- **Backward error of Cholesky factorization.** For a symmetric `A` and `(n + 1) u < 1`, a
computed Cholesky factor `R̂`, with the inner sums in any order, satisfies
`|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` entrywise. -/
theorem abs_residual_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm) (hu : 0 ≤ u)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) :
    ∀ i j, |(Rᵀ * R) i j - A i j| ≤ roundingGamma u (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  intro i j
  rcases le_total i j with hij | hji
  · exact h.abs_residual_le_of_le hu hn hij
  · -- below the diagonal, by symmetry of `A`, `R̂ᵀ R̂` and `|R̂ᵀ| |R̂|`
    have h₁ := (isSymm_transpose_mul_self R).apply i j
    have h₂ := (isSymm_transpose_mul_self (R.map abs)).apply i j
    rw [← Matrix.transpose_map] at h₂
    rw [← h₁, ← h₂, ← hA.apply i j]
    exact h.abs_residual_le_of_le hu hn hji

end IsRoundedCholesky

end TauCeti
