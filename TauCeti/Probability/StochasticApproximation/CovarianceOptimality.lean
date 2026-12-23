/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PositivelyStable
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Optimality of the averaged covariance among matrix gains

Consider the linear stochastic approximation recursion
`x (t + 1) = x t - (Γ / (t + 1)) (A (x t - x⋆) + ξ t)` with a matrix gain `Γ`, a deterministic
starting point and i.i.d. centred square-integrable noise `ξ t` of covariance `S`. When
`B = Γ A - 1/2` is positively stable, `t` times the covariance of `x t` tends to the solution `V`
of the Lyapunov equation

`B V + V Bᵀ = Γ S Γᵀ`

(a limit that is background here and is not formalized in this file).

For positively stable `A` and admissible scalar steps, decreasing to zero more slowly than
`1 / t`, the average `y t` of the iterates satisfies a central limit theorem in which
`√t (y t - x⋆)` has the limiting covariance `A⁻¹ S A⁻ᵀ` instead (Polyak and Juditsky; also
background here). This file proves the matrix inequality behind the statement that no matrix
gain does better: `V - A⁻¹ S A⁻ᵀ` is positive semidefinite for every admissible gain `Γ`, and for
positive definite `S` equality holds only for `Γ = A⁻¹`.

The difference `W = V - A⁻¹ S A⁻ᵀ` solves `B W + W Bᵀ = (Γ - A⁻¹) S (Γ - A⁻¹)ᵀ`, whose right
side is positive semidefinite; since `-B` is Hurwitz, the solution of such an equation is
positive semidefinite. Neither hypothesis can be dropped: in dimension one with `A = 1`, the gain
`Γ = 1/4` and `S = 1` make `B = -1/4` and `V = -1/8 < 1`, and the gain `Γ = 2` with `S = -1`
gives `V - A⁻¹ S A⁻ᵀ = -1/3`. The solution `V` is not assumed symmetric; that follows.

## Main results

* `Matrix.PosSemidef.posSemidef_sub_of_lyapunov`: if `S` is positive semidefinite, `Γ A - 1/2`
  is positively stable and `V` solves the Lyapunov equation, then `V - A⁻¹ S A⁻ᵀ` is positive
  semidefinite.
* `Matrix.PosDef.eq_inv_mul_mul_transpose_inv_iff_of_lyapunov`: for positive definite `S` and
  invertible `A`, `V = A⁻¹ S A⁻ᵀ` exactly when `Γ = A⁻¹`. This part is purely algebraic.
* `Matrix.PosDef.eq_inv_mul_mul_transpose_inv_iff_of_lyapunov_of_isPositivelyStable`: the same
  equality case under positive stability of `Γ A - 1/2`, which forces `A` to be invertible.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A Γ S V : Matrix n n ℝ}

/-- If `Γ A - 1/2` is positively stable, then `A` is invertible: `Γ A` is positively stable,
being `Γ A - 1/2` shifted by `1/2`. -/
private theorem isUnit_of_isPositivelyStable_mul_sub_half
    (hB : (Γ * A - (1 / 2 : ℝ) • 1).IsPositivelyStable) : IsUnit A := by
  have h := (hB.add_smul_one (c := 1 / 2) (by norm_num)).isUnit
  rw [sub_add_cancel] at h
  exact isUnit_of_mul_isUnit_right h

/-- For invertible `A`, if `V` solves the Lyapunov equation of `B = Γ A - 1/2` with right side
`Γ S Γᵀ`, then `V - A⁻¹ S A⁻ᵀ` solves it with right side `(Γ - A⁻¹) S (Γ - A⁻¹)ᵀ`. -/
private theorem lyapunov_sub_inv_mul_mul_transpose_inv (hA : IsUnit A)
    (hV : (Γ * A - (1 / 2 : ℝ) • 1) * V + V * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ = Γ * S * Γᵀ) :
    (Γ * A - (1 / 2 : ℝ) • 1) * (V - A⁻¹ * S * A⁻¹ᵀ) +
        (V - A⁻¹ * S * A⁻¹ᵀ) * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ =
      (Γ - A⁻¹) * S * (Γ - A⁻¹)ᵀ := by
  have hA' : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have h₁ : (Γ * A - (1 / 2 : ℝ) • 1) * A⁻¹ = Γ - (1 / 2 : ℝ) • A⁻¹ := by
    rw [sub_mul, mul_assoc, mul_nonsing_inv _ hA', mul_one, smul_mul_assoc, one_mul]
  have h₂ : A⁻¹ᵀ * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ = Γᵀ - (1 / 2 : ℝ) • A⁻¹ᵀ := by
    rw [← transpose_mul, h₁, transpose_sub, transpose_smul]
  calc (Γ * A - (1 / 2 : ℝ) • 1) * (V - A⁻¹ * S * A⁻¹ᵀ) +
        (V - A⁻¹ * S * A⁻¹ᵀ) * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ
      = ((Γ * A - (1 / 2 : ℝ) • 1) * V + V * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ) -
          ((Γ * A - (1 / 2 : ℝ) • 1) * A⁻¹ * S * A⁻¹ᵀ +
            A⁻¹ * S * (A⁻¹ᵀ * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ)) := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
    _ = (Γ - A⁻¹) * S * (Γ - A⁻¹)ᵀ := by
        rw [hV, h₁, h₂, transpose_sub]
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        module

/-- **The gain comparison.** Let `S` be positive semidefinite and let `B = Γ A - 1/2` be
positively stable. If `V` solves the Lyapunov equation `B V + V Bᵀ = Γ S Γᵀ`, then
`V - A⁻¹ S A⁻ᵀ` is positive semidefinite. Read with `V` the asymptotic covariance of the
recursion with matrix steps `Γ / (t + 1)` and `A⁻¹ S A⁻ᵀ` that of the averaged iterate, this says
that no matrix gain beats averaging. -/
theorem PosSemidef.posSemidef_sub_of_lyapunov (hS : S.PosSemidef)
    (hB : (Γ * A - (1 / 2 : ℝ) • 1).IsPositivelyStable)
    (hV : (Γ * A - (1 / 2 : ℝ) • 1) * V + V * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ = Γ * S * Γᵀ) :
    (V - A⁻¹ * S * A⁻¹ᵀ).PosSemidef := by
  have hH : (-(Γ * A - (1 / 2 : ℝ) • 1))ᵀ.IsHurwitz :=
    (isHurwitz_transpose _).mpr (isHurwitz_neg_iff.mpr hB)
  refine hH.posSemidef_of_lyapunov_eq_neg (hS.mul_mul_transpose_same (Γ - A⁻¹)) ?_
  rw [transpose_transpose, transpose_neg, neg_mul,
    mul_neg, ← neg_add, lyapunov_sub_inv_mul_mul_transpose_inv
      (isUnit_of_isPositivelyStable_mul_sub_half hB) hV]

/-- **The equality case of the gain comparison.** Let `S` be positive definite and `A`
invertible. If `V` solves the Lyapunov equation `B V + V Bᵀ = Γ S Γᵀ` of `B = Γ A - 1/2`, then
`V = A⁻¹ S A⁻ᵀ` exactly when `Γ = A⁻¹`: the gain `A⁻¹` is the only matrix gain that attains the
averaged covariance. No stability of `B` is needed. -/
theorem PosDef.eq_inv_mul_mul_transpose_inv_iff_of_lyapunov (hS : S.PosDef) (hA : IsUnit A)
    (hV : (Γ * A - (1 / 2 : ℝ) • 1) * V + V * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ = Γ * S * Γᵀ) :
    V = A⁻¹ * S * A⁻¹ᵀ ↔ Γ = A⁻¹ := by
  constructor
  · intro h
    have h₀ := lyapunov_sub_inv_mul_mul_transpose_inv hA hV
    rwa [h, sub_self, mul_zero, zero_mul, add_zero, eq_comm,
      ← conjTranspose_eq_transpose_of_trivial, hS.mul_mul_conjTranspose_same_eq_zero_iff,
      sub_eq_zero] at h₀
  · rintro rfl
    rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA)] at hV
    rw [← hV]
    simp only [transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
    module

/-- The equality case of the gain comparison in the form of the averaging setting: let `S` be
positive definite and let `B = Γ A - 1/2` be positively stable. If `V` solves the Lyapunov
equation `B V + V Bᵀ = Γ S Γᵀ`, then `V = A⁻¹ S A⁻ᵀ` exactly when `Γ = A⁻¹`. -/
theorem PosDef.eq_inv_mul_mul_transpose_inv_iff_of_lyapunov_of_isPositivelyStable
    (hS : S.PosDef) (hB : (Γ * A - (1 / 2 : ℝ) • 1).IsPositivelyStable)
    (hV : (Γ * A - (1 / 2 : ℝ) • 1) * V + V * (Γ * A - (1 / 2 : ℝ) • 1)ᵀ = Γ * S * Γᵀ) :
    V = A⁻¹ * S * A⁻¹ᵀ ↔ Γ = A⁻¹ :=
  hS.eq_inv_mul_mul_transpose_inv_iff_of_lyapunov (isUnit_of_isPositivelyStable_mul_sub_half hB) hV

end Matrix
