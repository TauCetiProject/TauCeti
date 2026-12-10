/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Tactic.FinCases

/-!
# Orders of diagonalizable elements of `PGL(2, R)`

If an invertible `2 × 2` matrix `g` over a commutative ring `R` is conjugate to the diagonal matrix
`diag(a, b)` with `a` and `b` units, then the class of `g` in `PGL(2, R)` has the order of the
eigenvalue ratio `b * a⁻¹`: the power `g ^ n` is scalar exactly when its conjugate
`diag(a ^ n, b ^ n)` is, that is, when `a ^ n = b ^ n`.

## Main results

* `Matrix.ProjGenLinGroup.orderOf_mk_of_conj_eq_diagonal`: the class in `PGL(2, R)` of a matrix
  conjugate to `diag(a, b)` has the order of `b * a⁻¹`.
-/

public section

open Matrix

namespace Matrix.ProjGenLinGroup

variable {R : Type*} [CommRing R]

/-- **The order in `PGL₂` of a diagonalizable matrix.** If `B⁻¹ g B = diag(a, b)` for units `a` and
`b`, then the class of `g` in `PGL(2, R)` has the order of the eigenvalue ratio `b * a⁻¹`:
`g ^ n` is scalar exactly when its two eigenvalues `a ^ n` and `b ^ n` agree. -/
theorem orderOf_mk_of_conj_eq_diagonal {g B : GL (Fin 2) R} {a b : Rˣ}
    (h : ((B⁻¹ * g * B : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = diagonal ![(a : R), b]) :
    orderOf (mk g) = orderOf (b * a⁻¹) := by
  refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
  -- The conjugate of `g ^ n` by `B` is `diag(a ^ n, b ^ n)`.
  have hn : ((B⁻¹ * g ^ n * B : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      diagonal ![((a ^ n : Rˣ) : R), ((b ^ n : Rˣ) : R)] := by
    -- Conjugation by `B` commutes with taking powers: `B⁻¹ gⁿ B = (B⁻¹ g B)ⁿ`.
    have hc : B⁻¹ * g ^ n * B = (B⁻¹ * g * B) ^ n := by
      simpa using (conj_pow (a := B⁻¹) (b := g) (i := n)).symm
    rw [hc, Units.val_pow_eq_pow_val, h, diagonal_pow]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range,
    mul_pow, inv_pow, mul_inv_eq_one]
  constructor
  · -- If `g ^ n` is a scalar `u`, both diagonal entries of its conjugate by `B` equal `u`.
    rintro ⟨u, hu⟩
    rw [← hu, mul_assoc, GeneralLinearGroup.scalar_commute, inv_mul_cancel_left,
      GeneralLinearGroup.coe_scalar] at hn
    have h0 := congrFun₂ hn 0 0
    have h1 := congrFun₂ hn 1 1
    simp only [scalar_apply, diagonal_apply_eq, cons_val_zero, cons_val_one] at h0 h1
    exact Units.ext (h1.symm.trans h0)
  · -- Conversely, if `a ^ n = b ^ n`, the conjugate of `g ^ n` by `B` is the scalar `a ^ n`.
    intro hab
    refine ⟨a ^ n, ?_⟩
    have hconj : B⁻¹ * g ^ n * B = GeneralLinearGroup.scalar (Fin 2) (a ^ n) := by
      refine Units.ext ?_
      rw [hn, hab, GeneralLinearGroup.coe_scalar, scalar_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    calc GeneralLinearGroup.scalar (Fin 2) (a ^ n)
        = B * GeneralLinearGroup.scalar (Fin 2) (a ^ n) * B⁻¹ := by
          rw [← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
      _ = g ^ n := by rw [← hconj]; group

end Matrix.ProjGenLinGroup
