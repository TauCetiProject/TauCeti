/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.UniversalProperty

/-!
# Invariant Hermitian forms of matrix representations of `SL(2, ℤ)` in new coordinates

Let `ρ` and `σ` be matrix representations of `SL(2, ℤ)` with `A = ρ S`, `B = ρ T`, `A' = σ S`
and `B' = σ T`, and let an invertible matrix `P` satisfy `P A = A' P` and `P B = B' P`, so that
`σ` is `ρ` written in the coordinates `x' = P x`. A Gram matrix `Q` with `Aᴴ Q A = Q` and
`Bᴴ Q B = Q` then becomes the **transported Gram matrix** `Q' = (P⁻¹)ᴴ Q P⁻¹`, and
`MonoidHom.range_le_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_S_T` says that `σ` preserves the
form of `Q'` exactly when `ρ` preserves the form of `Q`. Both sides are checked on the generators
alone. By Mathlib's `Matrix.IsUnit.posDef_star_left_conjugate_iff`, `Q'` is positive definite
exactly when `Q` is.

The transported matrix `Q'` cannot be replaced by the identity: a representation that is unitary
for the standard form need not stay so after a nonorthogonal change of coordinates.
`TauCeti.ModularGroup.exists_range_le_unitaryGroupOf_and_not_range_le_unitaryGroupOf_one` is the
example. With `ζ = exp(2πi/6)`, the pair `A = diag(1, -1)`, `B = diag(1, ζ)` is unitary, and
`P = [[1, 1], [0, 1]]` turns it into `A' = [[1, -2], [0, -1]]` and `B' = [[1, ζ - 1], [0, ζ]]`.
This pair preserves the positive definite `Q' = [[1, -1], [-1, 2]]`, whose quadratic form is
`|v₁ - v₂|² + |v₂|²`, but `A'` does not preserve the standard form.

## Main results

* `MonoidHom.range_le_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_S_T`: for an invertible `P`
  intertwining `ρ` with `σ` on `S` and `T`, `σ` preserves the transported form `(P⁻¹)ᴴ Q P⁻¹`
  exactly when `ρ` preserves `Q`.
* `TauCeti.ModularGroup.exists_range_le_unitaryGroupOf_and_not_range_le_unitaryGroupOf_one`: a
  representation of `SL(2, ℤ)` on `ℂ²` preserving the standard form, conjugated by an invertible
  `P` to one preserving the positive definite transported form `(P⁻¹)ᴴ P⁻¹ = [[1, -1], [-1, 2]]`
  but not the standard form.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups ComplexOrder

namespace MonoidHom

/-- **The transported invariant form, tested on `S` and `T`.** Let `P` be invertible with
`P ρ(S) = σ(S) P` and `P ρ(T) = σ(T) P` for two matrix representations of `SL(2, ℤ)`. Then `σ`
preserves the form of the transported Gram matrix `(P⁻¹)ᴴ Q P⁻¹` exactly when `ρ` preserves the
form of `Q`; by `MonoidHom.range_le_iff_S_T`, each side is two matrix equations. -/
theorem range_le_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_S_T {R n : Type*} [Semiring R]
    [StarRing R] [Fintype n] [DecidableEq n] (ρ σ : SL(2, ℤ) →* GL n R) (P : GL n R)
    (hS : (P : Matrix n n R) * ρ S = σ S * P) (hT : (P : Matrix n n R) * ρ T = σ T * P)
    (Q : Matrix n n R) :
    σ.range ≤ unitaryGroupOf
        (star ((P⁻¹ : GL n R) : Matrix n n R) * Q * ((P⁻¹ : GL n R) : Matrix n n R)) ↔
      ρ.range ≤ unitaryGroupOf Q := by
  rw [range_le_iff_S_T, range_le_iff_S_T,
    mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul hS,
    mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul hT]

end MonoidHom

namespace TauCeti.ModularGroup

/-- The sixth root of unity `ζ = exp(2πi/6)` satisfies `ζ³ = -1`. -/
private theorem exp_two_pi_I_div_six_pow_three :
    Complex.exp (2 * Real.pi * Complex.I / 6) ^ 3 = -1 := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- The sixth root of unity `ζ = exp(2πi/6)` has `conj ζ * ζ = 1`. -/
private theorem conj_exp_two_pi_I_div_six_mul_self :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 6)) *
      Complex.exp (2 * Real.pi * Complex.I / 6) = 1 := by
  have h : ‖Complex.exp (2 * Real.pi * Complex.I / 6)‖ = 1 := by
    simpa using (Complex.isPrimitiveRoot_exp 6 (by norm_num)).norm'_eq_one (by norm_num)
  rw [Complex.conj_mul', h]
  simp

/-- **The transported form is not the standard form.** The matrix `Q' = [[1, -1], [-1, 2]]` is
positive definite, and there are a representation `ρ` of `SL(2, ℤ)` on `ℂ²` preserving the
standard form and an invertible `P` intertwining `ρ` with a representation `σ` such that
`Q' = (P⁻¹)ᴴ P⁻¹` is the transported Gram matrix, `σ` preserves the form of `Q'`, and `σ` does not
preserve the standard form. Here `ρ` is `S ↦ diag(1, -1)`, `T ↦ diag(1, ζ)`, `ζ = exp(2πi/6)`,
`P = [[1, 1], [0, 1]]` and `σ γ = P ρ(γ) P⁻¹`. -/
theorem exists_range_le_unitaryGroupOf_and_not_range_le_unitaryGroupOf_one :
    (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      ∃ (ρ σ : SL(2, ℤ) →* GL (Fin 2) ℂ) (P : GL (Fin 2) ℂ),
        ρ.range ≤ unitaryGroupOf 1 ∧ (∀ γ, (P : Matrix (Fin 2) (Fin 2) ℂ) * ρ γ = σ γ * P) ∧
        star ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; -1, 2] ∧
        σ.range ≤ unitaryGroupOf !![1, -1; -1, 2] ∧ ¬σ.range ≤ unitaryGroupOf 1 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 6)
  have hζ3 : ζ ^ 3 = -1 := exp_two_pi_I_div_six_pow_three
  have hζ : starRingEnd ℂ ζ * ζ = 1 := conj_exp_two_pi_I_div_six_mul_self
  -- The unitary pair `A = diag(1, -1)` and `B = diag(1, ζ)`.
  let A := unitaryGroupOf.ofMatrix isUnit_one !![(1 : ℂ), 0; 0, -1] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  let B := unitaryGroupOf.ofMatrix isUnit_one !![(1 : ℂ), 0; 0, ζ] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hζ])
  have h4 : (A : GL (Fin 2) ℂ) ^ 4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, unitaryGroupOf.val_ofMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : ((A : GL (Fin 2) ℂ) * B) ^ 3 = (A : GL (Fin 2) ℂ) ^ 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, unitaryGroupOf.val_ofMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hζ3
  set ρ := slLiftST (A : GL (Fin 2) ℂ) B h4 h3
  have hρ : ρ.range ≤ unitaryGroupOf 1 := by
    rw [MonoidHom.range_le_iff_S_T]
    simp [ρ, A.property, B.property]
  -- The change of coordinates `P = [[1, 1], [0, 1]]` and the conjugate representation `σ`.
  let P : GL (Fin 2) ℂ :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
  set σ := (MulAut.conj P).toMonoidHom.comp ρ
  have hP (γ : SL(2, ℤ)) : (P : Matrix (Fin 2) (Fin 2) ℂ) * ρ γ = σ γ * P := by
    simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      ← Units.val_mul, inv_mul_cancel_right]
  have hQ : star ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * 1 *
      ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨hQ ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff (P⁻¹).isUnit).2 PosDef.one, ρ, σ,
    P, hρ, hP, by simpa only [Matrix.mul_one] using hQ, ?_, fun h ↦ ?_⟩
  · rw [← hQ,
      MonoidHom.range_le_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_S_T ρ σ P (hP S) (hP T)]
    exact hρ
  · -- The entry `(0, 1)` of `A'ᴴ A'` is `-2`, for `A' = σ S = [[1, -2], [0, -1]]`.
    have h01 := congrFun (congrFun (mem_unitaryGroupOf_iff.mp (h ⟨S, rfl⟩)) 0) 1
    simp [σ, ρ, P, A, unitaryGroupOf.val_ofMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01

end TauCeti.ModularGroup
