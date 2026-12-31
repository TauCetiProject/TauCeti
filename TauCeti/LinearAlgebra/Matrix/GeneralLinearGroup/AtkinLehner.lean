/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.innerAut` occurs in `innerAut_atkinLehnerUnitGL_apply`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import Mathlib.LinearAlgebra.Matrix.Notation
-- Non-public: `fin_cases` and `Matrix.det_fin_two` are used only in proofs.
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Atkin–Lehner element of `GL₂` attached to a unit

For a unit `u` of a commutative semiring `K`, the **Atkin–Lehner element** is

```text
w_u = (0 1; u 0) ∈ GL₂(K),   w_u⁻¹ = (0 u⁻¹; 1 0),   w_u² = u,
```

(`TauCeti.atkinLehnerUnitGL`). Conjugation by it exchanges the diagonal entries of a `2 × 2`
matrix and swaps the off-diagonal entries, rescaled by `u` and `u⁻¹`:

```text
w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a).
```

Since `w_u²` is a scalar, conjugation by `w_u` is an involution, and conjugation by `w_u⁻¹` is
given by the same formula. For `u = r` an element of a ring `A` invertible in `K`, conjugation by
`w_r` normalizes the standard order `O₀(r)` of `M₂(K)`; see
`TauCeti/RingTheory/IntegralOrder/AtkinLehner.lean`.

This element is parametrised by a unit of an arbitrary commutative semiring. It is unrelated to
the real Atkin–Lehner matrices `TauCeti.atkinLehnerGL` of the theory of modular forms, which are
attached to an integer matrix of a prescribed shape.

## Main definitions

* `TauCeti.atkinLehnerUnitGL u`: the Atkin–Lehner element `(0 1; u 0)` of `GL₂(K)`.

## Main results

* `TauCeti.atkinLehnerUnitGL_mul_self`: `w_u² = u`.
* `TauCeti.innerAut_atkinLehnerUnitGL_apply`: the entries of `w_u x w_u⁻¹`.
* `TauCeti.inv_mul_mul_atkinLehnerUnitGL`: the entries of `w_u⁻¹ x w_u`, given by the same
  formula.
* `TauCeti.atkinLehnerUnitGL_mul_self_eq_scalar`: `w_u * w_u` is the scalar matrix `u`.
* `TauCeti.atkinLehnerUnitGL_mul_diagonal_mul_inv`: conjugation by `w_u` exchanges the entries of a
  diagonal matrix.
* `TauCeti.permutationGL_swap_mul_atkinLehnerUnitGL`: `(0 1; 1 0) w_u = diag(u, 1)`.
* `TauCeti.inv_diagonal_fin_two`, `TauCeti.diagonal_pow_fin_two`: the inverse and the powers of
  `diag(u, 1)`.
* `TauCeti.diagonal_zpow_eq_atkinLehnerUnitGL_zpow_mul`: `diag(u ^ a, u ^ b)` as a product of
  powers of `w_u` and `diag(u, 1)`.
* `TauCeti.det_coe_atkinLehnerUnitGL`: the determinant of `w_u` is `-u`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160, for
  the involution `(0 1; N 0)` of the level `Γ₀(N)`.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

section CommSemiring

variable {K : Type*} [CommSemiring K]

/-- The **Atkin–Lehner element** `w_u = (0 1; u 0)` of `GL₂(K)` for a unit `u` of `K`, with inverse
`(0 u⁻¹; 1 0)` and square the scalar `u` (`TauCeti.atkinLehnerUnitGL_mul_self`). -/
def atkinLehnerUnitGL (u : Kˣ) : GL (Fin 2) K where
  val := !![0, 1; (u : K), 0]
  inv := !![0, ((u⁻¹ : Kˣ) : K); 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem coe_atkinLehnerUnitGL (u : Kˣ) :
    (atkinLehnerUnitGL u : Matrix (Fin 2) (Fin 2) K) = !![0, 1; (u : K), 0] :=
  (rfl)

@[simp]
theorem coe_atkinLehnerUnitGL_inv (u : Kˣ) :
    (↑(atkinLehnerUnitGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![0, ((u⁻¹ : Kˣ) : K); 1, 0] :=
  (rfl)

/-- The square of the Atkin–Lehner element `w_u` is the scalar `u`. -/
theorem atkinLehnerUnitGL_mul_self (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u = u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Units.smul_def]

/-- The square of the Atkin–Lehner element `w_u` is the scalar matrix `u`. -/
theorem atkinLehnerUnitGL_mul_self_eq_scalar (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u = GeneralLinearGroup.scalar (Fin 2) u := by
  rw [atkinLehnerUnitGL_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Units.smul_def]

/-- Conjugation by the Atkin–Lehner element exchanges the two entries of a diagonal matrix. -/
theorem atkinLehnerUnitGL_mul_diagonal_mul_inv (u : Kˣ) (d : Fin 2 → Kˣ) :
    atkinLehnerUnitGL u * GeneralLinearGroup.diagonal d * (atkinLehnerUnitGL u)⁻¹ =
      GeneralLinearGroup.diagonal ![d 1, d 0] := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

/-- The product of the permutation matrix `(0 1; 1 0)` and the Atkin–Lehner element `w_u` is the
diagonal matrix `diag(u, 1)`. -/
theorem permutationGL_swap_mul_atkinLehnerUnitGL (u : Kˣ) :
    permutationGL (Equiv.swap 0 1) * atkinLehnerUnitGL u =
      GeneralLinearGroup.diagonal ![u, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- **Conjugation by the Atkin–Lehner element**: `w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a)`. This
is not a simp lemma: simp rewrites `innerAut` with `innerAut_apply` first. -/
theorem innerAut_atkinLehnerUnitGL_apply (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    innerAut (atkinLehnerUnitGL u) x =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [innerAut_apply, coe_atkinLehnerUnitGL, coe_atkinLehnerUnitGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Conjugation by the inverse of the Atkin–Lehner element agrees with conjugation by it, as `w_u²`
is a scalar: `w_u⁻¹ (a b; c d) w_u = (d, u⁻¹c; u b, a)`. -/
theorem inv_mul_mul_atkinLehnerUnitGL (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    (↑(atkinLehnerUnitGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) * x * atkinLehnerUnitGL u =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [coe_atkinLehnerUnitGL, coe_atkinLehnerUnitGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

end CommSemiring

/-- The inverse of `diag(u, 1)` is `diag(u⁻¹, 1)`. -/
theorem inv_diagonal_fin_two {K : Type*} [Semiring K] (u : Kˣ) :
    (GeneralLinearGroup.diagonal ![u, 1])⁻¹ = GeneralLinearGroup.diagonal ![u⁻¹, 1] := by
  rw [← map_inv]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The powers of `diag(u, 1)` are `diag(u ^ n, 1)`. -/
theorem diagonal_pow_fin_two {K : Type*} [Semiring K] (u : Kˣ) (n : ℕ) :
    GeneralLinearGroup.diagonal ![u, 1] ^ n = GeneralLinearGroup.diagonal ![u ^ n, 1] := by
  rw [← map_pow]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The diagonal matrix `diag(u ^ a, u ^ b)` is a product of powers of the Atkin–Lehner element
`w_u` and of `diag(u, 1)`. -/
theorem diagonal_zpow_eq_atkinLehnerUnitGL_zpow_mul {K : Type*} [CommRing K] (u : Kˣ) (a b : ℤ) :
    GeneralLinearGroup.diagonal ![u ^ a, u ^ b] =
      atkinLehnerUnitGL u ^ (2 * b) * GeneralLinearGroup.diagonal ![u, 1] ^ (a - b) := by
  have h : GeneralLinearGroup.scalar (Fin 2) u = GeneralLinearGroup.diagonal ![u, u] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [_root_.zpow_mul, zpow_ofNat, sq, atkinLehnerUnitGL_mul_self_eq_scalar, h, ← map_zpow,
    ← map_zpow, ← map_mul]
  congr 1
  ext i
  fin_cases i <;> simp [← _root_.zpow_add]

/-- The determinant of the matrix of the Atkin–Lehner element `w_u` is `-u`. -/
theorem det_coe_atkinLehnerUnitGL {K : Type*} [CommRing K] (u : Kˣ) :
    (atkinLehnerUnitGL u : Matrix (Fin 2) (Fin 2) K).det = -u := by
  simp [Matrix.det_fin_two]

end TauCeti
