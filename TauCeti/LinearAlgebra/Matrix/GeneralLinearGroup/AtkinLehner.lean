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

* `TauCeti.atkinLehnerUnitGL_mul_self`: `w_u * w_u` is the scalar matrix `u`; in particular it is
  central (`TauCeti.atkinLehnerUnitGL_mul_self_mem_center`).
* `TauCeti.innerAut_atkinLehnerUnitGL_apply`: the entries of `w_u x w_u⁻¹`.
* `TauCeti.inv_mul_mul_atkinLehnerUnitGL`: the entries of `w_u⁻¹ x w_u`, given by the same
  formula.
* `TauCeti.atkinLehnerUnitGL_mul_diagGL_mul_inv`: conjugation by `w_u` exchanges the entries of a
  diagonal matrix.
* `TauCeti.permutationGL_swap_mul_atkinLehnerUnitGL`: `(0 1; 1 0) w_u = diag(u, 1)`.
* `TauCeti.diagGL_vec2_zpow_eq_atkinLehnerUnitGL_zpow_mul`: `diag(u ^ a, u ^ b)` as a product of
  powers of `w_u` and `diag(u, 1)`.
* `TauCeti.exists_diagGL_vec2_one_zpow_eq`: every integral power of `diag(u, 1)` is
  `w_uⁱ diag(u, 1)ⁿ w_uʲ` with `n ≥ 0`.
* `TauCeti.det_coe_atkinLehnerUnitGL`, `TauCeti.det_atkinLehnerUnitGL`: the determinant of `w_u` is
  `-u`, as an element of `K` and as a unit.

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

/-- The square of the Atkin–Lehner element `w_u` is the scalar matrix `u`. -/
@[simp]
theorem atkinLehnerUnitGL_mul_self (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u = GeneralLinearGroup.scalar (Fin 2) u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugation by the Atkin–Lehner element exchanges the two entries of a diagonal matrix. -/
@[simp]
theorem atkinLehnerUnitGL_mul_diagGL_mul_inv (u : Kˣ) (d : Fin 2 → Kˣ) :
    atkinLehnerUnitGL u * GeneralLinearGroup.diagonal d * (atkinLehnerUnitGL u)⁻¹ =
      GeneralLinearGroup.diagonal ![d 1, d 0] := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

/-- The product of the permutation matrix `(0 1; 1 0)` and the Atkin–Lehner element `w_u` is the
diagonal matrix `diag(u, 1)`. -/
@[simp]
theorem permutationGL_swap_mul_atkinLehnerUnitGL (u : Kˣ) :
    permutationGL (Equiv.swap 0 1) * atkinLehnerUnitGL u =
      GeneralLinearGroup.diagonal ![u, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The square of the Atkin–Lehner element `w_u` is central. -/
theorem atkinLehnerUnitGL_mul_self_mem_center (u : Kˣ) :
    atkinLehnerUnitGL u * atkinLehnerUnitGL u ∈ Subgroup.center (GL (Fin 2) K) :=
  atkinLehnerUnitGL_mul_self u ▸ scalar_mem_center u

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

/-- The diagonal matrix `diag(u ^ a, u ^ b)` is a product of powers of the Atkin–Lehner element
`w_u` and of `diag(u, 1)`. -/
theorem diagGL_vec2_zpow_eq_atkinLehnerUnitGL_zpow_mul (u : Kˣ) (a b : ℤ) :
    GeneralLinearGroup.diagonal ![u ^ a, u ^ b] =
      atkinLehnerUnitGL u ^ (2 * b) * GeneralLinearGroup.diagonal ![u, 1] ^ (a - b) := by
  rw [_root_.zpow_mul, zpow_ofNat, sq, atkinLehnerUnitGL_mul_self, ← diagGL_const, ← map_zpow,
    ← map_zpow, ← map_mul]
  congr 1
  ext i
  fin_cases i <;> simp [← _root_.zpow_add]

/-- Every integral power of `diag(u, 1)` is `w_uⁱ diag(u, 1)ⁿ w_uʲ` with `n ≥ 0`, for the
Atkin–Lehner element `w_u`. -/
theorem exists_diagGL_vec2_one_zpow_eq (u : Kˣ) (m : ℤ) : ∃ (i j : ℤ) (n : ℕ),
    GeneralLinearGroup.diagonal ![u, 1] ^ m = atkinLehnerUnitGL u ^ i *
      GeneralLinearGroup.diagonal ![u, 1] ^ n * atkinLehnerUnitGL u ^ j := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact ⟨0, 0, n, by simp⟩
  · -- The negative powers are obtained from `w_u diag(u, 1)ⁿ w_u⁻¹ = diag(1, uⁿ)`.
    refine ⟨-(2 * n) + 1, -1, n, ?_⟩
    have h1 := diagGL_vec2_zpow_eq_atkinLehnerUnitGL_zpow_mul u 0 n
    have h2 := atkinLehnerUnitGL_mul_diagGL_mul_inv u (![u, 1] ^ n)
    rw [map_pow] at h2
    simp only [zpow_zero, zero_sub, zpow_natCast, Pi.pow_apply, cons_val_zero, cons_val_one,
      one_pow] at h1 h2
    rw [_root_.zpow_add, zpow_one, _root_.zpow_neg_one, mul_assoc _ _ (_ ^ n), mul_assoc, h2, h1,
      _root_.zpow_neg _ (2 * _), inv_mul_cancel_left]

end CommSemiring

/-- The determinant of the matrix of the Atkin–Lehner element `w_u` is `-u`. -/
theorem det_coe_atkinLehnerUnitGL {K : Type*} [CommRing K] (u : Kˣ) :
    (atkinLehnerUnitGL u : Matrix (Fin 2) (Fin 2) K).det = -u := by
  simp [Matrix.det_fin_two]

/-- The determinant of the Atkin–Lehner element `w_u`, as a unit, is `-u`. -/
@[simp]
theorem det_atkinLehnerUnitGL {K : Type*} [CommRing K] (u : Kˣ) :
    GeneralLinearGroup.det (atkinLehnerUnitGL u) = -u :=
  Units.ext (det_coe_atkinLehnerUnitGL u)

end TauCeti
