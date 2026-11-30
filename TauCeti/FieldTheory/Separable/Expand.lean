/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Separability of `f (X ^ n)`

Over a field `F` in which the integer `n > 1` is nonzero, the polynomial `f (X ^ n)` is separable
exactly when `f` is separable and `f 0 ≠ 0` (`Polynomial.separable_expand_iff`). The forward
implications hold in every characteristic (`Polynomial.Separable.of_expand`,
`Polynomial.Separable.coeff_zero_ne_zero_of_expand`). Away from zero a
root of `f (X ^ n)` is an `n`-th root of a root of `f`, and the `n` distinct `n`-th roots of a
simple nonzero root of `f` are simple roots of `f (X ^ n)`; but a root `0` of `f` becomes a root
`0` of multiplicity at least `n` of `f (X ^ n)`.

Both hypotheses on `n` are needed. For `n = 1` the polynomial `f = X` is separable with `f 0 = 0`.
If `n` vanishes in `F`, of characteristic `p` say, then `f = X - 1` is separable with `f 0 ≠ 0`
but `f (X ^ p) = (X - 1) ^ p` is not.

For `n = 2` this is the criterion behind characteristic polynomials of the shape `P (X ^ 2)`, as for
an endomorphism of a product of two factors of the same rank exchanging them: away from
characteristic `2`, such an endomorphism has a separable characteristic polynomial exactly when its
square on one factor has a separable characteristic polynomial and is invertible.
-/

public section

namespace Polynomial

/-- If `f (X ^ n)` is separable for some `n ≠ 0`, then so is `f`. -/
theorem Separable.of_expand {R : Type*} [CommSemiring R] {n : ℕ} {f : R[X]} (hn : n ≠ 0)
    (hf : (expand R n f).Separable) : f.Separable := by
  -- `f (X ^ n)` is coprime to its derivative `f' (X ^ n) * (n * X ^ (n - 1))`
  rw [separable_def, derivative_expand] at hf
  exact (isCoprime_expand hn).mp hf.of_mul_right_left

variable {F : Type*} [Field F] {n : ℕ} {f : F[X]}

/-- The polynomial `f (X ^ n)` is coprime to `X` exactly when `f 0 ≠ 0`, for `n > 0`. -/
theorem isCoprime_expand_X_iff (hn : 0 < n) : IsCoprime (expand F n f) X ↔ f.coeff 0 ≠ 0 := by
  rw [isCoprime_comm, irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_expand hn]
  simp

/-- If `f (X ^ n)` is separable for some `n > 1`, then `f 0 ≠ 0`: a root `0` of `f` would be a
multiple root of `f (X ^ n)`. No assumption on the characteristic is needed. -/
theorem Separable.coeff_zero_ne_zero_of_expand (hn : 1 < n) (hf : (expand F n f).Separable) :
    f.coeff 0 ≠ 0 := by
  rw [separable_def, derivative_expand] at hf
  -- `f (X ^ n)` is coprime to its derivative, a multiple of `X ^ (n - 1)`, hence to `X`
  have h := hf.of_mul_right_right.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  rwa [IsCoprime.pow_right_iff (by omega), isCoprime_expand_X_iff (by omega)] at h

/-- **Separability of `f (X ^ n)`.** Over a field in which `n > 1` is nonzero, `f (X ^ n)` is
separable exactly when `f` is separable and has nonzero constant coefficient. -/
theorem separable_expand_iff (hn : 1 < n) (hnF : (n : F) ≠ 0) :
    (expand F n f).Separable ↔ f.Separable ∧ f.coeff 0 ≠ 0 := by
  refine ⟨fun hf ↦ ⟨hf.of_expand (by omega), hf.coeff_zero_ne_zero_of_expand hn⟩,
    fun ⟨hf, h0⟩ ↦ ?_⟩
  -- the derivative of `f (X ^ n)` is `f' (X ^ n) * (n * X ^ (n - 1))`, and `n` is a unit
  have h1 := ((separable_def f).mp hf).map (expand F n).toRingHom
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  have h2 : IsCoprime (expand F n f) ((n : F[X]) * X ^ (n - 1)) := by
    rw [← C_eq_natCast, isCoprime_mul_unit_left_right (isUnit_C.mpr hnF.isUnit),
      IsCoprime.pow_right_iff (by omega), isCoprime_expand_X_iff (by omega)]
    exact h0
  rw [separable_def, derivative_expand]
  exact h1.mul_right h2

end Polynomial
