/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.SymmetricPowerMoment
public import TauCeti.NumberTheory.AddCharacter.FiniteField
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Generating series of symmetric-power Kloosterman moments

For a prime `p`, write `m_k(p^m)` for the symmetric-power moment of the canonical additive
character of `𝔽_{p^m}`. The formal series
`Z_k(p; X) = exp (∑_{m ≥ 1} m_k(p^m) X^m / m)` packages the moments over all extensions.
Its logarithmic derivative determines its coefficients recursively, with constant term one.
No analytic convergence is involved.

This file constructs the series from `symPowerKloostermanMoment`, proves its differential
and coefficient identities, and computes `Z₀ = (1 - X)/(1 - pX)` and `Z₁ = Z₂ = 1 - X`.
The latter identities use nontriviality of the canonical character in every extension.
The zeroth series has nonzero coefficients in every positive degree, so polynomiality of
positive symmetric-power moments cannot be extended to exponent zero.

## References

* J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. 171 (2022), 1649–1747, §1.1, equations (1.1)–(1.2).
-/

public section

noncomputable section

namespace TauCeti

open PowerSeries
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- The `k`-th symmetric-power Kloosterman moment over `𝔽_{p^m}`, using its canonical additive
character. At `m = 0` this uses Mathlib's `GaloisField p 0`; only positive extension degrees
enter the generating series. -/
def symPowerKloostermanMomentAt (k m : ℕ) : ℂ :=
  symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k

/-- The extension moment is the moment of the existing canonical character of the Galois
field, with no additional choice of additive character. -/
theorem symPowerKloostermanMomentAt_def (k m : ℕ) :
    symPowerKloostermanMomentAt p k m =
      symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k := (rfl)

/-- The zeroth symmetric-power moment counts the nonzero elements of `𝔽_{p^m}`. -/
theorem symPowerKloostermanMomentAt_zero {m : ℕ} (hm : m ≠ 0) :
    symPowerKloostermanMomentAt p 0 m = (p : ℂ) ^ m - 1 := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_zero, Nat.card_units,
    GaloisField.card p m hm, Nat.cast_sub (Nat.one_le_pow m p (Fact.out : p.Prime).pos),
    Nat.cast_pow, Nat.cast_one]

/-- The first symmetric-power moment is `-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_one (m : ℕ) :
    symPowerKloostermanMomentAt p 1 m = -1 :=
  symPowerKloostermanMoment_one (FiniteField.stdAddChar_ne_one _)

/-- The second symmetric-power moment is `-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_two (m : ℕ) :
    symPowerKloostermanMomentAt p 2 m = -1 :=
  symPowerKloostermanMoment_two (FiniteField.stdAddChar_ne_one _)

/-- The generating series `Z_k(p; X) = exp (∑_{m ≥ 1} m_k(p^m) X^m / m)`.
The factor `(m : ℚ)⁻¹` removes the constant term, regardless of the value at extension degree
zero. This is substitution into the formal exponential, not the analytic exponential. -/
def symPowerKloostermanMomentSeries (k : ℕ) : ℂ⟦X⟧ :=
  (exp ℂ).subst (mk fun m ↦ (m : ℚ)⁻¹ • symPowerKloostermanMomentAt p k m)

/-- The moment generating series as substitution into Mathlib's formal exponential. -/
theorem symPowerKloostermanMomentSeries_def (k : ℕ) :
    symPowerKloostermanMomentSeries p k =
      (exp ℂ).subst (mk fun m ↦ (m : ℚ)⁻¹ • symPowerKloostermanMomentAt p k m) := (rfl)

/-- The constant coefficient of the moment series is one. -/
@[simp]
theorem constantCoeff_symPowerKloostermanMomentSeries (k : ℕ) :
    constantCoeff (symPowerKloostermanMomentSeries p k) = 1 := by
  apply constantCoeff_subst_exp
  simp

/-- The formal logarithm of the moment series recovers the moments divided by the extension
degrees. -/
theorem logOf_symPowerKloostermanMomentSeries (k : ℕ) :
    logOf (symPowerKloostermanMomentSeries p k) =
      mk fun m ↦ (m : ℚ)⁻¹ • symPowerKloostermanMomentAt p k m := by
  apply logOf_subst_exp
  simp

/-- The differential equation of the moment generating series. -/
theorem derivative_symPowerKloostermanMomentSeries (k : ℕ) :
    d⁄dX (symPowerKloostermanMomentSeries p k) =
      (mk fun m ↦ symPowerKloostermanMomentAt p k (m + 1)) *
        symPowerKloostermanMomentSeries p k := by
  symm
  exact (logOf_eq_mk_iff (constantCoeff_symPowerKloostermanMomentSeries p k) _).mp
    (logOf_symPowerKloostermanMomentSeries p k)

/-- A series with constant coefficient one is the moment generating series exactly when it
satisfies the moment differential equation. -/
theorem eq_symPowerKloostermanMomentSeries_iff (k : ℕ) {f : ℂ⟦X⟧}
    (hf : constantCoeff f = 1) :
    f = symPowerKloostermanMomentSeries p k ↔
      d⁄dX f = (mk fun m ↦ symPowerKloostermanMomentAt p k (m + 1)) * f := by
  rw [← logOf_inj hf (constantCoeff_symPowerKloostermanMomentSeries p k),
    logOf_symPowerKloostermanMomentSeries, logOf_eq_mk_iff hf]
  exact eq_comm

/-- Multiplying the differential equation by `X` expresses it using the unshifted sequence
of positive-degree moments. The constant coefficient on the right is zero. -/
theorem X_mul_derivative_symPowerKloostermanMomentSeries (k : ℕ) :
    X * d⁄dX (symPowerKloostermanMomentSeries p k) =
      symPowerKloostermanMomentSeries p k *
        mk (fun m ↦ if m = 0 then 0 else symPowerKloostermanMomentAt p k m) := by
  have h : X * (mk fun m ↦ symPowerKloostermanMomentAt p k (m + 1)) =
      mk (fun m ↦ if m = 0 then 0 else symPowerKloostermanMomentAt p k m) := by
    ext (_ | m) <;> simp
  rw [derivative_symPowerKloostermanMomentSeries, ← mul_assoc, h, mul_comm]

/-- The coefficients of `Z_k` satisfy the moment recurrence, in a form with no zero-degree
moment and no division by the coefficient index. -/
theorem succ_mul_coeff_symPowerKloostermanMomentSeries (k n : ℕ) :
    (n + 1 : ℂ) * coeff (n + 1) (symPowerKloostermanMomentSeries p k) =
      ∑ j ∈ Finset.range (n + 1), symPowerKloostermanMomentAt p k (j + 1) *
        coeff (n - j) (symPowerKloostermanMomentSeries p k) := by
  have h := congrArg (coeff n) (derivative_symPowerKloostermanMomentSeries p k)
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_mk, mul_comm] using h

/-- The linear coefficient is the moment over the prime field. -/
@[simp]
theorem coeff_one_symPowerKloostermanMomentSeries (k : ℕ) :
    coeff 1 (symPowerKloostermanMomentSeries p k) = symPowerKloostermanMomentAt p k 1 := by
  simpa using succ_mul_coeff_symPowerKloostermanMomentSeries p k 0

/-- The quadratic coefficient uses the moments over `𝔽_p` and `𝔽_{p²}`. -/
theorem coeff_two_symPowerKloostermanMomentSeries (k : ℕ) :
    coeff 2 (symPowerKloostermanMomentSeries p k) =
      (symPowerKloostermanMomentAt p k 1 ^ 2 + symPowerKloostermanMomentAt p k 2) / 2 := by
  have h := succ_mul_coeff_symPowerKloostermanMomentSeries p k 1
  simp [Finset.sum_range_succ, pow_two] at h ⊢
  linear_combination h / 2

/-- For exponent zero, multiplying by `1 - pX` gives `1 - X`. This form of the rational
identity avoids division in the power series ring. -/
theorem symPowerKloostermanMomentSeries_zero_mul :
    symPowerKloostermanMomentSeries p 0 * (1 - C (p : ℂ) * X) = 1 - X := by
  have hlinear : logOf (1 - X : ℂ⟦X⟧) = mk fun n ↦ (n : ℚ)⁻¹ • (-1 : ℂ) := by
    simpa using logOf_one_sub_C_mul_X (1 : ℂ)
  rw [← logOf_inj (by simp) (by simp),
    logOf_mul (constantCoeff_symPowerKloostermanMomentSeries p 0) (by simp),
    logOf_symPowerKloostermanMomentSeries, logOf_one_sub_C_mul_X, hlinear]
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [symPowerKloostermanMomentAt_zero p hn, smul_sub]
    abel

/-- The zeroth moment series is the rational series `(1 - X)/(1 - pX)`. -/
theorem symPowerKloostermanMomentSeries_zero :
    symPowerKloostermanMomentSeries p 0 = (1 - X) * (1 - C (p : ℂ) * X)⁻¹ :=
  (eq_mul_inv_iff_mul_eq (by simp)).mpr (symPowerKloostermanMomentSeries_zero_mul p)

/-- In every positive degree, the zeroth moment series has coefficient `p^n (p - 1)`. -/
theorem coeff_succ_symPowerKloostermanMomentSeries_zero (n : ℕ) :
    coeff (n + 1) (symPowerKloostermanMomentSeries p 0) = (p : ℂ) ^ n * (p - 1) := by
  have hgeom : (1 - C (p : ℂ) * X)⁻¹ = mk fun n ↦ (p : ℂ) ^ n := by
    symm
    exact (eq_inv_iff_mul_eq_one (by simp)).mpr
      (powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (p : ℂ))
  rw [symPowerKloostermanMomentSeries_zero, hgeom, sub_mul, one_mul]
  simp [pow_succ, mul_sub]

/-- The zeroth moment series is not a polynomial: every positive-degree coefficient is
nonzero, since `p` is prime. -/
theorem symPowerKloostermanMomentSeries_zero_ne_polynomial (P : ℂ[X]) :
    symPowerKloostermanMomentSeries p 0 ≠ (P : ℂ⟦X⟧) := by
  intro h
  have hc := congrArg (coeff (P.natDegree + 1)) h
  rw [coeff_succ_symPowerKloostermanMomentSeries_zero, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at hc
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℂ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  exact mul_ne_zero (pow_ne_zero _ hp) (sub_ne_zero.mpr hp1) hc

/-- The first symmetric-power moment series is `1 - X`. -/
@[simp]
theorem symPowerKloostermanMomentSeries_one :
    symPowerKloostermanMomentSeries p 1 = 1 - X := by
  have hlinear : logOf (1 - X : ℂ⟦X⟧) = mk fun n ↦ (n : ℚ)⁻¹ • (-1 : ℂ) := by
    simpa using logOf_one_sub_C_mul_X (1 : ℂ)
  rw [← logOf_inj (constantCoeff_symPowerKloostermanMomentSeries p 1) (by simp),
    logOf_symPowerKloostermanMomentSeries, hlinear]
  simp only [symPowerKloostermanMomentAt_one]

/-- The second symmetric-power moment series is `1 - X`. -/
@[simp]
theorem symPowerKloostermanMomentSeries_two :
    symPowerKloostermanMomentSeries p 2 = 1 - X := by
  have hlinear : logOf (1 - X : ℂ⟦X⟧) = mk fun n ↦ (n : ℚ)⁻¹ • (-1 : ℂ) := by
    simpa using logOf_one_sub_C_mul_X (1 : ℂ)
  rw [← logOf_inj (constantCoeff_symPowerKloostermanMomentSeries p 2) (by simp),
    logOf_symPowerKloostermanMomentSeries, hlinear]
  simp only [symPowerKloostermanMomentAt_two]

end TauCeti
