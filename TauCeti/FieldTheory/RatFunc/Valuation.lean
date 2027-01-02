/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# The valuation at infinity on rational functions

A polynomial has valuation at infinity less than `exp n` exactly when its degree is less than
`n`; this turns `O(T^n)` bounds on rational functions into degree bounds on polynomials.
A nonzero polynomial `p` has valuation exactly `exp (deg p)`. Constants have valuation at most
`1`, so they do not affect such bounds; in particular `c / a ^ k` has valuation at most
`exp (-(k deg a))`.

The variable `X` is not an `n`-th power in `K(X)` for `n > 1`: its order at infinity is `-1`,
whereas the order of an `n`-th power is divisible by `n`. This supplies non-power coefficients
for Laurent-series pole obstructions over rational function fields.
-/

public section

/-- The valuation at infinity is surjective: `X ^ n` has valuation `exp n`. -/
theorem RatFunc.inftyValuation_surjective (K : Type*) [Field K] [DecidableEq (RatFunc K)] :
    Function.Surjective (inftyValuation K) := fun γ ↦ by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, map_zero _⟩
  · exact ⟨X ^ WithZero.log γ, by rw [inftyValuation.X_zpow, WithZero.exp_log hγ]⟩

/-- A nonzero polynomial has valuation `exp (deg p)` at infinity. -/
theorem RatFunc.inftyValuation_algebraMap {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    {p : Polynomial K} (hp : p ≠ 0) :
    inftyValuation K (algebraMap (Polynomial K) (RatFunc K) p) =
      WithZero.exp (p.natDegree : ℤ) := by
  rw [inftyValuation_apply, inftyValuation.polynomial K hp]

/-- A polynomial has valuation at infinity less than `exp n` exactly when its degree is less
than `n`. -/
theorem RatFunc.inftyValuation_algebraMap_lt_exp_iff {K : Type*} [Field K]
    [DecidableEq (RatFunc K)] {p : Polynomial K} {n : ℕ} :
    inftyValuation K (algebraMap (Polynomial K) (RatFunc K) p) < WithZero.exp (n : ℤ) ↔
      p.degree < n := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [inftyValuation_apply, inftyValuation.polynomial K hp, WithZero.exp_lt_exp,
      Polynomial.degree_eq_natDegree hp, Nat.cast_lt, Nat.cast_lt]

/-- A constant rational function has valuation at most `1` at infinity. -/
theorem RatFunc.inftyValuation_C_le_one {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    (c : K) : inftyValuation K (C c) ≤ 1 := by
  rw [← algebraMap_eq_C]
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ c

/-- For a polynomial `a` and a constant `c`, the valuation at infinity of `c / a ^ k` is at most
`exp (-(k deg a))`. -/
theorem RatFunc.inftyValuation_C_mul_inv_pow_le {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    (c : K) (a : Polynomial K) (k : ℕ) :
    inftyValuation K (C c * (algebraMap (Polynomial K) (RatFunc K) a)⁻¹ ^ k) ≤
      WithZero.exp (-(k * (a.natDegree : ℤ))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, inv_zero, Polynomial.natDegree_zero, Nat.cast_zero, mul_zero, neg_zero,
      WithZero.exp_zero, map_mul, map_pow, map_zero]
    exact mul_le_one (inftyValuation_C_le_one c) (by rcases k with _ | k <;> simp)
  rw [map_mul, map_pow, map_inv₀, inftyValuation_algebraMap ha, ← WithZero.exp_neg,
    ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg]
  exact mul_le_of_le_one_left' (inftyValuation_C_le_one c)

/-- The rational-function variable is not an `n`-th power when `n > 1`. -/
theorem RatFunc.pow_ne_X {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    (b : RatFunc K) : b ^ n ≠ RatFunc.X := by
  classical
  intro hb
  have h := congrArg (RatFunc.inftyValuation K).ord hb
  rw [Valuation.ord_pow] at h
  simp only [Valuation.ord_def, RatFunc.inftyValuation.X, WithZero.log_exp] at h
  have hd : (n : ℤ) ∣ (-1 : ℤ) := ⟨_, h.symm⟩
  have := Int.le_of_dvd (by omega : (0 : ℤ) < 1) (dvd_neg.mp hd)
  omega
