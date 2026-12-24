/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# The valuation at infinity on rational functions

A polynomial has valuation at infinity less than `exp n` exactly when its degree is less than
`n`; this turns `O(T^n)` bounds on rational functions into degree bounds on polynomials.

The variable `X` is not an `n`-th power in `K(X)` for `n > 1`: its order at infinity is `-1`,
whereas the order of an `n`-th power is divisible by `n`. This supplies non-power coefficients
for Laurent-series pole obstructions over rational function fields. In characteristic `p`,
it remains a non-`p`-th power in every separable extension
(`TauCeti.ratFunc_pow_ne_algebraMap_X`).
-/

public section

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

namespace TauCeti

/-- The rational-function variable is not an `n`-th power when `n > 1`. -/
theorem ratFunc_pow_ne_X {K : Type*} [Field K] {n : ℕ} (hn : 1 < n)
    (b : RatFunc K) : b ^ n ≠ RatFunc.X := by
  classical
  intro hb
  have h := congrArg (RatFunc.inftyValuation K).ord hb
  rw [Valuation.ord_pow] at h
  simp only [Valuation.ord_def, RatFunc.inftyValuation.X, WithZero.log_exp] at h
  have hd : (n : ℤ) ∣ (-1 : ℤ) := ⟨_, h.symm⟩
  have := Int.le_of_dvd (by omega : (0 : ℤ) < 1) (dvd_neg.mp hd)
  omega

/-- The rational-function variable remains a non-`p`-th power in every separable extension
in characteristic `p`. -/
theorem ratFunc_pow_ne_algebraMap_X {k E : Type*} [Field k] [Field E] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [Algebra (RatFunc k) E]
    [Algebra.IsSeparable (RatFunc k) E] (b : E) :
    b ^ p ≠ algebraMap (RatFunc k) E RatFunc.X := by
  intro hb
  have hb' : b ∈ perfectClosure (RatFunc k) E :=
    (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, _, by simpa using hb.symm⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hb'
  obtain ⟨c, rfl⟩ := hb'
  rw [← map_pow] at hb
  exact ratFunc_pow_ne_X hp.out.one_lt c ((algebraMap (RatFunc k) E).injective hb)

end TauCeti
