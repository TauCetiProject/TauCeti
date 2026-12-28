/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Semilinear
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.Power

/-!
# Even dimension from a negative conjugate-linear square

Scaling by the inverse positive square root of the absolute value of the scalar
reduces the parity question to the determinant obstruction for square minus one.
The odd power form applies to integral weights of the real Weil group.
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A conjugate-linear map whose square is a negative real scalar forces even complex
dimension. No choice of inner product or invariant form is needed. -/
theorem even_finrank_of_conjLinear_sq_eq_neg_real (J : V →ₛₗ[starRingEnd ℂ] V)
    {a : ℝ} (ha : a < 0) (hJ : ∀ v, J (J v) = (a : ℂ) • v) :
    Even (Module.finrank ℂ V) := by
  refine even_finrank_of_conjLinear_sq_eq_neg ((((Real.sqrt (-a))⁻¹ : ℝ) : ℂ) • J) ?_ ?_
  · intro v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_ofReal, hJ]
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [← sq, inv_pow, Real.sq_sqrt (neg_nonneg.mpr ha.le), inv_neg]
    rw [neg_mul, inv_mul_cancel₀ ha.ne, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · intro z hz
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      Complex.ofReal_inj] at hz
    exact (not_lt_of_ge (Complex.normSq_nonneg z)) (hz.trans_lt neg_one_lt_zero)

/-- An odd integral weight gives even complex dimension when the square of the
conjugate-linear action is the corresponding power of a negative real scalar. -/
theorem even_finrank_of_conjLinear_sq_eq_odd_zpow (J : V →ₛₗ[starRingEnd ℂ] V)
    {a : ℝ} (ha : a < 0) {n : ℤ} (hn : Odd n)
    (hJ : ∀ v, J (J v) = (a : ℂ) ^ n • v) : Even (Module.finrank ℂ V) := by
  refine even_finrank_of_conjLinear_sq_eq_neg_real J (a := a ^ n) ?_ ?_
  · exact neg_pos.mp ((hn.neg_zpow a) ▸ zpow_pos (neg_pos.mpr ha) n : 0 < -(a ^ n))
  · simpa only [Complex.ofReal_zpow] using hJ

end LinearMap
