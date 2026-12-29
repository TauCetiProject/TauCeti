/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Semilinear
public import TauCeti.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Even dimension from a negative conjugate-linear square

On an odd-dimensional complex vector space, no conjugate-linear operator can square
to a negative real scalar. This rules out odd dimension for odd-weight representations
of the real Weil group when the distinguished element acts conjugate-linearly and
its square acts by minus one.

Scaling by the inverse positive square root of the absolute value of the scalar
reduces the parity question to the determinant obstruction for square minus one.
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A conjugate-linear map whose square is a negative real scalar forces even complex
dimension. No choice of inner product or invariant form is needed. -/
theorem even_finrank_of_conjLinear_sq_eq_neg_real (J : V →ₛₗ[starRingEnd ℂ] V)
    {a : ℝ} (ha : a < 0) (hJ : ∀ v, J (J v) = (a : ℂ) • v) :
    Even (Module.finrank ℂ V) := by
  have hs : (Real.sqrt (-a))⁻¹ ^ 2 * a = -1 := by
    rw [inv_pow, Real.sq_sqrt (neg_nonneg.mpr ha.le), inv_neg, neg_mul, inv_mul_cancel₀ ha.ne]
  refine even_finrank_of_conjLinear_sq_eq_neg ((((Real.sqrt (-a))⁻¹ : ℝ) : ℂ) • J) ?_
    (not_exists.mp TauCeti.not_exists_complex_mul_conj_eq_neg_one)
  intro v
  simp only [LinearMap.smul_apply, map_smulₛₗ, Complex.conj_ofReal, hJ, smul_smul,
    ← Complex.ofReal_mul, ← mul_assoc, ← sq, hs, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul]

end LinearMap
