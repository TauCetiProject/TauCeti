/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomials in the Jacobi elliptic sine

For every modulus, the range of `sn` contains the range of the real sine function,
so its values determine a real polynomial. We also establish continuity and interval
integrability for polynomials in `sn` and compute their derivative when `k² < 1`.
-/

public section

open TauCeti.Real

namespace Polynomial

/-- A real polynomial that vanishes at every value of `sn` is zero. -/
theorem eq_zero_of_eval_jacobiSn {k : ℝ} {A : ℝ[X]}
    (hA : ∀ x, A.eval (jacobiSn k x) = 0) : A = 0 := by
  refine eq_zero_of_infinite_isRoot A (Real.range_sin_infinite.mono ?_)
  rintro _ ⟨x, rfl⟩
  rw [Set.mem_ofPred_eq, IsRoot.def]
  rcases lt_or_ge (k ^ 2) 1 with hk | hk
  · simpa only [jacobiSn_def, jacobiAm_legendreF hk] using hA (legendreF x k)
  · simpa only [jacobiSn_def, jacobiAm_of_one_le_sq hk, id_eq] using hA x

/-- The derivative of `A(sn z)` is `A'(sn z) cn z dn z`. -/
theorem hasDerivAt_eval_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (A : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x ↦ A.eval (jacobiSn k x))
      ((derivative A).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x)) x :=
  (A.hasDerivAt _).comp x (hasDerivAt_jacobiSn hk x)

/-- The function `A(sn z)` is continuous. -/
theorem continuous_eval_jacobiSn (k : ℝ) (A : ℝ[X]) :
    Continuous fun x ↦ A.eval (jacobiSn k x) :=
  A.continuous.comp (continuous_jacobiSn k)

/-- The product of a power of `sn` and a polynomial in `sn` is integrable on any interval. -/
theorem intervalIntegrable_jacobiSn_pow_mul_eval (k : ℝ) (R : ℝ[X]) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ jacobiSn k θ ^ j * R.eval (jacobiSn k θ))
      MeasureTheory.volume a b :=
  (((continuous_jacobiSn k).pow j).mul (continuous_eval_jacobiSn k R)).intervalIntegrable _ _

end Polynomial
