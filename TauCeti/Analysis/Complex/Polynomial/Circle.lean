/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
-- Proof-only: the circle is infinite.
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Complex polynomials on the unit circle

The conjugate reflection `reflect N (P.map conj)` of a complex polynomial `P` of degree at most
`N` takes the value `x ^ N * conj (P ((conj x)⁻¹))` at each `x ≠ 0`, so on the unit circle it
takes the value `z ^ N * conj (P z)`. A complex polynomial is determined by its values on the
unit circle.

## Main statements

* `Polynomial.eval_reflect_map_conj`, `Polynomial.eval_reflect_map_conj_circle`: the values of the
  conjugate reflection `reflect N (P.map conj)` of a complex polynomial, at a nonzero point and on
  the unit circle.
* `Polynomial.eq_of_eval_circle_eq`: two complex polynomials that agree on the unit circle are
  equal.
-/

public section

open ComplexConjugate Set

namespace Polynomial

/-- For a complex polynomial `P` of degree at most `N` and `x ≠ 0`, the conjugate reflection
`reflect N (P.map conj)` takes the value `x ^ N * conj (P ((conj x)⁻¹))` at `x`. -/
theorem eval_reflect_map_conj {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {x : ℂ}
    (hx : x ≠ 0) :
    (reflect N (P.map (starRingEnd ℂ))).eval x = x ^ N * conj (P.eval (conj x)⁻¹) := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ N (P.map (starRingEnd ℂ))
    (by rwa [natDegree_map])
  rw [invOf_eq_inv, inv_inv, ← eval, ← eval, eval_map] at h
  have h2 : eval₂ (starRingEnd ℂ) x⁻¹ P = conj (P.eval (conj x)⁻¹) := by
    rw [← map_inv₀, ← eval₂_hom, starRingEnd_self_apply]
  rw [h2] at h
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]

/-- On the unit circle, the conjugate reflection `reflect N (P.map conj)` of a complex polynomial
`P` of degree at most `N` takes the value `z ^ N * conj (P z)`. -/
theorem eval_reflect_map_conj_circle {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) (z : Circle) :
    (reflect N (P.map (starRingEnd ℂ))).eval (z : ℂ) = (z : ℂ) ^ N * conj (P.eval (z : ℂ)) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  rw [eval_reflect_map_conj hP hz, ← map_inv₀, Complex.inv_eq_conj (Circle.norm_coe z),
    starRingEnd_self_apply]

/-- Two complex polynomials that take the same value at every point of the unit circle are
equal. -/
theorem eq_of_eval_circle_eq {P Q : ℂ[X]} (h : ∀ z : Circle, P.eval (z : ℂ) = Q.eval (z : ℂ)) :
    P = Q := by
  have hinf : (range ((↑) : Circle → ℂ)).Infinite :=
    infinite_range_of_injective (α := Circle) Circle.coe_injective
  exact eq_of_infinite_eval_eq _ _ (hinf.mono (by rintro _ ⟨z, rfl⟩; exact h z))

end Polynomial
