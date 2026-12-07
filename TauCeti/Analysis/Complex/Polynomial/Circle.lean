/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
-- Proof-only: the circle is infinite, and the values of a reflected polynomial.
import TauCeti.Algebra.Polynomial.Reverse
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
* `Polynomial.eval_mul_reflect_map_conj_circle`: the value `z ^ n * ‖q z‖ ^ 2` of
  `q * reflect n (q.map conj)` on the unit circle.
* `Polynomial.rootMultiplicity_mul_reflect_map_conj`: the root multiplicities of
  `q * reflect N (q.map conj)`.
* `Complex.inv_conj_eq_self_of_norm_eq_one`: `(conj z)⁻¹ = z` for `‖z‖ = 1`.
* `Polynomial.funext_on_circle`: two complex polynomials that agree on the unit circle are
  equal.
-/

public section

open ComplexConjugate Set

/-- A complex number of norm `1` is the inverse of its conjugate. -/
theorem Complex.inv_conj_eq_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : (conj z)⁻¹ = z := by
  rw [← map_inv₀, Complex.inv_eq_conj h, starRingEnd_self_apply]

namespace Polynomial

/-- For a complex polynomial `P` of degree at most `N` and `x ≠ 0`, the conjugate reflection
`reflect N (P.map conj)` takes the value `x ^ N * conj (P ((conj x)⁻¹))` at `x`. -/
theorem eval_reflect_map_conj {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {x : ℂ}
    (hx : x ≠ 0) :
    (reflect N (P.map (starRingEnd ℂ))).eval x = x ^ N * conj (P.eval (conj x)⁻¹) := by
  have h := eval_reflect_comp_X_sub_C (a₀ := 0) (d := N) (P := P.map (starRingEnd ℂ))
    (by rwa [natDegree_map]) hx
  simp only [C_0, sub_zero, comp_X] at h
  rw [h, ← eval_map_apply, map_inv₀, starRingEnd_self_apply]

/-- On the unit circle, the conjugate reflection `reflect N (P.map conj)` of a complex polynomial
`P` of degree at most `N` takes the value `z ^ N * conj (P z)`. -/
theorem eval_reflect_map_conj_circle {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) (z : Circle) :
    (reflect N (P.map (starRingEnd ℂ))).eval (z : ℂ) = (z : ℂ) ^ N * conj (P.eval (z : ℂ)) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  rw [eval_reflect_map_conj hP hz, Complex.inv_conj_eq_self_of_norm_eq_one (Circle.norm_coe z)]

/-- On the unit circle, `q * reflect n (q.map conj)` takes the value `z ^ n * ‖q z‖ ^ 2` for a
complex polynomial `q` of degree at most `n`. -/
theorem eval_mul_reflect_map_conj_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (z : Circle) :
    (q * reflect n (q.map (starRingEnd ℂ))).eval (z : ℂ) =
      (z : ℂ) ^ n * ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_mul, eval_reflect_map_conj_circle hq, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- For `q` of degree at most `N` and `α ≠ 0`, the multiplicity of `α` as a root of
`q * reflect N (q.map conj)` is the sum of the multiplicities of `α` and `(conj α)⁻¹` as roots
of `q`. -/
theorem rootMultiplicity_mul_reflect_map_conj {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {α : ℂ}
    (hα : α ≠ 0) :
    (q * reflect N (q.map (starRingEnd ℂ))).rootMultiplicity α =
      q.rootMultiplicity α + q.rootMultiplicity (conj α)⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hr : reflect N (q.map (starRingEnd ℂ)) ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hq0
  rw [rootMultiplicity_mul (mul_ne_zero hq0 hr),
    rootMultiplicity_reflect_eq_inv _ (by rwa [natDegree_map]) hα,
    eq_rootMultiplicity_map (starRingEnd ℂ).injective (conj α)⁻¹, map_inv₀, starRingEnd_self_apply]

/-- Two complex polynomials that take the same value at every point of the unit circle are
equal. -/
theorem funext_on_circle {P Q : ℂ[X]} (h : ∀ z : Circle, P.eval (z : ℂ) = Q.eval (z : ℂ)) :
    P = Q := by
  have hinf : (range ((↑) : Circle → ℂ)).Infinite :=
    infinite_range_of_injective (α := Circle) Circle.coe_injective
  exact eq_of_infinite_eval_eq _ _ (hinf.mono (by rintro _ ⟨z, rfl⟩; exact h z))

end Polynomial
