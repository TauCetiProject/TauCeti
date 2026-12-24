/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Divided differences of polynomials

The divided difference of a polynomial `p = ∑ₙ cₙ Xⁿ` is the polynomial
`Dp(a, b) = ∑ₙ cₙ ∑_{k < n} aᵏ bⁿ⁻¹⁻ᵏ` in the two points, whose coefficient of `aⁱ bʲ` is
`c_{i+j+1}`. It is the difference quotient `(p(b) - p(a)) / (b - a)` off the diagonal and the
derivative `p'(a)` on it, so it is Mathlib's `dslope` of the evaluation map.

## Main results

* `Polynomial.dslope_eval_eq_sum`: `dslope (p.eval ·) a b = ∑ₙ cₙ ∑_{k < n} aᵏ bⁿ⁻¹⁻ᵏ`.
* `Polynomial.dslope_eval_map_algebraMap`: divided differences commute with extension of
  scalars, for instance from real to complex polynomials.
-/

public section

open Finset

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The divided difference of a polynomial is the polynomial `∑ₙ cₙ ∑_{k < n} aᵏ bⁿ⁻¹⁻ᵏ` in the
two points: on the diagonal both sides are `p'(a)`, and off it both are the difference quotient. -/
theorem dslope_eval_eq_sum (p : 𝕜[X]) (a b : 𝕜) :
    dslope (fun x ↦ p.eval x) a b =
      p.sum fun n c ↦ c * ∑ k ∈ range n, a ^ k * b ^ (n - 1 - k) := by
  by_cases h : b = a
  · subst h
    rw [dslope_same, Polynomial.deriv, derivative_eval]
    refine sum_congr rfl fun n _ ↦ ?_
    have hk : ∀ k ∈ range n, b ^ k * b ^ (n - 1 - k) = b ^ (n - 1) := fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.1 hk))]
    dsimp only
    rw [sum_congr rfl hk, sum_const, card_range, nsmul_eq_mul, mul_assoc]
  · rw [dslope_of_ne _ h, slope_def_field, div_eq_iff (sub_ne_zero.2 h)]
    simp only [eval_eq_sum, Polynomial.sum_def, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    linear_combination p.coeff n * geom_sum₂_mul a b n

/-- Divided differences of polynomials commute with extension of scalars: at points of the base
field, the `dslope` of the mapped polynomial is the image of the `dslope` of the polynomial. -/
theorem dslope_eval_map_algebraMap {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [Algebra 𝕜 𝕜']
    (p : 𝕜[X]) (a b : 𝕜) :
    dslope (fun x ↦ (p.map (algebraMap 𝕜 𝕜')).eval x) (algebraMap 𝕜 𝕜' a) (algebraMap 𝕜 𝕜' b) =
      algebraMap 𝕜 𝕜' (dslope (fun x ↦ p.eval x) a b) := by
  have heval (r : 𝕜[X]) (z : 𝕜) :
      (r.map (algebraMap 𝕜 𝕜')).eval (algebraMap 𝕜 𝕜' z) = algebraMap 𝕜 𝕜' (r.eval z) := by
    rw [eval_map, eval₂_at_apply]
  by_cases h : b = a
  · subst h
    rw [dslope_same, dslope_same, Polynomial.deriv, Polynomial.deriv, derivative_map, heval]
  · rw [dslope_of_ne _ h, dslope_of_ne _ ((algebraMap 𝕜 𝕜').injective.ne h), slope_def_field,
      slope_def_field, heval, heval, map_div₀, map_sub, map_sub]

end Polynomial
