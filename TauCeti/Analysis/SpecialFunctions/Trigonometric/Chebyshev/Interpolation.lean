/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.LinearAlgebra.Lagrange

/-!
# Interpolation at the Chebyshev points

Let `f` be `n + 1` times continuously differentiable on `[-1, 1]`, with `(n + 1)`-th derivative
bounded by `M` there. The polynomial interpolating `f` at the `n + 1` Chebyshev points
`chebyshevRoot (n + 1) i`, `i ≤ n`, the zeros of `T (n + 1)`, differs from `f` by at most
`M / (2 ^ n (n + 1)!)` on `[-1, 1]`. By Cauchy's formula `TauCeti.exists_sub_eval_interpolate_eq`
the error at `x` is `f⁽ⁿ⁺¹⁾(ξ) / (n + 1)!` times the node polynomial at `x`, and the node polynomial
of the Chebyshev points is `T (n + 1) / 2 ^ n` (`TauCeti.nodal_chebyshevRoot`), of absolute value
at most `2⁻ⁿ` on `[-1, 1]`.

The bound is attained. Interpolating `x ↦ x ^ (n + 1)`, whose `(n + 1)`-th derivative is the
constant `(n + 1)!`, errs by exactly the node polynomial `T (n + 1) / 2 ^ n`, which takes the value
`2⁻ⁿ` at `x = 1`.

## Main declarations

* `TauCeti.abs_sub_eval_interpolate_chebyshevRoot_le`: the interpolation error at the `n + 1`
  Chebyshev points is at most `M / (2 ^ n (n + 1)!)` on `[-1, 1]`.
* `TauCeti.sub_eval_interpolate_chebyshevRoot_pow`: interpolating `x ↦ x ^ (n + 1)` at these
  points errs by exactly `T (n + 1) / 2 ^ n`.
* `TauCeti.one_sub_eval_interpolate_chebyshevRoot_pow`: at `x = 1` this error is `2⁻ⁿ`, the
  bound of `TauCeti.abs_sub_eval_interpolate_chebyshevRoot_le` for `M = (n + 1)!`.
-/

public section

namespace TauCeti

open Polynomial Polynomial.Chebyshev Set
open scoped Nat

/-- **Interpolation at the Chebyshev points.** Let `f` be `n + 1` times continuously
differentiable on `[-1, 1]`, with `(n + 1)`-th derivative within `[-1, 1]` bounded in absolute
value by `M` there. On `[-1, 1]` the polynomial interpolating `f` at the `n + 1` Chebyshev points
`chebyshevRoot (n + 1) i`, `i ≤ n`, differs from `f` by at most `M / (2 ^ n (n + 1)!)`. -/
theorem abs_sub_eval_interpolate_chebyshevRoot_le (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc (-1) 1)) {M : ℝ}
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |iteratedDerivWithin (n + 1) f (Icc (-1) 1) y| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ f (chebyshevRoot (n + 1) i))).eval x| ≤
      M / (2 ^ n * ((n + 1)! : ℝ)) := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_eval_interpolate_eq (s := Finset.range (n + 1))
    (v := chebyshevRoot (n + 1)) (by simpa using hf) (chebyshevRoot_injOn (n + 1))
    (fun i _ ↦ chebyshevRoot_mem_Icc _ _) hx
  simp only [Finset.card_range, Function.comp_def] at h
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ξ hξ)
  rw [h, abs_mul, abs_div, Nat.abs_cast]
  calc |iteratedDerivWithin (n + 1) f (Icc (-1) 1) ξ| / ((n + 1)! : ℝ) *
        |(Lagrange.nodal (Finset.range (n + 1)) (chebyshevRoot (n + 1))).eval x|
      ≤ M / ((n + 1)! : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        gcongr
        exacts [hM ξ hξ, abs_eval_nodal_chebyshevRoot_le n hx]
    _ = M / (2 ^ n * ((n + 1)! : ℝ)) := by ring

/-- Interpolating `x ↦ x ^ (n + 1)` at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`,
`i ≤ n`, errs by exactly the node polynomial `T (n + 1) / 2 ^ n`. -/
theorem sub_eval_interpolate_chebyshevRoot_pow (n : ℕ) (x : ℝ) :
    x ^ (n + 1) - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ chebyshevRoot (n + 1) i ^ (n + 1))).eval x =
      (T ℝ ((n : ℤ) + 1)).eval x / 2 ^ n := by
  have h := Lagrange.interpolate_pow_card (chebyshevRoot_injOn (n + 1))
  rw [Finset.card_range] at h
  rw [h, nodal_chebyshevRoot]
  simp [div_eq_inv_mul]

/-- At `x = 1` the interpolant of `x ↦ x ^ (n + 1)` at the `n + 1` Chebyshev points errs by
`2⁻ⁿ`. As the `(n + 1)`-th derivative of this function is the constant `(n + 1)!`, this is the
bound of `TauCeti.abs_sub_eval_interpolate_chebyshevRoot_le` with `M = (n + 1)!`, which is
therefore attained. -/
theorem one_sub_eval_interpolate_chebyshevRoot_pow (n : ℕ) :
    1 - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ chebyshevRoot (n + 1) i ^ (n + 1))).eval 1 = ((2 : ℝ) ^ n)⁻¹ := by
  simpa [T_eval_one] using sub_eval_interpolate_chebyshevRoot_pow n 1

end TauCeti
