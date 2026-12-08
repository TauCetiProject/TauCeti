/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The second moment along a line of real square-integrable functions

For real functions `f` and `g` in `L²(μ)`, the second moment of `f + t g` is a quadratic
polynomial in `t`. If `t = 0` minimises it, then `f` and `g` are orthogonal: this is the
variational form of the normal equations of a least-squares problem.

## Main results

* `MeasureTheory.MemLp.integral_add_const_mul_sq`:
  `∫ (f + t g)² = ∫ f² + 2 t ∫ f g + t² ∫ g²`.
* `MeasureTheory.MemLp.integral_mul_eq_zero_of_forall_integral_sq_le`: if
  `∫ f² ≤ ∫ (f + t g)²` for every `t`, then `∫ f g = 0`.

The expansion is adapted from `MSSS/Geostatistics/Equivalence.lean` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- The second moment of `f + t g`, for real `f` and `g` in `L²`, is the quadratic polynomial
`∫ f² + 2 t ∫ f g + t² ∫ g²` in `t`. -/
theorem MemLp.integral_add_const_mul_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    ∫ x, (f x + t * g x) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ + 2 * t * ∫ x, f x * g x ∂μ + t ^ 2 * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  calc ∫ x, (f x + t * g x) ^ 2 ∂μ
      = ∫ x, (f x ^ 2 + 2 * t * (f x * g x) + t ^ 2 * g x ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = _ := by
        rw [integral_add (f := fun x ↦ f x ^ 2 + 2 * t * (f x * g x))
          (hf.integrable_sq.add (hfg.const_mul (2 * t))) (hg.integrable_sq.const_mul (t ^ 2)),
          integral_add hf.integrable_sq (hfg.const_mul (2 * t)), integral_const_mul,
          integral_const_mul]

/-- If `t = 0` minimises the second moment of `f + t g`, for real `f` and `g` in `L²`, then
`f` and `g` are orthogonal. -/
theorem MemLp.integral_mul_eq_zero_of_forall_integral_sq_le (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (h : ∀ t : ℝ, ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ) :
    ∫ x, f x * g x ∂μ = 0 := by
  have hmin (t : ℝ) : 0 ≤ (∫ x, g x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t + 0 := by
    have ht := h t
    rw [hf.integral_add_const_mul_sq hg] at ht
    linarith
  have hd := discrim_le_zero hmin
  rw [discrim, mul_zero, sub_zero] at hd
  exact (mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm hd (sq_nonneg _)))).resolve_left two_ne_zero

end MeasureTheory
