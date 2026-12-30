/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chebyshev's association inequality

Two real functions `f` and `g` that vary together are positively correlated: if `f` and `g`
monovary, `μ` is a finite measure on `α`, and `f`, `g` and `f g` are integrable, then
`(∫ f) (∫ g) ≤ μ(α) ∫ f g`. This is the integral form of Mathlib's
`Monovary.sum_mul_sum_le_card_mul_sum`, and is proved by integrating the rearrangement inequality
`f x g y + f y g x ≤ f x g x + f y g y` over `μ.prod μ`.

## Main statements

* `Monovary.integral_mul_integral_le`: Chebyshev's association inequality for a finite measure.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, Theorem 236.
-/

public section

open MeasureTheory

/-- **Chebyshev's association inequality.** If two real functions `f` and `g` monovary, and `f`,
`g` and `f * g` are integrable for a finite measure `μ`, then `(∫ f) * ∫ g ≤ μ(α) * ∫ f * g`. Under
a probability measure this says that `f` and `g` are positively correlated. -/
theorem Monovary.integral_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (h : Monovary f g) (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  have hle : ∫ z : α × α, (f z.1 * g z.2 + g z.1 * f z.2) ∂μ.prod μ ≤
      ∫ z : α × α, (f z.1 * g z.1 + f z.2 * g z.2) ∂μ.prod μ :=
    integral_mono ((hf.mul_prod hg).add (hg.mul_prod hf)) ((hfg.comp_fst μ).add (hfg.comp_snd μ))
      fun z ↦ by simpa only [mul_comm (g z.1) (f z.2)] using h.mul_add_mul_le_mul_add_mul z.1 z.2
  rw [integral_add (hf.mul_prod hg) (hg.mul_prod hf),
    integral_add (hfg.comp_fst μ) (hfg.comp_snd μ), integral_prod_mul, integral_prod_mul,
    integral_fun_fst (fun x ↦ f x * g x), integral_fun_snd (fun x ↦ f x * g x), smul_eq_mul] at hle
  linarith
