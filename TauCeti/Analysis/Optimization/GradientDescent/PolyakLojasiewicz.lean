/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.PolyakLojasiewicz.Basic

/-!
# Linear convergence of gradient descent under the Polyak–Łojasiewicz condition

Let `f` be `K`-smooth and satisfy the Polyak–Łojasiewicz condition with modulus `μ`, and write
`f⋆ = ⨅ y, f y`. Sufficient decrease and the Polyak–Łojasiewicz inequality together give, for
`0 ≤ η` with `η * K ≤ 2`, the one-step contraction of the objective gap

`f (x - η • ∇ f x) - f⋆ ≤ (1 - 2 * μ * η * (1 - K * η / 2)) * (f x - f⋆)`,

and hence the linear rate `f (x k) - f⋆ ≤ (1 - 2 * μ * η * (1 - K * η / 2)) ^ k * (f x₀ - f⋆)`
along gradient descent. For the step `η = 1 / K` the factor is `1 - μ / K`. No convexity is
assumed, and the rate holds for every real `μ`; it is a linear rate when the factor lies in
`[0, 1)`. A factor below `0` can only occur when `f` is constant, and then both sides vanish.
Indeed, the modulus of a nonconstant `K`-smooth function never exceeds `K`, so for `0 < μ` the
factor `1 - μ / K` of the step `1 / K` lies in `[0, 1)`.

## Main statements

* `TauCeti.PolyakLojasiewicz.le_of_lipschitzSmoothWith`: `μ ≤ K` for a nonconstant
  `K`-smooth function.
* `TauCeti.PolyakLojasiewicz.apply_gradientStep_sub_iInf_le`: the one-step contraction.
* `TauCeti.gradientDescent_polyakLojasiewicz_rate_of_mul_le_two`: the linear rate for
  `0 ≤ η` with `η * K ≤ 2`.
* `TauCeti.gradientDescent_polyakLojasiewicz_rate`: the linear rate `(1 - μ / K) ^ k` for the
  step `1 / K`.

## References

* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and
  proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016,
  Theorem 1.
-/

public section

open scoped NNReal Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ}

/-- **The modulus is at most the smoothness constant.** If a `K`-smooth function satisfying the
Polyak–Łojasiewicz condition with modulus `μ` is not constant, then `μ ≤ K`. -/
theorem PolyakLojasiewicz.le_of_lipschitzSmoothWith (hpl : PolyakLojasiewicz μ f)
    (hf : LipschitzSmoothWith ℝ K f) {x y : E} (hxy : f y < f x) : μ ≤ K := by
  have hgap : 0 < f x - ⨅ z, f z := sub_pos.2 ((ciInf_le hpl.bddBelow y).trans_lt hxy)
  have h := (hpl.le x).trans (hf.norm_gradient_sq_le (fun z ↦ ciInf_le hpl.bddBelow z) x)
  nlinarith

/-- **One step of gradient descent under the Polyak–Łojasiewicz condition.** For a `K`-smooth
function satisfying the Polyak–Łojasiewicz condition with modulus `μ`, `0 ≤ η` and `η * K ≤ 2`,
the gradient step contracts the objective gap:
`f (gradientStep f η x) - ⨅ y, f y ≤ (1 - 2 * μ * η * (1 - K * η / 2)) * (f x - ⨅ y, f y)`. -/
theorem PolyakLojasiewicz.apply_gradientStep_sub_iInf_le (hpl : PolyakLojasiewicz μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) (x : E) :
    f (gradientStep f η x) - ⨅ y, f y ≤
      (1 - 2 * μ * η * (1 - K * η / 2)) * (f x - ⨅ y, f y) := by
  have hc : 0 ≤ η * (1 - K * η / 2) := mul_nonneg hη (by linarith)
  linear_combination hf.apply_gradientStep_le_sub_mul η x + mul_le_mul_of_nonneg_left (hpl.le x) hc

/-- **The linear rate of gradient descent under the Polyak–Łojasiewicz condition.** For a
`K`-smooth function satisfying the Polyak–Łojasiewicz condition with modulus `μ`, `0 ≤ η` and
`η * K ≤ 2`, the iterates of gradient descent satisfy
`f (x k) - ⨅ y, f y ≤ (1 - 2 * μ * η * (1 - K * η / 2)) ^ k * (f x₀ - ⨅ y, f y)`. -/
theorem gradientDescent_polyakLojasiewicz_rate_of_mul_le_two (hf : LipschitzSmoothWith ℝ K f)
    (hpl : PolyakLojasiewicz μ f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) (x₀ : E) (k : ℕ) :
    f (gradientDescent f η x₀ k) - ⨅ y, f y ≤
      (1 - 2 * μ * η * (1 - K * η / 2)) ^ k * (f x₀ - ⨅ y, f y) := by
  set q := 1 - 2 * μ * η * (1 - K * η / 2)
  have hstep := hpl.apply_gradientStep_sub_iInf_le hf hη hηK
  have hgap (x : E) : 0 ≤ f x - ⨅ y, f y := sub_nonneg.2 (ciInf_le hpl.bddBelow x)
  rcases le_or_gt 0 q with hq | hq
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [gradientDescent_succ, pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hq)
  · -- A negative factor forces every gap to vanish, since the gap after one step is nonnegative.
    have hzero (x : E) : f x - ⨅ y, f y = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right ((hgap _).trans (hstep x)) hq) (hgap x)
    rw [hzero, hzero, mul_zero]

/-- **The linear rate of gradient descent with step `1 / K` under the Polyak–Łojasiewicz
condition.** For a `K`-smooth function satisfying the Polyak–Łojasiewicz condition with modulus
`μ`, the iterates of gradient descent with step `1 / K` satisfy
`f (x k) - ⨅ y, f y ≤ (1 - μ / K) ^ k * (f x₀ - ⨅ y, f y)`. For `K = 0` the step and `μ / K` are
`0`, and the bound reads `f x₀ - ⨅ y, f y ≤ f x₀ - ⨅ y, f y`. -/
theorem gradientDescent_polyakLojasiewicz_rate (hf : LipschitzSmoothWith ℝ K f)
    (hpl : PolyakLojasiewicz μ f) (x₀ : E) (k : ℕ) :
    f (gradientDescent f (1 / K) x₀ k) - ⨅ y, f y ≤ (1 - μ / K) ^ k * (f x₀ - ⨅ y, f y) := by
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · simpa [hK] using hf.antitone_apply_gradientDescent le_rfl (by simp) x₀ k.zero_le
  have h := gradientDescent_polyakLojasiewicz_rate_of_mul_le_two (η := 1 / K) hf hpl
    (by positivity) (by rw [one_div, inv_mul_cancel₀ hK]; norm_num) x₀ k
  convert h using 3
  field_simp
  ring

end TauCeti
