/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The lowering relation of the regularized hypergeometric series

Inside the disk of convergence of the regularized hypergeometric series
`𝐅(𝐚; 𝐛; z) = Complex.regularizedHGFun a b z`, a first-order relation lowers each lower parameter:

```text
(z d/dz + u − 1) 𝐅(𝐚; u, 𝐛′; z) = 𝐅(𝐚; u − 1, 𝐛′; z)                (u a lower parameter)
```

This is the regularized form of the contiguous relation
`(z d/dz + b − 1) F = (b − 1) F(b − 1)` for `ₚF_q` (DLMF §16.3(i)); it comes from
`(u − 1 + n) / Γ(u + n) = 1 / Γ(u − 1 + n)`, read as Mathlib's
`Complex.mul_regularizedHGFunCoeff_of_mem_right`, and needs no pole-avoidance hypothesis.

Together with the shift `Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul` of
`TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Shift.lean`, it gives the
second-order equations of the particular solutions of inhomogeneous Bessel equations built from
`𝐅(1; b₁, b₂; −z²/4)`, such as the Struve and Lommel functions.

## Main results

* `Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`: the lowering relation for a
  lower parameter.
* `Complex.hasFPowerSeriesOnBall_regularizedHGFun`: on its open disk of convergence,
  `𝐅(𝐚; 𝐛; ·)` has the power series of its coefficients.
* `Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence, `z 𝐅′(𝐚; 𝐛; z)` is
  the series `∑ₙ n cₙ zⁿ`.
* `Complex.iteratedDeriv_regularizedHGFun_of_card_le`, `Complex.hasSum_regularizedHGFun_add`: for
  `𝐚.card ≤ 𝐛.card`, the `n`-th derivative of `𝐅(𝐚; 𝐛; z)` is `∏ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; z)`, which
  gives the Taylor expansion at any centre; `Complex.iteratedDeriv_regularizedHGFun_zero` is the
  case without upper parameters.
* `Complex.hasSum_regularizedHGFun_zero_singleton_add`,
  `Complex.hasSum_neg_pow_mul_regularizedHGFun_zero_singleton`: the Taylor expansion of `₀F₁`,
  `𝐅(; b; x + y) = ∑ⱼ yʲ / j! 𝐅(; b + j; x)`, and its value `1 / Γ(b)` at `y = -x`.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- On the open disk of convergence of Mathlib's series, `regularizedHGFun a b` has the power
series with the coefficients `regularizedHGFunCoeff a b`. -/
theorem hasFPowerSeriesOnBall_regularizedHGFun {a b : Multiset ℂ}
    (hr : 0 < (regularizedHGFunSeries a b).radius) :
    HasFPowerSeriesOnBall (regularizedHGFun a b)
      (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff a b)) 0
      (regularizedHGFunSeries a b).radius :=
  TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow hr fun _ hz =>
    hasSum_regularizedHGFun_of_mem_eball hz

/-- Inside the disk of convergence of Mathlib's series `regularizedHGFun a b`, `z` times its
derivative is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) :=
  (hasFPowerSeriesOnBall_regularizedHGFun (bot_le.trans_lt hz)).hasSum_mul_deriv_ofScalars hz

/-- Lower a parameter `u` inside the open disk of convergence of the original series.
The coefficient identity gives convergence of the lowered series at the same point. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right_of_mem_ball
    {a b : Multiset ℂ} {u z : ℂ} (hu : u ∈ b) (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  have h := hasSum_regularizedHGFun_of_mem_eball (a := a) (b := b) (z := z)
    (by simpa [Metric.mem_eball] using hz)
  rw [regularizedHGFun_eq_tsum a ((u - 1) ::ₘ b.erase u)]
  refine (HasSum.tsum_eq (((h.mul_left (u - 1)).add
    (hasSum_mul_deriv_regularizedHGFun hz)).congr_fun fun n => ?_)).symm
  rw [← mul_regularizedHGFunCoeff_of_mem_right a n hu]
  ring

/-- The lowering relation for a lower parameter `u` of the entire regularized hypergeometric
series: `(u − 1) 𝐅(𝐚; 𝐛; z) + z 𝐅′(𝐚; 𝐛; z) = 𝐅(𝐚; 𝐛 with u replaced by u − 1; z)`, for all
parameters and every `z`, when there are at most as many upper as lower parameters. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {u : ℂ} (hu : u ∈ b) (z : ℂ) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  exact sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right_of_mem_ball hu
    (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- The iterated derivatives of the entire series: for multisets `𝐚`, `𝐛` of complex parameters
with `𝐚.card ≤ 𝐛.card`, the `n`-th derivative of `𝐅(𝐚; 𝐛; z)` is `∏ᵢ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; z)`,
with every parameter raised by `n` and `(a)ₙ` the rising factorial. -/
theorem iteratedDeriv_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (n : ℕ) :
    iteratedDeriv n (regularizedHGFun a b) = fun z =>
      (a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) z := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    funext z
    have hcard : (a.map (· + (n : ℂ))).card ≤ (b.map (· + (n : ℂ))).card := by simpa using h
    rw [iteratedDeriv_succ, ih, ((hasDerivAt_regularizedHGFun
      (by simp [radius_regularizedHGFunSeries_eq_top hcard])).const_mul _).deriv]
    simp only [Multiset.map_map, Function.comp_def, Nat.cast_succ, add_assoc,
      ascPochhammer_succ_eval, Multiset.prod_map_mul, mul_assoc]

/-- The iterated derivatives of `₀F_q`: for every multiset `𝐛` of complex lower parameters, the
`n`-th derivative of `𝐅(; 𝐛; z)` is `𝐅(; 𝐛 + n; z)`, with every lower parameter raised by `n`. -/
theorem iteratedDeriv_regularizedHGFun_zero (b : Multiset ℂ) (n : ℕ) :
    iteratedDeriv n (regularizedHGFun 0 b) = regularizedHGFun 0 (b.map (· + (n : ℂ))) := by
  simp [iteratedDeriv_regularizedHGFun_of_card_le (a := 0) (b := b) (by simp)]

/-- **Taylor expansion of the entire series**: for multisets `𝐚`, `𝐛` of complex parameters with
`𝐚.card ≤ 𝐛.card` and all complex `x`, `y`,
`𝐅(𝐚; 𝐛; x + y) = ∑ₙ yⁿ / n! ∏ᵢ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; x)`. -/
theorem hasSum_regularizedHGFun_add {a b : Multiset ℂ} (h : a.card ≤ b.card) (x y : ℂ) :
    HasSum (fun n : ℕ => y ^ n / n ! * ((a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) x))
      (regularizedHGFun a b (x + y)) := by
  refine (hasSum_taylorSeries_of_entire (differentiable_regularizedHGFun_of_card_le h) x
    (x + y)).congr_fun fun n => ?_
  rw [iteratedDeriv_regularizedHGFun_of_card_le h, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
  ring

/-- **Taylor expansion of `₀F₁`**: for every complex `b`, `x`, `y`, with
`𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`, `𝐅(b; x + y) = ∑ⱼ yʲ / j! 𝐅(b + j; x)`. -/
theorem hasSum_regularizedHGFun_zero_singleton_add (b x y : ℂ) :
    HasSum (fun j : ℕ => y ^ j / j ! * regularizedHGFun 0 {b + j} x)
      (regularizedHGFun 0 {b} (x + y)) := by
  simpa using hasSum_regularizedHGFun_add (a := 0) (b := {b}) (by simp) x y

/-- For every complex `b` and `x`, with `𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`,
`∑ⱼ (-x)ʲ / j! 𝐅(b + j; x) = 1 / Γ(b)`, where `1 / Γ(b)` is `0` at the poles of `Γ`. -/
theorem hasSum_neg_pow_mul_regularizedHGFun_zero_singleton (b x : ℂ) :
    HasSum (fun j : ℕ => (-x) ^ j / j ! * regularizedHGFun 0 {b + j} x) (Gamma b)⁻¹ := by
  simpa using hasSum_regularizedHGFun_zero_singleton_add b x (-x)

/-- The derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` on the slit plane inside the convergence disk. -/
theorem hasDerivAt_cpow_mul_regularizedHGFun {a b : Multiset ℂ} {γ z : ℂ}
    (hz : z ∈ slitPlane) (hr : ‖z‖ₑ < (regularizedHGFunSeries a (γ ::ₘ b)).radius) :
    HasDerivAt (fun w => w ^ (γ - 1) * regularizedHGFun a (γ ::ₘ b) w)
      (z ^ (γ - 1 - 1) * regularizedHGFun a ((γ - 1) ::ₘ b) z) z := by
  have h := sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right_of_mem_ball
    (Multiset.mem_cons_self γ b) hr
  rw [Multiset.erase_cons_head] at h
  refine (((hasDerivAt_id z).cpow_const hz).mul
    (hasDerivAt_regularizedHGFun hr).differentiableAt.hasDerivAt).congr_deriv ?_
  rw [id, ← h, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (γ - 1)]
  ring

end Complex
