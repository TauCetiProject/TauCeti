/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The lowering relation of the entire regularized hypergeometric series

When there are at most as many upper as lower parameters, the regularized hypergeometric series
`𝐅(𝐚; 𝐛; z) = Complex.regularizedHGFun a b z` is entire, and a first-order relation lowers each of
its lower parameters:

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
* `Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence, `z 𝐅′(𝐚; 𝐛; z)` is
  the series `∑ₙ n cₙ zⁿ`.
* `Complex.iteratedDeriv_regularizedHGFun_zero`, `Complex.hasSum_regularizedHGFun_zero_add`: without
  upper parameters the derivative raises every lower parameter by `1`, which gives the iterated
  derivatives and the Taylor expansion at any centre.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- Inside the disk of convergence of Mathlib's series `regularizedHGFun a b`, `z` times its
derivative is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  exact HasFPowerSeriesOnBall.hasSum_mul_deriv_ofScalars
    ((regularizedHGFunSeries a b).hasFPowerSeriesOnBall (bot_le.trans_lt hz)) hz

/-- The lowering relation for a lower parameter `u` of the entire regularized hypergeometric
series: `(u − 1) 𝐅(𝐚; 𝐛; z) + z 𝐅′(𝐚; 𝐛; z) = 𝐅(𝐚; 𝐛 with u replaced by u − 1; z)`, for all
parameters and every `z`, when there are at most as many upper as lower parameters. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {u : ℂ} (hu : u ∈ b) (z : ℂ) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  have hcard : a.card ≤ ((u - 1) ::ₘ b.erase u).card := by
    rwa [Multiset.card_cons, ← Multiset.card_cons u, Multiset.cons_erase hu]
  refine (((hasSum_regularizedHGFun h z).mul_left (u - 1)).add
    (hasSum_mul_deriv_regularizedHGFun (by simp [radius_regularizedHGFunSeries_eq_top h]))).unique
    ((hasSum_regularizedHGFun hcard z).congr_fun fun n => ?_)
  rw [← mul_regularizedHGFunCoeff_of_mem_right a n hu]
  ring

/-- The iterated derivatives of `₀F_q`: for every multiset `𝐛` of complex lower parameters, the
`n`-th derivative of `𝐅(; 𝐛; z)` is `𝐅(; 𝐛 + n; z)`, with every lower parameter raised by `n`. -/
theorem iteratedDeriv_regularizedHGFun_zero (b : Multiset ℂ) (n : ℕ) :
    iteratedDeriv n (regularizedHGFun 0 b) = regularizedHGFun 0 (b.map (· + (n : ℂ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, ih, (hasDerivAt_regularizedHGFun (by simp)).deriv]
    simp [Multiset.map_map, add_assoc]

/-- **Taylor expansion of `₀F_q`**: for every multiset `𝐛` of complex lower parameters and all
complex `x`, `y`, `𝐅(; 𝐛; x + y) = ∑ₙ yⁿ / n! 𝐅(; 𝐛 + n; x)`. -/
theorem hasSum_regularizedHGFun_zero_add (b : Multiset ℂ) (x y : ℂ) :
    HasSum (fun n : ℕ => y ^ n / n ! * regularizedHGFun 0 (b.map (· + (n : ℂ))) x)
      (regularizedHGFun 0 b (x + y)) := by
  have h := hasSum_taylorSeries_of_entire
    (differentiable_regularizedHGFun_of_card_le (a := 0) (b := b) (by simp)) x (x + y)
  refine h.congr_fun fun n => ?_
  rw [iteratedDeriv_regularizedHGFun_zero, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
  ring

end Complex
