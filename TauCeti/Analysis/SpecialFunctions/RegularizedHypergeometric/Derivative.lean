/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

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
* `Complex.mul_regularizedHGFunCoeff_cons_left`: the coefficient relation
  `(n + a₀) cₙ(a₀, 𝐚; 𝐛) = a₀ cₙ(a₀ + 1, 𝐚; 𝐛)` for an upper parameter.
* `Complex.hasSum_mul_deriv_regularizedHGFun`: on the unit disk, `z 𝐅′(𝐚; 𝐛; z)` is the series
  `∑ₙ n cₙ zⁿ`, when there is at most one more upper than lower parameter.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
-/

public section

noncomputable section

namespace Complex

/-- The lowering relation for a lower parameter `u` of the entire regularized hypergeometric
series: `(u − 1) 𝐅(𝐚; 𝐛; z) + z 𝐅′(𝐚; 𝐛; z) = 𝐅(𝐚; 𝐛 with u replaced by u − 1; z)`, for all
parameters and every `z`, when there are at most as many upper as lower parameters. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {u : ℂ} (hu : u ∈ b) (z : ℂ) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  have hcard : a.card ≤ ((u - 1) ::ₘ b.erase u).card := by
    rwa [Multiset.card_cons, ← Multiset.card_cons u, Multiset.cons_erase hu]
  -- `z 𝐅′(z)` is the series `∑ₙ n cₙ zⁿ`
  have hd : HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine ((hasSum_deriv_regularizedHGFun h z).mul_left z).congr_fun fun n => ?_
    push_cast
    ring
  refine (((hasSum_regularizedHGFun h z).mul_left (u - 1)).add hd).unique
    ((hasSum_regularizedHGFun hcard z).congr_fun fun n => ?_)
  rw [← mul_regularizedHGFunCoeff_of_mem_right a n hu]
  ring

/-- The coefficient relation for an upper parameter `a₀` of the regularized hypergeometric series:
`(n + a₀) cₙ(a₀, 𝐚; 𝐛) = a₀ cₙ(a₀ + 1, 𝐚; 𝐛)`, both sides containing the Pochhammer symbol
`(a₀)ₙ₊₁`. -/
theorem mul_regularizedHGFunCoeff_cons_left (a₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    (n + a₀) * regularizedHGFunCoeff (a₀ ::ₘ a) b n =
      a₀ * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) b n := by
  -- `(n + a₀) (a₀)ₙ = a₀ (a₀ + 1)ₙ`, both being `(a₀)ₙ₊₁`.
  have hpoch : (n + a₀) * (ascPochhammer ℂ n).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
    have h₁ := ascPochhammer_succ_eval n a₀
    have h₂ : (ascPochhammer ℂ (n + 1)).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    linear_combination h₂ - h₁
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * hpoch

/-- When there is at most one more upper than lower parameter, on the open unit disk `z` times the
derivative of Mathlib's series `regularizedHGFun a b` is the sum of the series `∑ₙ n cₙ zⁿ`, where
`cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  have h' : (a.map (· + 1)).card ≤ (b.map (· + 1)).card + 1 := by simpa using h
  rw [deriv_regularizedHGFun (enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h hz)]
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
  rw [← mul_assoc]
  refine ((hasSum_regularizedHGFun_of_card_le_add_one h' hz).mul_left (z * a.prod)).congr_fun
    fun n => ?_
  push_cast
  linear_combination z ^ (n + 1) * mul_regularizedHGFunCoeff (a := a) (b := b) n

end Complex
