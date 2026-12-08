/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Lowering relations of the entire regularized hypergeometric series

When there are at most as many upper as lower parameters, the regularized hypergeometric series
`𝐅(𝐚; 𝐛; z) = Complex.regularizedHGFun a b z` is entire, and two first-order relations lower its
lower parameters:

```text
(z d/dz + u − 1) 𝐅(𝐚; u, 𝐛′; z) = 𝐅(𝐚; u − 1, 𝐛′; z)                (u a lower parameter)
𝐅(1; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹ + z 𝐅(1; 𝐛 + 1; z)
```

The first is the regularized form of the contiguous relation
`(z d/dz + b − 1) F = (b − 1) F(b − 1)` for `ₚF_q` (DLMF §16.3(i)); it comes from
`1/Γ(u + n) = (u − 1 + n)⁻¹ · 1/Γ(u − 1 + n)`, read as Mathlib's
`Complex.mul_regularizedHGFunCoeff_of_mem_right`, and needs no pole-avoidance hypothesis. The
second, for the upper parameter `1`, shifts every lower parameter by one: the `(n + 1)`-st
coefficient `1/∏ⱼ Γ(bⱼ + n + 1)` of the left side is the `n`-th coefficient of
`𝐅(1; 𝐛 + 1; ·)`.

Together they give the second-order equations of the particular solutions of inhomogeneous Bessel
equations built from `𝐅(1; b₁, b₂; −z²/4)`, such as the Struve and Lommel functions.

## Main results

* `Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`: the lowering relation for a
  lower parameter.
* `Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`: the shift of the lower parameters of
  `𝐅(1; 𝐛; ·)`.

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

/-- The shift of the lower parameters of the entire series with upper parameter `1`:
`𝐅(1; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹ + z 𝐅(1; 𝐛 + 1; z)`, for all lower parameters (at least one) and every
`z`. -/
theorem regularizedHGFun_one_left_eq_inv_prod_add_mul {b : Multiset ℂ} (hb : 1 ≤ b.card) (z : ℂ) :
    regularizedHGFun {1} b z =
      ((b.map Gamma).prod)⁻¹ + z * regularizedHGFun {1} (b.map (· + 1)) z := by
  have hc : ({1} : Multiset ℂ).card ≤ b.card := by simpa using hb
  have hc' : ({1} : Multiset ℂ).card ≤ (b.map (· + 1)).card := by simpa using hb
  have hr := (hasSum_nat_add_iff 1 (f := fun n : ℕ => regularizedHGFunCoeff {1} b n * z ^ n)).mp
    (((hasSum_regularizedHGFun hc' z).mul_left z).congr_fun fun n => by
      simp only [regularizedHGFunCoeff_one_left, Multiset.map_map, Function.comp_def, pow_succ]
      push_cast
      simp only [add_assoc, add_comm (1 : ℂ)]
      ring)
  rw [Finset.range_one, Finset.sum_singleton] at hr
  rw [(hasSum_regularizedHGFun hc z).unique hr]
  simp [regularizedHGFunCoeff_one_left, add_comm]

end Complex
