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
* `Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence, `z 𝐅′(𝐚; 𝐛; z)` is
  the series `∑ₙ n cₙ zⁿ`.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
-/

public section

noncomputable section

namespace Complex

/-- Inside the disk of convergence of Mathlib's series `regularizedHGFun a b`, `z` times its
derivative is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  obtain ⟨r, hzr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hzr
  -- the series converges on the closed ball of radius `r` about `0`
  have hball (w : ℂ) (hw : ‖w‖ ≤ r) :
      w ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hw)) hr
  have heq : regularizedHGFun a b =ᶠ[nhds z]
      fun w => ∑' n, regularizedHGFunCoeff a b n * w ^ n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr)] with w hw
    exact (hasSum_regularizedHGFun_of_mem_eball
      (hball w (mem_ball_zero_iff.mp hw).le)).tsum_eq.symm
  have hd := hasSum_deriv_of_summable_norm
    (summable_norm_regularizedHGFun_of_mem_eball (hball (r : ℂ) (by simp)))
    (F := fun n w => regularizedHGFunCoeff a b n * w ^ n) (U := Metric.ball 0 r)
    (fun n => ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => ?_) (mem_ball_zero_iff.mpr hzr)
  · rw [heq.deriv_eq]
    refine (hd.mul_left z).congr_fun fun n => ?_
    simp only [deriv_const_mul_field', deriv_pow_field]
    rcases n with _ | n
    · simp
    · rw [add_tsub_cancel_right]
      push_cast
      ring
  · rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg r.coe_nonneg]
    gcongr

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

end Complex
