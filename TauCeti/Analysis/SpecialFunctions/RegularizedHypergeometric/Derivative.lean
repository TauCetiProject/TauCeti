/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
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

* `Complex.hasFPowerSeriesOnBall_regularizedHGFun`: on its disk of convergence, Mathlib's series
  `regularizedHGFun a b` is represented by the power series of its coefficients.
* `Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`: the lowering relation for a
  lower parameter.
* `Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence, `z 𝐅′(𝐚; 𝐛; z)` is
  the series `∑ₙ n cₙ zⁿ`.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
-/

public section

noncomputable section

namespace Complex

/-- Mathlib's series `regularizedHGFun a b` is represented on its open disk of convergence by the
power series with coefficients `regularizedHGFunCoeff a b`, when that disk is not empty. -/
theorem hasFPowerSeriesOnBall_regularizedHGFun {a b : Multiset ℂ}
    (h : 0 < (regularizedHGFunSeries a b).radius) :
    HasFPowerSeriesOnBall (regularizedHGFun a b)
      (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff a b)) 0
      (regularizedHGFunSeries a b).radius := by
  -- `regularizedHGFun a b` is the sum of `regularizedHGFunSeries a b`, which is the series
  -- `ofScalars ℂ (regularizedHGFunCoeff a b)`.
  have hf := (regularizedHGFunSeries a b).hasFPowerSeriesOnBall h
  have hsum : (regularizedHGFunSeries a b).sum = regularizedHGFun a b :=
    funext fun z => by rw [regularizedHGFun]
  rw [hsum, regularizedHGFunSeries] at hf
  rw [regularizedHGFunSeries]
  exact hf

/-- Inside the disk of convergence of Mathlib's series `regularizedHGFun a b`, `z` times its
derivative is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  exact (hasFPowerSeriesOnBall_regularizedHGFun (bot_le.trans_lt hz)).hasSum_mul_deriv_ofScalars hz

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

end Complex
