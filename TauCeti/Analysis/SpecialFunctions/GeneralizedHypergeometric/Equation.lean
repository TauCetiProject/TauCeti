/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative

/-!
# The generalized hypergeometric differential equation

With `ϑ = z d/dz`, the function `w = 𝐅(a₁, …, a_p; b₁, …, b_q; ·)` satisfies (DLMF 16.8.3)

```text
ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0.
```

The operator `ϑ + c` is `TauCeti.shiftedEulerOp c`. Products of these operators are folds over
the lists of parameters; the factors commute, so the order of the lists does not matter.

On a power series `ϑ + c` multiplies the `n`-th coefficient by `c + n`, so on the disk of
convergence of Mathlib's series the equation is the recurrence
`(n + 1) ∏ⱼ (bⱼ + n) cₙ₊₁ = ∏ᵢ (aᵢ + n) cₙ` of its coefficients, which holds for all parameters.
This covers the whole plane when `p ≤ q`, and also when the series terminates, for any `p` and
`q`. For `p = q + 1` the equation extends from the unit disk to the cut plane by the identity
theorem. No parameter needs to avoid the poles of `Γ`.

The action of these operators on power series, their locality, their commuting with constants and
their preservation of analyticity are in
`TauCeti/Analysis/Calculus/EulerDeriv/OfScalars.lean`, using `TauCeti.shiftedEulerOp` from
`TauCeti/Analysis/Calculus/EulerDeriv/Shifted.lean`.

## Main results

* `Complex.regularizedHGFun_equation`: the equation for Mathlib's series on its open disk of
  convergence.
* `Complex.regularizedGeneralizedHypergeometric_equation`: the equation for `𝐅(𝐚; 𝐛; ·)` on its
  domain, for `p ≤ q + 1` and all parameters.
* `Complex.generalizedHypergeometric_equation`: the same for `F(𝐚; 𝐛; ·)`.

## References

* NIST Digital Library of Mathematical Functions, 16.8.3, <https://dlmf.nist.gov/16.8.E3>.
* D. Duverney, *An Introduction to Hypergeometric Functions*, Birkhäuser, 2024, Theorem 3.6,
  (3.25), p. 75.
* R. Beals and R. Wong, *Special Functions and Orthogonal Polynomials*, Cambridge University Press,
  2016, (8.1.3)–(8.1.4), p. 265.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/Hypergeometric/Basic/GeneralizedEquation.lean`, from which the proof on the disk of
  convergence is adapted.
-/

public section

open Complex Set
open scoped ENNReal Nat Topology

namespace Complex

/-! ### The equation -/

/-- **The generalized hypergeometric equation** (DLMF 16.8.3) for Mathlib's series: for all
parameters, `w = regularizedHGFun a b` satisfies
`ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0` on the open disk of convergence of
its series. This disk is the whole plane when `p ≤ q` and when some `aᵢ` lies in
`{0, −1, −2, …}`. -/
theorem regularizedHGFun_equation (a b : List ℂ) {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries (a : Multiset ℂ) b).radius) :
    TauCeti.shiftedEulerOp 0
      (b.foldr (fun c g => TauCeti.shiftedEulerOp (c - 1) g) (regularizedHGFun a b)) z -
      z * a.foldr (fun c g => TauCeti.shiftedEulerOp c g) (regularizedHGFun a b) z = 0 := by
  have h := hasFPowerSeriesOnBall_regularizedHGFun (a := a) (b := b) (bot_le.trans_lt hz)
  have hl := ((h.foldr_shiftedEulerOp (b.map (· - 1))).shiftedEulerOp 0).hasSum_ofScalars hz
  have hr := ((h.foldr_shiftedEulerOp a).hasSum_ofScalars hz).mul_left z
  rw [List.foldr_map] at hl
  refine sub_eq_zero.2 (hl.unique ((hasSum_nat_add_iff' 1).1 ?_))
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, zero_mul, sub_zero]
  refine hr.congr_fun fun n => ?_
  have hc := add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one a b n
  have hb : (b.map (· - 1)).map (· + ((n + 1 : ℕ) : ℂ)) = b.map (· + (n : ℂ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, Nat.cast_succ]
    ring
  simp only [Multiset.map_coe, Multiset.prod_coe] at hc
  rw [hb, pow_succ, Nat.cast_succ]
  linear_combination z ^ n * z * hc

/-- **The generalized hypergeometric equation** (DLMF 16.8.3): when there is at most one more upper
than lower parameter, `w = 𝐅(a₁, …, a_p; b₁, …, b_q; ·)` satisfies
`ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0` on its domain, the cut plane for
`p = q + 1` and the whole plane for `p ≤ q`, for all parameters. -/
theorem regularizedGeneralizedHypergeometric_equation (a b : List ℂ)
    (h : a.length ≤ b.length + 1) {z : ℂ} (hz : z ∈ hgDomain (a : Multiset ℂ) (b : Multiset ℂ)) :
    TauCeti.shiftedEulerOp 0 (b.foldr (fun c g => TauCeti.shiftedEulerOp (c - 1) g)
        (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b)) z -
      z * a.foldr (fun c g => TauCeti.shiftedEulerOp c g)
        (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b) z = 0 := by
  have h' : (a : Multiset ℂ).card ≤ (b : Multiset ℂ).card + 1 := by simpa using h
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric h'
  have hl := (hA.foldr_shiftedEulerOp (b.map (· - 1))).shiftedEulerOp 0
  have hr := analyticOnNhd_id.mul (hA.foldr_shiftedEulerOp a)
  rw [List.foldr_map] at hl
  refine eqOn_hgDomain_of_eqOn_ball (hl.sub hr) analyticOnNhd_const (g := fun _ => 0)
    (fun w hw => ?_) hz
  rw [mem_ball_zero_iff] at hw
  have e := regularizedGeneralizedHypergeometric_eventuallyEq (a := a) (b := b) hw
  have el := e.foldr_shiftedEulerOp (0 :: b.map (· - 1))
  simp only [List.foldr_cons, List.foldr_map] at el
  simp only [Pi.sub_apply]
  rw [el.eq_of_nhds, (e.foldr_shiftedEulerOp a).eq_of_nhds]
  exact regularizedHGFun_equation a b
    (enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h' hw)

/-- **The generalized hypergeometric equation** (DLMF 16.8.3) for
`F(𝐚; 𝐛; ·) = Γ(b₁) ⋯ Γ(b_q) 𝐅(𝐚; 𝐛; ·)`, when there is at most one more upper than lower parameter.
When some `bⱼ` lies in `{0, −1, −2, …}` this is trivial, since the function is then `0` by
convention. -/
theorem generalizedHypergeometric_equation (a b : List ℂ) (h : a.length ≤ b.length + 1) {z : ℂ}
    (hz : z ∈ hgDomain (a : Multiset ℂ) (b : Multiset ℂ)) :
    TauCeti.shiftedEulerOp 0 (b.foldr (fun c g => TauCeti.shiftedEulerOp (c - 1) g)
        (generalizedHypergeometric (a : Multiset ℂ) b)) z -
      z * a.foldr (fun c g => TauCeti.shiftedEulerOp c g)
        (generalizedHypergeometric (a : Multiset ℂ) b) z = 0 := by
  have hF := funext (generalizedHypergeometric_def (a : Multiset ℂ) b)
  have hb := TauCeti.foldr_shiftedEulerOp_const_mul ((b : Multiset ℂ).map Gamma).prod
    (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b) (b.map (· - 1))
  rw [List.foldr_map, List.foldr_map] at hb
  rw [hF, hb, TauCeti.shiftedEulerOp_const_mul, TauCeti.foldr_shiftedEulerOp_const_mul]
  linear_combination ((b : Multiset ℂ).map Gamma).prod *
    regularizedGeneralizedHypergeometric_equation a b h hz

end Complex
