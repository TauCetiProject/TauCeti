/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The generalized hypergeometric differential equation

With `ϑ = z d/dz`, the function `w = 𝐅(a₁, …, a_p; b₁, …, b_q; ·)` satisfies (DLMF 16.8.3)

```text
ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0.
```

The operator `ϑ + c` is `Complex.thetaShift c`, and the products of such operators are folds over
the lists of parameters; the factors commute, so the order of the lists does not matter.

On a power series `ϑ + c` multiplies the `n`-th coefficient by `c + n`, so on the disk of
convergence of Mathlib's series the equation is the recurrence
`(n + 1) ∏ⱼ (bⱼ + n) cₙ₊₁ = ∏ᵢ (aᵢ + n) cₙ` of its coefficients, which holds for all parameters.
This covers the whole plane when `p ≤ q`, and also when the series terminates, for any `p` and
`q`. For `p = q + 1` the equation extends from the unit disk to the cut plane by the identity
theorem. No parameter needs to avoid the poles of `Γ`.

## Main results

* `HasFPowerSeriesOnBall.thetaShift`, `HasFPowerSeriesOnBall.foldr_thetaShift`: the action of
  `ϑ + c` and of `(ϑ + c₁) ⋯ (ϑ + c_k)` on a power series.
* `Complex.foldr_thetaShift_eventuallyEq`, `Complex.foldr_thetaShift_const_mul`,
  `AnalyticOnNhd.foldr_thetaShift`: these operators are local, commute with constants and preserve
  analyticity.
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
open FormalMultilinearSeries (ofScalars ofScalars_apply_eq le_radius_ofScalars_of_summable)
open scoped ENNReal Nat Topology

/-! ### The operators `ϑ + c` on power series -/

/-- The operator `ϑ + s` on a power series: if `f(z) = ∑ cₙ zⁿ` on the ball of radius `r` about
`0`, then `(ϑ + s) f(z) = ∑ (s + n) cₙ zⁿ` there. -/
theorem HasFPowerSeriesOnBall.thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (s : ℂ) :
    HasFPowerSeriesOnBall (Complex.thetaShift s f) (ofScalars ℂ fun n => (s + n) * c n) 0 r := by
  have hs {y : ℂ} (hy : ‖y‖ₑ < r) :
      HasSum (fun n : ℕ => (s + n) * c n * y ^ n) (Complex.thetaShift s f y) := by
    rw [thetaShift_apply]
    refine ((hf.hasSum_mul_deriv_ofScalars hy).add
      ((hf.hasSum_ofScalars hy).mul_left s)).congr_fun fun n => ?_
    ring
  refine ⟨le_radius_ofScalars_of_summable _ fun z _ hz => (hs hz).summable, hf.r_pos, ?_⟩
  intro y hy
  simpa [ofScalars_apply_eq, mul_comm] using hs (mem_eball_zero_iff.1 hy)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` on a power series: it multiplies the `n`-th coefficient by
`(s₁ + n) ⋯ (s_k + n)`. -/
theorem HasFPowerSeriesOnBall.foldr_thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (l : List ℂ) :
    HasFPowerSeriesOnBall (l.foldr Complex.thetaShift f)
      (ofScalars ℂ fun n => (l.map (· + (n : ℂ))).prod * c n) 0 r := by
  induction l with
  | nil => simpa using hf
  | cons s l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc] using
      ih.thetaShift s

namespace Complex

/-- The operator `ϑ + s` depends only on the germ of the function. -/
theorem thetaShift_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (s : ℂ) :
    thetaShift s f =ᶠ[𝓝 z] thetaShift s g := by
  filter_upwards [h, h.deriv] with w hw hw'
  rw [thetaShift_apply, thetaShift_apply, hw, hw']

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` depends only on the germ of the function. -/
theorem foldr_thetaShift_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (l : List ℂ) :
    l.foldr thetaShift f =ᶠ[𝓝 z] l.foldr thetaShift g := by
  induction l with
  | nil => exact h
  | cons s l ih => exact thetaShift_eventuallyEq ih s

/-- The operator `ϑ + s` commutes with multiplication by constants. -/
theorem thetaShift_const_mul (s k : ℂ) (f : ℂ → ℂ) :
    thetaShift s (fun z => k * f z) = fun z => k * thetaShift s f z := by
  funext z
  simp only [thetaShift_apply, deriv_const_mul_field]
  ring

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` commutes with multiplication by constants. -/
theorem foldr_thetaShift_const_mul (k : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
    l.foldr thetaShift (fun z => k * f z) = fun z => k * l.foldr thetaShift f z := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, ih, thetaShift_const_mul, List.foldr_cons]

end Complex

/-- The operator `ϑ + s` preserves analyticity on a set. -/
theorem AnalyticOnNhd.thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (s : ℂ) :
    AnalyticOnNhd ℂ (Complex.thetaShift s f) U := by
  rw [thetaShift_def]
  exact (analyticOnNhd_id.mul hf.deriv).add (analyticOnNhd_const.mul hf)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` preserves analyticity on a set. -/
theorem AnalyticOnNhd.foldr_thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (l : List ℂ) : AnalyticOnNhd ℂ (l.foldr Complex.thetaShift f) U := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact ih.thetaShift s

namespace Complex

/-! ### The equation -/

/-- **The generalized hypergeometric equation** (DLMF 16.8.3) for Mathlib's series: for all
parameters, `w = regularizedHGFun a b` satisfies
`ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0` on the open disk of convergence of
its series. This disk is the whole plane when `p ≤ q` and when some `aᵢ` lies in
`{0, −1, −2, …}`. -/
theorem regularizedHGFun_equation (a b : List ℂ) {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries (a : Multiset ℂ) b).radius) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) (regularizedHGFun a b)) z -
      z * a.foldr (fun c g => thetaShift c g) (regularizedHGFun a b) z = 0 := by
  have h : HasFPowerSeriesOnBall (regularizedHGFun a b) (ofScalars ℂ (regularizedHGFunCoeff a b)) 0
      (regularizedHGFunSeries (a : Multiset ℂ) b).radius :=
    (regularizedHGFunSeries (a : Multiset ℂ) b).hasFPowerSeriesOnBall (bot_le.trans_lt hz)
  have hl := ((h.foldr_thetaShift (b.map (· - 1))).thetaShift 0).hasSum_ofScalars hz
  have hr := ((h.foldr_thetaShift a).hasSum_ofScalars hz).mul_left z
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
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g)
        (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b)) z -
      z * a.foldr (fun c g => thetaShift c g)
        (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b) z = 0 := by
  have h' : (a : Multiset ℂ).card ≤ (b : Multiset ℂ).card + 1 := by simpa using h
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric h'
  have hl := (hA.foldr_thetaShift (b.map (· - 1))).thetaShift 0
  have hr := analyticOnNhd_id.mul (hA.foldr_thetaShift a)
  rw [List.foldr_map] at hl
  refine eqOn_hgDomain_of_eqOn_ball (hl.sub hr) analyticOnNhd_const (g := fun _ => 0)
    (fun w hw => ?_) hz
  rw [mem_ball_zero_iff] at hw
  have e := regularizedGeneralizedHypergeometric_eventuallyEq (a := a) (b := b) hw
  have el := thetaShift_eventuallyEq (foldr_thetaShift_eventuallyEq e (b.map (· - 1))) 0
  rw [List.foldr_map, List.foldr_map] at el
  simp only [Pi.sub_apply]
  rw [el.eq_of_nhds, (foldr_thetaShift_eventuallyEq e a).eq_of_nhds]
  exact regularizedHGFun_equation a b
    (enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h' hw)

/-- **The generalized hypergeometric equation** (DLMF 16.8.3) for
`F(𝐚; 𝐛; ·) = Γ(b₁) ⋯ Γ(b_q) 𝐅(𝐚; 𝐛; ·)`, when there is at most one more upper than lower parameter.
When some `bⱼ` lies in `{0, −1, −2, …}` this is trivial, since the function is then `0` by
convention. -/
theorem generalizedHypergeometric_equation (a b : List ℂ) (h : a.length ≤ b.length + 1) {z : ℂ}
    (hz : z ∈ hgDomain (a : Multiset ℂ) (b : Multiset ℂ)) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g)
        (generalizedHypergeometric (a : Multiset ℂ) b)) z -
      z * a.foldr (fun c g => thetaShift c g)
        (generalizedHypergeometric (a : Multiset ℂ) b) z = 0 := by
  have hF := funext (generalizedHypergeometric_def (a : Multiset ℂ) b)
  have hb := foldr_thetaShift_const_mul ((b : Multiset ℂ).map Gamma).prod
    (regularizedGeneralizedHypergeometric (a : Multiset ℂ) b) (b.map (· - 1))
  rw [List.foldr_map, List.foldr_map] at hb
  rw [hF, hb, thetaShift_const_mul, foldr_thetaShift_const_mul]
  linear_combination ((b : Multiset ℂ).map Gamma).prod *
    regularizedGeneralizedHypergeometric_equation a b h hz

end Complex
