/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.ComplexPower
import TauCeti.Analysis.Analytic.LagrangeBurmann
import TauCeti.RingTheory.Polynomial.Jacobi.BinomialSeries

/-!
# The generating function of the Jacobi polynomials

For all complex `α`, `β` and `x`, and for `t` near `0`,

  `∑ₙ Pₙ^{(α,β)}(x) tⁿ = 2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`,
  `R = (1 - 2xt + t²)^{1/2}`,

with principal powers (DLMF 18.12.1). At `t = 0` the square root `R` is `1` and both `1 ∓ t + R`
are `2`, so the right side is analytic at `0`. No restriction on the parameters is needed.

With `u = (x - 1) / 2`, the number `Pₙ^{(α,β)}(x)` is the coefficient of `Xⁿ` in `F Φⁿ`, where
`F = (1 + (1 + u) X)^α (1 + u X)^β` and `Φ = (1 + (1 + u) X) (1 + u X)`. The Lagrange–Bürmann
formula sums these coefficients in terms of the solution `w = 2t / (1 - xt + R)` of
`w = t Φ(w)`, for which `1 + (1 + u) w = 2 / (1 - t + R)`, `1 + u w = 2 / (1 + t + R)` and
`1 - t Φ'(w) = R`.

## Main results

* `Polynomial.analyticAt_jacobi_generatingFunction`: the closed form is analytic at `t = 0`.
* `Polynomial.taylorSeries_jacobi_generatingFunction`: its Taylor coefficients at `0` are the
  values `Pₙ^{(α,β)}(x)`.
* `Polynomial.hasSum_jacobi_generatingFunction`: the generating function on a disc about `0`.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, (4.3.11), p. 90.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §4.4.
* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/18.12>, 18.12.1.

The substitution that evaluates the Lagrange–Bürmann formula is adapted from B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/JacobiContinuation.lean`, `exists_hasSum_jacobiExtended_generating`.
-/

public section

open Filter Topology TauCeti

namespace Polynomial

/-- `t ↦ (1 - 2xt + t²)^{1/2}` is analytic at `0`. -/
private theorem analyticAt_sqrt_quadratic (x : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) 0 :=
  AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp)

/-- The closed form `2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`, `R = (1 - 2xt + t²)^{1/2}`,
of the generating function of the Jacobi polynomials is analytic at `t = 0`. -/
theorem analyticAt_jacobi_generatingFunction (α β x : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ (2 : ℂ) ^ (α + β) * ((1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-α) *
      (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-β)) 0 := by
  have hR := analyticAt_sqrt_quadratic x
  have h2 : (1 + 1 : ℂ) ∈ Complex.slitPlane := by norm_num
  have hA : AnalyticAt ℂ (fun t : ℂ ↦ 1 - t) 0 := by fun_prop
  have hB : AnalyticAt ℂ (fun t : ℂ ↦ 1 + t) 0 := by fun_prop
  exact ((analyticAt_const.mul (hR.inv (by simp))).mul
    ((hA.add hR).cpow analyticAt_const (by simpa using h2))).mul
    ((hB.add hR).cpow analyticAt_const (by simpa using h2))

/-- The algebra of the substitution `w = 2t / (1 - xt + r)` for `r² = 1 - 2xt + t²`: if
`1 - t + r` and `1 + t + r` do not vanish then, with `u = (x - 1) / 2`, the number `w` solves
`w = t (1 + (1 + u) w) (1 + u w)`, the two factors are `2 / (1 - t + r)` and `2 / (1 + t + r)`, and
`1 - t ((1 + u) (1 + u w) + (1 + (1 + u) w) u) = r`. -/
private theorem substitution_identities {x t r w : ℂ} (hr : r ^ 2 = 1 - 2 * x * t + t ^ 2)
    (hA : 1 - t + r ≠ 0) (hB : 1 + t + r ≠ 0) (hw : w = 2 * t / (1 - x * t + r)) :
    1 + (1 + (x - 1) / 2) * w = 2 / (1 - t + r) ∧ 1 + (x - 1) / 2 * w = 2 / (1 + t + r) ∧
    w = t * ((1 + (1 + (x - 1) / 2) * w) * (1 + (x - 1) / 2 * w)) ∧
    1 - t * ((1 + (x - 1) / 2) * (1 + (x - 1) / 2 * w) +
      (1 + (1 + (x - 1) / 2) * w) * ((x - 1) / 2)) = r := by
  have hAB : (1 - t + r) * (1 + t + r) = 2 * (1 - x * t + r) := by linear_combination hr
  have hD : 1 - x * t + r ≠ 0 := right_ne_zero_of_mul (hAB ▸ mul_ne_zero hA hB)
  have hwD : w * (1 - x * t + r) = 2 * t := (eq_div_iff hD).1 hw
  have h₁ : (1 + (1 + (x - 1) / 2) * w) * (1 - t + r) = 2 :=
    mul_right_cancel₀ hD (by linear_combination (1 + x) / 2 * (1 - t + r) * hwD + hr)
  have h₂ : (1 + (x - 1) / 2 * w) * (1 + t + r) = 2 :=
    mul_right_cancel₀ hD (by linear_combination (x - 1) / 2 * (1 + t + r) * hwD + hr)
  refine ⟨(eq_div_iff hA).2 h₁, (eq_div_iff hB).2 h₂, ?_, ?_⟩
  · refine mul_right_cancel₀ (mul_ne_zero hA hB) ?_
    linear_combination w * hAB + 2 * hwD - t * (1 + (x - 1) / 2 * w) * (1 + t + r) * h₁ -
      2 * t * h₂
  · refine mul_right_cancel₀ (mul_ne_zero hA hB) ?_
    linear_combination -t * (1 + (x - 1) / 2) * (1 - t + r) * h₂ -
      t * ((x - 1) / 2) * (1 + t + r) * h₁ - (1 + r) * hr

/-- For `t` near `0` the numbers `1 ∓ t + (1 - 2xt + t²)^{1/2}` have positive real part. -/
private theorem eventually_re_pos (x : ℂ) : ∀ᶠ t : ℂ in 𝓝 0,
    0 < (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)).re ∧
      0 < (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)).re := by
  have hR := (analyticAt_sqrt_quadratic x).continuousAt
  have hA : ContinuousAt (fun t : ℂ ↦ (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)).re) 0 := by
    fun_prop
  have hB : ContinuousAt (fun t : ℂ ↦ (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)).re) 0 := by
    fun_prop
  exact (hA.eventually_const_lt (by simp)).and (hB.eventually_const_lt (by simp))

/-- The power `z ↦ (1 + a z) ^ s` is analytic at `0`. -/
private theorem analyticAt_one_add_mul_cpow (a s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 + a * z) ^ s) 0 :=
  AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp)

/-- With `u = (x - 1) / 2`, the value `Pₙ^{(α,β)}(x)` is the coefficient of `Xⁿ` in `F Φⁿ`, where
`F` and `Φ` are the Taylor series at `0` of `(1 + (1 + u) z) ^ α (1 + u z) ^ β` and
`(1 + (1 + u) z) (1 + u z)`. -/
private theorem eval_jacobi_eq_coeff_taylorSeries (α β x : ℂ) (n : ℕ) :
    (jacobi α β n).eval x = PowerSeries.coeff n
      (taylorSeries (fun z : ℂ ↦
          (1 + (1 + (x - 1) / 2) * z) ^ α * (1 + (x - 1) / 2 * z) ^ β) 0 *
        taylorSeries (fun z : ℂ ↦
          (1 + (1 + (x - 1) / 2) * z) * (1 + (x - 1) / 2 * z)) 0 ^ n) := by
  have hmul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
      taylorSeries (fun z ↦ f z * g z) 0 = taylorSeries f 0 * taylorSeries g 0 :=
    taylorSeries_mul hf hg
  rw [hmul (analyticAt_one_add_mul_cpow _ _) (analyticAt_one_add_mul_cpow _ _),
    hmul (by fun_prop) (by fun_prop)]
  simp only [taylorSeries_one_add_const_mul_cpow_zero, taylorSeries_const_add_const_mul_zero]
  rw [PowerSeries.C.map_one, ← eval_one_add_two_mul_jacobi_eq_coeff_mul_pow]
  congr 1
  ring

/-- **The generating function of the Jacobi polynomials**, coefficient form: the Taylor
coefficients at `t = 0` of `2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`, with
`R = (1 - 2xt + t²)^{1/2}`, are the values `Pₙ^{(α,β)}(x)`, for all complex `α`, `β` and `x`. -/
theorem taylorSeries_jacobi_generatingFunction (α β x : ℂ) :
    taylorSeries (fun t : ℂ ↦ (2 : ℂ) ^ (α + β) *
      ((1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-α) *
      (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-β)) 0 =
      PowerSeries.mk fun n ↦ (jacobi α β n).eval x := by
  let u : ℂ := (x - 1) / 2
  let Φ : ℂ → ℂ := fun z ↦ (1 + (1 + u) * z) * (1 + u * z)
  let F : ℂ → ℂ := fun z ↦ (1 + (1 + u) * z) ^ α * (1 + u * z) ^ β
  let R : ℂ → ℂ := fun t ↦ (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)
  let w : ℂ → ℂ := fun t ↦ 2 * t / (1 - x * t + R t)
  have hΦ : AnalyticAt ℂ Φ 0 := by fun_prop
  have hΦ' (z : ℂ) : deriv Φ z = (1 + u) * (1 + u * z) + (1 + (1 + u) * z) * u := by
    have h (a : ℂ) : HasDerivAt (fun z : ℂ ↦ 1 + a * z) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_add 1
    exact ((h (1 + u)).mul (h u)).deriv
  have hw : ContinuousAt w 0 := by
    have hR := (analyticAt_sqrt_quadratic x).continuousAt
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [R])
  -- The identities of the substitution, for `t` near `0`.
  have key : ∀ᶠ t in 𝓝 0, 1 + (1 + u) * w t = 2 / (1 - t + R t) ∧
      1 + u * w t = 2 / (1 + t + R t) ∧ w t = t * Φ (w t) ∧ 1 - t * deriv Φ (w t) = R t := by
    filter_upwards [eventually_re_pos x] with t ⟨hA, hB⟩
    rw [hΦ']
    refine substitution_identities ?_ (fun h ↦ ?_) (fun h ↦ ?_) rfl
    · simp [R]
    · exact hA.ne' (by rw [h, Complex.zero_re])
    · exact hB.ne' (by rw [h, Complex.zero_re])
  have hF : AnalyticAt ℂ F 0 :=
    (analyticAt_one_add_mul_cpow _ _).mul (analyticAt_one_add_mul_cpow _ _)
  have hL := taylorSeries_comp_div_one_sub_mul_deriv hΦ hF hw (key.mono fun t ht ↦ ht.2.2.1)
  refine (taylorSeries_congr ?_).trans (hL.trans (PowerSeries.ext fun n ↦ ?_))
  swap
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eval_jacobi_eq_coeff_taylorSeries]
  filter_upwards [eventually_re_pos x, key] with t ⟨hA, hB⟩ ⟨h₁, h₂, _, h₄⟩
  have hpow {z : ℂ} (hz : 0 < z.re) (s : ℂ) : (2 / z) ^ s = 2 ^ s * z ^ (-s) := by
    rw [div_eq_mul_inv, ← Nat.cast_ofNat, Complex.natCast_mul_cpow, Complex.cpow_neg,
      Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (.inl hz))]
  simp only [h₄, F, h₁, h₂, R]
  rw [hpow hA, hpow hB, Complex.cpow_add _ _ two_ne_zero]
  ring

/-- **The generating function of the Jacobi polynomials** (Ismail (4.3.11), DLMF 18.12.1): for all
complex `α`, `β` and `x` there is `ε > 0` such that for `‖t‖ < ε`,
`∑ₙ Pₙ^{(α,β)}(x) tⁿ = 2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`, where
`R = (1 - 2xt + t²)^{1/2}` and all powers are principal. -/
theorem hasSum_jacobi_generatingFunction (α β x : ℂ) :
    ∃ ε > (0 : ℝ), ∀ t : ℂ, ‖t‖ < ε →
      HasSum (fun n : ℕ ↦ (jacobi α β n).eval x * t ^ n)
        ((2 : ℂ) ^ (α + β) * ((1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
          (1 - t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-α) *
          (1 + t + (1 - 2 * x * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-β)) := by
  have h := (analyticAt_jacobi_generatingFunction α β x).eventually_hasSum_taylorSeries
  simpa only [taylorSeries_jacobi_generatingFunction, PowerSeries.coeff_mk, sub_zero, smul_eq_mul,
    mul_comm (_ ^ _ : ℂ) (eval x _), Metric.eventually_nhds_iff, dist_zero_right] using h

end Polynomial
