/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Products

/-!
# Product identities for the principal branch of the Gauss hypergeometric function

Two bilinear identities between Gauss hypergeometric functions are proved in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.Products` for the power series: on the unit disk
for functions of `z`, and on the lens `‖z‖ < 1`, `‖1 - z‖ < 1` for functions of `z` and `1 - z`.
Here they are extended to the principal branch on the cut planes: DLMF 15.16.4 to
`1 - z ∈ slitPlane`, and Elliott's generalized Legendre relation, DLMF 15.16.5, to the plane cut
along both `(-∞, 0]` and `[1, ∞)`. Both sides are analytic there, so the identity theorem applies;
the doubly cut plane is star-convex about `1 / 2`.

DLMF prints `Γ(1/2 + ν)` in the denominator of the right side of 15.16.5; the factor is
`Γ(1/2 + μ)`.

## Main results

* `Complex.regularizedGaussHypergeometric_mul_neg_sub_eq_inv_Gamma_mul`: the regularized form of
  DLMF 15.16.4, for all complex parameters.
* `Complex.gaussHypergeometric_product_15_16_4`: DLMF 15.16.4, for `c` not an integer.
* `Complex.regularizedGaussHypergeometric_legendreRelation`: the regularized form of Elliott's
  generalized Legendre relation.
* `Complex.gaussHypergeometric_legendreRelation`: Elliott's generalized Legendre relation,
  DLMF 15.16.5.

## References

* E. B. Elliott, *A formula including Legendre's $EK' + KE' - KK' = \frac{1}{2}\pi$*, Messenger of
  Mathematics **33** (1904), 31–32.
* NIST *Digital Library of Mathematical Functions*, equations 15.16.4 and 15.16.5,
  <https://dlmf.nist.gov/15.16>.
-/

public section

open Metric Set

namespace Complex

/-- The regularized form of **DLMF 15.16.4** on the cut plane, for all complex `a`, `b`, `c`:
`𝐅(a, b; c; z) 𝐅(-a, -b; -c; z)`
`- a b (a - c) (b - c) z² 𝐅(1 + a, 1 + b; 2 + c; z) 𝐅(1 - a, 1 - b; 2 - c; z)`
`= 1 / (Γ(c) Γ(-c))`. -/
theorem regularizedGaussHypergeometric_mul_neg_sub_eq_inv_Gamma_mul (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z * regularizedGaussHypergeometric (-a) (-b) (-c) z -
      a * b * (a - c) * (b - c) * z ^ 2 *
        regularizedGaussHypergeometric (1 + a) (1 + b) (2 + c) z *
          regularizedGaussHypergeometric (1 - a) (1 - b) (2 - c) z =
      (Gamma c * Gamma (-c))⁻¹ := by
  have hF := analyticOnNhd_regularizedGaussHypergeometric
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (((hF a b c).mul (hF (-a) (-b) (-c))).sub
      (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).mul (hF (1 + a) (1 + b) (2 + c))).mul
        (hF (1 - a) (1 - b) (2 - c)))) analyticOnNhd_const (fun w hw => ?_) hz
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  simpa [regularizedGaussHypergeometric_eq_regularizedGaussHGFun, hw] using
    regularizedGaussHGFun_mul_neg_sub_eq_inv_Gamma_mul a b c hw

/-- **DLMF 15.16.4** on the cut plane, for `c` not an integer:
`F(a, b; c; z) F(-a, -b; -c; z) + a b (a - c) (b - c) / (c² (1 - c²))`
`z² F(1 + a, 1 + b; 2 + c; z) F(1 - a, 1 - b; 2 - c; z) = 1`. At an integer `c` the left side is
the junk value `0`. -/
theorem gaussHypergeometric_product_15_16_4 {a b c z : ℂ} (hc : ∀ n : ℤ, c ≠ n)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b c z * gaussHypergeometric (-a) (-b) (-c) z +
      a * b * (a - c) * (b - c) / (c ^ 2 * (1 - c ^ 2)) * z ^ 2 *
        gaussHypergeometric (1 + a) (1 + b) (2 + c) z *
          gaussHypergeometric (1 - a) (1 - b) (2 - c) z = 1 := by
  have hF (a b c : ℂ) : AnalyticOnNhd ℂ (gaussHypergeometric a b c) {w | 1 - w ∈ slitPlane} := by
    simpa only [← gaussHypergeometric_def] using
      (analyticOnNhd_const (v := Gamma c)).mul (analyticOnNhd_regularizedGaussHypergeometric a b c)
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (((hF a b c).mul (hF (-a) (-b) (-c))).add
      (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).mul (hF (1 + a) (1 + b) (2 + c))).mul
        (hF (1 - a) (1 - b) (2 - c)))) analyticOnNhd_const (fun w hw => ?_) hz
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h₁ (k : ℕ) : c ≠ -k := by simpa using hc (-k)
  have h₂ (k : ℕ) : -c ≠ -k := fun h => hc k (by linear_combination -h)
  have h₃ (k : ℕ) : 2 + c ≠ -k := fun h => hc (-(k + 2 : ℕ)) (by push_cast; linear_combination h)
  have h₄ (k : ℕ) : 2 - c ≠ -k := fun h => hc (k + 2 : ℕ) (by push_cast; linear_combination -h)
  simpa [gaussHypergeometric_eq_ordinaryHypergeometric _ _ h₁ hw,
    gaussHypergeometric_eq_ordinaryHypergeometric _ _ h₂ hw,
    gaussHypergeometric_eq_ordinaryHypergeometric _ _ h₃ hw,
    gaussHypergeometric_eq_ordinaryHypergeometric _ _ h₄ hw] using
    ordinaryHypergeometric_mul_neg_add_eq_one (a := a) (b := b) hc hw

/-- The regularized form of **Elliott's generalized Legendre relation** (DLMF 15.16.5) on the plane
cut along `(-∞, 0]` and `[1, ∞)`, for all complex `lam`, `mu`, `nu` (DLMF's `λ`, `μ`, `ν`). -/
theorem regularizedGaussHypergeometric_legendreRelation (lam mu nu : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (1 / 2 + lam) (-1 / 2 - nu) (1 + lam + mu) z *
        regularizedGaussHypergeometric (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) +
      regularizedGaussHypergeometric (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu) z *
        regularizedGaussHypergeometric (-1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) -
      regularizedGaussHypergeometric (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu) z *
        regularizedGaussHypergeometric (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) =
      (Gamma (lam + mu + nu + 3 / 2) * Gamma (1 / 2 + mu))⁻¹ := by
  have hU : IsPreconnected (slitPlane ∩ {w : ℂ | 1 - w ∈ slitPlane}) :=
    ((starConvex_ofReal_slitPlane one_half_pos).inter
      (starConvex_ofReal_setOf_one_sub_mem_slitPlane one_half_lt_one)).isPathConnected
        ⟨by norm_num [mem_slitPlane_iff], by norm_num [mem_slitPlane_iff]⟩
      |>.isConnected.isPreconnected
  have hF (a b c : ℂ) : AnalyticOnNhd ℂ (regularizedGaussHypergeometric a b c)
      (slitPlane ∩ {w : ℂ | 1 - w ∈ slitPlane}) :=
    (analyticOnNhd_regularizedGaussHypergeometric a b c).mono inter_subset_right
  have hG (a b c : ℂ) : AnalyticOnNhd ℂ (fun w => regularizedGaussHypergeometric a b c (1 - w))
      (slitPlane ∩ {w : ℂ | 1 - w ∈ slitPlane}) :=
    (analyticOnNhd_regularizedGaussHypergeometric a b c).comp
      (analyticOnNhd_const.sub analyticOnNhd_id) fun w hw => by simpa using hw.1
  -- the two series converge on a neighborhood of `1 / 2`
  have h₀ : (1 / 2 : ℂ) ∈ ball 0 1 ∩ ball 1 1 := by norm_num [dist_eq_norm]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((((hF (1 / 2 + lam) (-1 / 2 - nu) (1 + lam + mu)).mul
        (hG (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu))).add
      ((hF (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu)).mul
        (hG (-1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu)))).sub
      ((hF (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu)).mul
        (hG (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu)))) analyticOnNhd_const hU
    (z₀ := 1 / 2) ⟨by norm_num [mem_slitPlane_iff], by norm_num [mem_slitPlane_iff]⟩
    (Filter.eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds h₀) fun w hw => ?_)
    ⟨hz₀, hz₁⟩
  have hw₀ : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hw₁ : ‖1 - w‖ < 1 := by simpa [dist_eq_norm'] using hw.2
  simpa [regularizedGaussHypergeometric_eq_regularizedGaussHGFun, hw₀, hw₁] using
    regularizedGaussHGFun_legendreRelation lam mu nu hw₀ hw₁

/-- **Elliott's generalized Legendre relation** (DLMF 15.16.5) on the plane cut along `(-∞, 0]` and
`[1, ∞)`, with `Γ(1/2 + μ)` in place of DLMF's misprinted `Γ(1/2 + ν)`; `lam`, `mu`, `nu` are
DLMF's `λ`, `μ`, `ν`. Where `1 + λ + μ` or `1 + ν + μ` is a pole of `Γ`, both sides are the junk
value `0`. -/
theorem gaussHypergeometric_legendreRelation (lam mu nu : ℂ) {z : ℂ} (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    gaussHypergeometric (1 / 2 + lam) (-1 / 2 - nu) (1 + lam + mu) z *
        gaussHypergeometric (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) +
      gaussHypergeometric (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu) z *
        gaussHypergeometric (-1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) -
      gaussHypergeometric (1 / 2 + lam) (1 / 2 - nu) (1 + lam + mu) z *
        gaussHypergeometric (1 / 2 - lam) (1 / 2 + nu) (1 + nu + mu) (1 - z) =
      Gamma (1 + lam + mu) * Gamma (1 + nu + mu) *
        ((Gamma (lam + mu + nu + 3 / 2))⁻¹ * (Gamma (1 / 2 + mu))⁻¹) := by
  simp only [gaussHypergeometric_def, ← mul_inv]
  linear_combination Gamma (1 + lam + mu) * Gamma (1 + nu + mu) *
    regularizedGaussHypergeometric_legendreRelation lam mu nu hz₀ hz₁

end Complex
