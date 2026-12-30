/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Connection
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.JointAnalytic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.CombinedQuotient
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RealPart

/-!
# Carlson's symmetric integral at quotients of theta functions

Throughout this discussion assume `0 < τ.im`. The identity (DLMF 20.9.3)

  `R_F(θ₂²(z|τ)/θ₂²(0|τ), θ₃²(z|τ)/θ₃²(0|τ), θ₄²(z|τ)/θ₄²(0|τ)) = z θ₁′(0|τ)/θ₁(z|τ)`

recovers the argument `z` from the values of the theta functions. It needs a condition on `z`: for
real `z` the left side is even and `π`-periodic, and the right side is not periodic. This file
proves it for `z ≠ 0` in every preconnected set that contains `0` and on which the three arguments
of `R_F` lie in the slit plane, and hence

* for every `τ` with `0 < τ.im`, for all `z ≠ 0` near `0`;
* for `τ = it`, for all `z ≠ 0` in the open period rectangle `|Re z| < π/2`, `|Im z| < πt/2`, where
  the three arguments lie in the slit plane since `θ₂`, `θ₃`, `θ₄` have positive real part.

In terms of Neville's theta functions the identity is `θ_s(u) R_F(θ_c²(u), θ_d²(u), θ_n²(u)) = u`.
Its left side has derivative `1` near `0`: the derivatives of Neville's functions and the relations
`θ_s² + θ_c² = θ_n²` and `θ_d² + k² θ_s² = θ_n²` reduce this to two instances of the connection
formula of `R_F` and `R_D` (DLMF 19.21.7). The identity theorem extends the result from a
neighbourhood of `0` to the preconnected set.

## Main results

* `TauCeti.nevilleTheta_s_mul_carlsonRF_of_isPreconnected`: the identity for Neville's functions.
* `TauCeti.carlsonRF_jacobiTheta_of_isPreconnected`: the identity on a preconnected set.
* `TauCeti.eventually_carlsonRF_jacobiTheta`: the identity near `0`, for every `τ` with `0 < τ.im`.
* `TauCeti.carlsonRF_jacobiTheta`: the identity on the open period rectangle, for `τ = it`.

## References

* B. C. Carlson, *Special Functions of Applied Mathematics*, Academic Press, 1977, Chapter 9.
* NIST *Digital Library of Mathematical Functions*, 20.9.3 and 19.21.7.

The two forms of the identity in `z` are stated, with numerical checks, in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Theta/Relations.lean`; the proofs here are
different.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

/-- The algebra behind `hasDerivAt_nevilleTheta_s_mul_carlsonRF`. Here `s, c, d, n` are the values
of Neville's theta functions and `s', c', d', n'` those of their derivatives, `R` is
`R_F(c², d², n²)`, and `A, B, C` are the `R_D` with last argument `c²`, `d²`, `n²`. -/
private theorem carlson_derivative_eq_one {k s c d n s' c' d' n' R A B C : ℂ} (hc : c ≠ 0)
    (hd : d ≠ 0) (hn : n ≠ 0) (q₁ : s ^ 2 + c ^ 2 = n ^ 2) (q₂ : d ^ 2 + k * s ^ 2 = n ^ 2)
    (ws : s' * n - s * n' = c * d) (wc : c' * n - c * n' = -(s * d))
    (wd : d' * n - d * n' = -(k * s * c))
    (k₁ : (c ^ 2 - n ^ 2) * A + (d ^ 2 - n ^ 2) * B = 3 * R - 3 * (n * c⁻¹ * d⁻¹))
    (k₂ : (n ^ 2 - c ^ 2) * C + (d ^ 2 - c ^ 2) * B = 3 * R - 3 * (c * n⁻¹ * d⁻¹)) :
    s' * R - s * (c * c' * A + d * d' * B + n * n' * C) / 3 = 1 := by
  have h₁ : ((c ^ 2 - n ^ 2) * A + (d ^ 2 - n ^ 2) * B - 3 * R) * (c * d) = -(3 * n) := by
    rw [k₁]
    field_simp
    ring
  have h₂ : ((n ^ 2 - c ^ 2) * C + (d ^ 2 - c ^ 2) * B - 3 * R) * (n * d) = -(3 * c) := by
    rw [k₂]
    field_simp
    ring
  -- Euler's relation for the homogeneous function `R_F`, needed only where `s ≠ 0`
  have hE : s * (3 * R - (c ^ 2 * A + d ^ 2 * B + n ^ 2 * C)) = 0 := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zero_mul]
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hd hs)
    linear_combination c * h₁ - n * h₂ +
      d * (3 * R - (c ^ 2 * A + d ^ 2 * B + n ^ 2 * C)) * q₁
  refine mul_left_cancel₀ hn ?_
  linear_combination R * ws - s * c * A / 3 * wc - s * d * B / 3 * wd + n' / 3 * hE - h₁ / 3 +
    c * d * A / 3 * q₁ + c * d * B / 3 * q₂

/-- `v ↦ θ_s(v) R_F(θ_c²(v), θ_d²(v), θ_n²(v))` has derivative `1` where `θ_c`, `θ_d` and `θ_n`
have positive real part. -/
private theorem hasDerivAt_nevilleTheta_s_mul_carlsonRF {τ u : ℂ}
    (hc : 0 < (nevilleTheta .c τ u).re) (hd : 0 < (nevilleTheta .d τ u).re)
    (hn : 0 < (nevilleTheta .n τ u).re) :
    HasDerivAt (fun v ↦ nevilleTheta .s τ v * carlsonRF (nevilleTheta .c τ v ^ 2)
      (nevilleTheta .d τ v ^ 2) (nevilleTheta .n τ v ^ 2)) 1 u := by
  have hsq {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane :=
    pow_two w ▸ mul_mem_slitPlane_of_re_pos hw hw
  have hhalf {w : ℂ} (hw : 0 < w.re) : (w ^ 2) ^ (1 / 2 : ℂ) = w := by
    rw [one_div, sq_cpow_two_inv hw]
  have hD (p : JacobiLetter) := (differentiable_nevilleTheta p τ u).hasDerivAt
  -- the connection formula of `R_F` and `R_D`, with `θ_n²` and with `θ_c²` in the middle
  have k₁ := sub_mul_carlsonRD_add_sub_mul_carlsonRD (hsq hc) (Or.inl (hsq hn)) (hsq hd)
  have k₂ := sub_mul_carlsonRD_add_sub_mul_carlsonRD (hsq hn) (Or.inl (hsq hc)) (hsq hd)
  rw [carlsonRF_comm_right, carlsonRD_comm (nevilleTheta .n τ u ^ 2)] at k₁
  rw [carlsonRF_comm_left, carlsonRF_comm_right,
    carlsonRD_comm (nevilleTheta .n τ u ^ 2) (nevilleTheta .c τ u ^ 2)] at k₂
  simp only [cpow_neg, hhalf hc, hhalf hd, hhalf hn] at k₁ k₂
  obtain ⟨q₁, q₂, -⟩ := nevilleTheta_sq_add_sq τ u
  have key := carlson_derivative_eq_one (ne_zero_of_re_pos hc) (ne_zero_of_re_pos hd)
    (ne_zero_of_re_pos hn) q₁ q₂
    (deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u)
    (deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u)
    (deriv_nevilleTheta_d_mul_nevilleTheta_n_sub τ u) k₁ k₂
  refine ((hD .s).mul (((hD .c).fun_pow 2).carlsonRF ((hD .d).fun_pow 2) ((hD .n).fun_pow 2)
    (hsq hc) (hsq hd) (hsq hn))).congr_deriv ?_
  push_cast
  linear_combination key

/-- **Carlson's integral inverts Neville's theta functions.** Let `S` be a preconnected set that
contains `0` and on which `θ_c²`, `θ_d²` and `θ_n²` take values in the slit plane. Then
`θ_s(u|τ) R_F(θ_c²(u|τ), θ_d²(u|τ), θ_n²(u|τ)) = u` for `u ∈ S`. The three conditions at `u = 0`
exclude the junk values at `τ.im ≤ 0`. -/
theorem nevilleTheta_s_mul_carlsonRF_of_isPreconnected {τ : ℂ} {S : Set ℂ}
    (hS : IsPreconnected S) (h0 : 0 ∈ S) (hc : ∀ u ∈ S, nevilleTheta .c τ u ^ 2 ∈ slitPlane)
    (hd : ∀ u ∈ S, nevilleTheta .d τ u ^ 2 ∈ slitPlane)
    (hn : ∀ u ∈ S, nevilleTheta .n τ u ^ 2 ∈ slitPlane) {u : ℂ} (hu : u ∈ S) :
    nevilleTheta .s τ u * carlsonRF (nevilleTheta .c τ u ^ 2) (nevilleTheta .d τ u ^ 2)
      (nevilleTheta .n τ u ^ 2) = u := by
  have hτ : 0 < τ.im := by
    by_contra! h
    simpa [nevilleTheta_undef _ h] using hc 0 h0
  have hA (p : JacobiLetter) (v : ℂ) : AnalyticAt ℂ (nevilleTheta p τ) v :=
    (differentiable_nevilleTheta p τ).analyticAt v
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := fun v ↦ nevilleTheta .s τ v * carlsonRF (nevilleTheta .c τ v ^ 2)
      (nevilleTheta .d τ v ^ 2) (nevilleTheta .n τ v ^ 2)) (g := id)
    (fun v hv ↦ (hA .s v).mul (((hA .c v).fun_pow 2).carlsonRF ((hA .d v).fun_pow 2)
      ((hA .n v).fun_pow 2) (hc v hv) (hd v hv) (hn v hv))) analyticOnNhd_id hS h0 ?_ hu
  -- near `0` the values of `θ_c`, `θ_d`, `θ_n` are near `1`, and both sides have derivative `1`
  obtain ⟨hs0, -, hc0, hd0, hn0⟩ := nevilleTheta_zero hτ
  have hpos (p : JacobiLetter) (hp : nevilleTheta p τ 0 = 1) :
      ∀ᶠ v in 𝓝 0, 0 < (nevilleTheta p τ v).re :=
    (continuous_re.comp (differentiable_nevilleTheta p τ).continuous).continuousAt.eventually
      (lt_mem_nhds (by simp [hp]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hpos .c hc0).and ((hpos .d hd0).and (hpos .n hn0)))
  have hder (v : ℂ) (hv : v ∈ Metric.ball 0 r) := hasDerivAt_nevilleTheta_s_mul_carlsonRF
    (hball v hv).1 (hball v hv).2.1 (hball v hv).2.2
  filter_upwards [Metric.ball_mem_nhds 0 hr] with v hv
  exact Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball 0 r).isPreconnected
    (fun w hw ↦ (hder w hw).differentiableAt.differentiableWithinAt) differentiableOn_id
    (fun w hw ↦ by rw [(hder w hw).deriv, deriv_id]) (Metric.mem_ball_self hr) (by simp [hs0]) hv

/-- **Carlson's form of the theta argument** (DLMF 20.9.3, with a condition on `z`). Let `S` be a
preconnected set that contains `0` and on which the squares of the quotients `θⱼ(z|τ)/θⱼ(0|τ)`,
`j = 2, 3, 4`, take values in the slit plane. Then `R_F` at the three squares is
`z θ₁′(0|τ)/θ₁(z|τ)` for `z ∈ S`, `z ≠ 0`. The three conditions at `z = 0` exclude the junk values
at `τ.im ≤ 0`. -/
theorem carlsonRF_jacobiTheta_of_isPreconnected {τ : ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (h0 : 0 ∈ S)
    (h2 : ∀ z ∈ S, jacobiThetaTwo z τ ^ 2 / jacobiThetaTwo 0 τ ^ 2 ∈ slitPlane)
    (h3 : ∀ z ∈ S, jacobiThetaThree z τ ^ 2 / jacobiThetaThree 0 τ ^ 2 ∈ slitPlane)
    (h4 : ∀ z ∈ S, jacobiThetaFour z τ ^ 2 / jacobiThetaFour 0 τ ^ 2 ∈ slitPlane) {z : ℂ}
    (hz : z ∈ S) (hz0 : z ≠ 0) :
    carlsonRF (jacobiThetaTwo z τ ^ 2 / jacobiThetaTwo 0 τ ^ 2)
        (jacobiThetaThree z τ ^ 2 / jacobiThetaThree 0 τ ^ 2)
        (jacobiThetaFour z τ ^ 2 / jacobiThetaFour 0 τ ^ 2) =
      z * deriv (fun w ↦ jacobiThetaOne w τ) 0 / jacobiThetaOne z τ := by
  have hτ : 0 < τ.im := by
    by_contra! h
    simpa [jacobiThetaTwo_undef _ h] using h2 0 h0
  have hθ := pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)
  have hθ1 := deriv_jacobiThetaOne_zero_ne_zero hτ
  -- pass to the argument `u = z θ₃²(0|τ)` of Neville's functions
  have h := nevilleTheta_s_mul_carlsonRF_of_isPreconnected (τ := τ)
    (S := (jacobiThetaThree 0 τ ^ 2 * ·) '' S)
    (hS.image _ (continuous_const_mul _).continuousOn) ⟨0, h0, mul_zero _⟩
    (by simpa [nevilleTheta_jacobiThetaThree_zero_sq_mul, div_pow] using h2)
    (by simpa [nevilleTheta_jacobiThetaThree_zero_sq_mul, div_pow] using h3)
    (by simpa [nevilleTheta_jacobiThetaThree_zero_sq_mul, div_pow] using h4)
    (mem_image_of_mem _ hz)
  simp only [nevilleTheta_jacobiThetaThree_zero_sq_mul, ↓reduceIte, reduceCtorEq, one_mul,
    JacobiLetter.theta_s, JacobiLetter.theta_c, JacobiLetter.theta_d, JacobiLetter.theta_n,
    JacobiLetter.thetaConst_s, JacobiLetter.thetaConst_c, JacobiLetter.thetaConst_d,
    JacobiLetter.thetaConst_n, div_pow, ← mul_div_assoc] at h
  have h1 : jacobiThetaOne z τ ≠ 0 := by
    intro h1
    rw [h1, mul_zero, zero_div, zero_mul] at h
    exact mul_ne_zero hθ hz0 h.symm
  rw [eq_div_iff h1]
  refine mul_left_cancel₀ hθ ?_
  rw [div_mul_eq_mul_div, div_eq_iff hθ1] at h
  linear_combination h

/-- **Carlson's form of the theta argument near `0`** (DLMF 20.9.3, with a condition on `z`): for
`0 < τ.im` and all `z ≠ 0` in a neighbourhood of `0`, the squares of the quotients
`θⱼ(z|τ)/θⱼ(0|τ)`, `j = 2, 3, 4`, lie in the slit plane, and `R_F` at these squares is
`z θ₁′(0|τ)/θ₁(z|τ)`. -/
theorem eventually_carlsonRF_jacobiTheta {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      jacobiThetaTwo z τ ^ 2 / jacobiThetaTwo 0 τ ^ 2 ∈ slitPlane ∧
      jacobiThetaThree z τ ^ 2 / jacobiThetaThree 0 τ ^ 2 ∈ slitPlane ∧
      jacobiThetaFour z τ ^ 2 / jacobiThetaFour 0 τ ^ 2 ∈ slitPlane ∧
      carlsonRF (jacobiThetaTwo z τ ^ 2 / jacobiThetaTwo 0 τ ^ 2)
          (jacobiThetaThree z τ ^ 2 / jacobiThetaThree 0 τ ^ 2)
          (jacobiThetaFour z τ ^ 2 / jacobiThetaFour 0 τ ^ 2) =
        z * deriv (fun w ↦ jacobiThetaOne w τ) 0 / jacobiThetaOne z τ := by
  have hmem {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) :
      ∀ᶠ z in 𝓝 0, f z ^ 2 / f 0 ^ 2 ∈ slitPlane :=
    ((hf.continuous.pow 2).div_const _).continuousAt.eventually
      (isOpen_slitPlane.mem_nhds (by simp [div_self (pow_ne_zero 2 h0), one_mem_slitPlane]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hmem (differentiable_jacobiThetaTwo hτ) (jacobiThetaTwo_zero_ne_zero hτ)).and
      ((hmem (differentiable_jacobiThetaThree hτ) (jacobiThetaThree_zero_ne_zero hτ)).and
        (hmem (differentiable_jacobiThetaFour hτ) (jacobiThetaFour_zero_ne_zero hτ))))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with z hz hz0
  exact ⟨(hball z hz).1, (hball z hz).2.1, (hball z hz).2.2,
    carlsonRF_jacobiTheta_of_isPreconnected (convex_ball 0 r).isPreconnected
      (Metric.mem_ball_self hr) (fun w hw ↦ (hball w hw).1) (fun w hw ↦ (hball w hw).2.1)
      (fun w hw ↦ (hball w hw).2.2) hz hz0⟩

/-- **Carlson's form of the theta argument on the period rectangle** (DLMF 20.9.3, with a condition
on `z`): for `τ = it` and `z ≠ 0` with `|Re z| < π/2` and `|Im z| < πt/2`, `R_F` at the squares of
the quotients `θⱼ(z|τ)/θⱼ(0|τ)`, `j = 2, 3, 4`, is `z θ₁′(0|τ)/θ₁(z|τ)`. The bound on `Im z` forces
`0 < t`. The three squares lie in the slit plane by
`TauCeti.jacobiThetaTwo_I_mul_sq_div_sq_mem_slitPlane` and its analogues for `θ₃` and `θ₄`. -/
theorem carlsonRF_jacobiTheta {t : ℝ} {z : ℂ} (hz : z ≠ 0) (hre : |z.re| < π / 2)
    (him : |z.im| < π * t / 2) :
    carlsonRF (jacobiThetaTwo z (I * t) ^ 2 / jacobiThetaTwo 0 (I * t) ^ 2)
        (jacobiThetaThree z (I * t) ^ 2 / jacobiThetaThree 0 (I * t) ^ 2)
        (jacobiThetaFour z (I * t) ^ 2 / jacobiThetaFour 0 (I * t) ^ 2) =
      z * deriv (fun w ↦ jacobiThetaOne w (I * t)) 0 / jacobiThetaOne z (I * t) := by
  have hconv : Convex ℝ {w : ℂ | |w.re| < π / 2 ∧ |w.im| < π * t / 2} := by
    simp only [abs_lt]
    exact ((convex_Ioo (-(π / 2)) (π / 2)).linear_preimage reLm).inter
      ((convex_Ioo (-(π * t / 2)) (π * t / 2)).linear_preimage imLm)
  exact carlsonRF_jacobiTheta_of_isPreconnected hconv.isPreconnected
    (by simpa [Real.pi_pos] using (abs_nonneg _).trans_lt him)
    (fun w hw ↦ jacobiThetaTwo_I_mul_sq_div_sq_mem_slitPlane hw.1 hw.2)
    (fun w hw ↦ jacobiThetaThree_I_mul_sq_div_sq_mem_slitPlane hw.2)
    (fun w hw ↦ jacobiThetaFour_I_mul_sq_div_sq_mem_slitPlane hw.2) ⟨hre, him⟩ hz

end TauCeti
