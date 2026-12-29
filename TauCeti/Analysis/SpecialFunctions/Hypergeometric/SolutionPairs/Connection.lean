/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Connection at one for the regularized Gauss series

`Complex.regularizedGaussHGFun_connection_one` proves DLMF 15.8.4 on the intersection of
the unit disks about `0` and `1`. Write `𝐅` for `Complex.regularizedGaussHGFun`.

On the lens `‖z‖ < 1`, `‖1 - z‖ < 1` the function `𝐅(a, b; c; ·)` is a combination of the two
solutions of the hypergeometric equation at `1`. For `0 < re (c - a - b) < 1` the two coefficients
are found from Gauss's sum, as limits at `z = 1` of the function and of its derivative multiplied
by `(1 - z) ^ (1 - (c - a - b))`; the identity theorem extends the formula in `c`.

## References

* NIST *Digital Library of Mathematical Functions*, §15.8(i),
  <https://dlmf.nist.gov/15.8.i>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.2.5, p. 68, and §2.3,
  pp. 78–79.
* N. N. Lebedev, *Special Functions and Their Applications*, §9.5, pp. 247–250.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/PrincipalConnections.lean` and
`DLMF/Hypergeometric/Solutions/Connections.lean`, with the second coefficient found from the
limit of the scaled derivative `(1 - z)^(1 - (c - a - b)) 𝐅′(z)` at `z = 1`.
-/

public section

open Set Filter
open scoped Topology Real

namespace Complex

variable {a b c z : ℂ}

/-- The lens where both unit disks about `0` and `1` overlap. -/
private noncomputable abbrev lens : Set ℂ := Metric.ball 0 1 ∩ Metric.ball 1 1

/-- The representation of `𝐅(a, b; c; ·)` on the lens by the two solutions at `1`, with
coefficients `A` and `B`. -/
private def IsConnection (a b c A B : ℂ) : Prop :=
  ∀ z ∈ lens, regularizedGaussHGFun a b c z =
    A * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) +
      B * ((1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z))

/-- The first coefficient, from the limit at `z = 1`. -/
private theorem IsConnection.left {A B : ℂ} (h : IsConnection a b c A B)
    (h₀ : 0 < (c - a - b).re) :
    A * (Gamma (1 - (c - a - b)))⁻¹ =
      Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have := nhdsWithin_ball_zero_inter_ball_one_neBot
  have hF := tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h₀ ⊢; linarith)
  rw [← nhdsWithin_ball_zero_inter_ball_one] at hF
  have h1z : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_id (α := ℂ) (x := 𝓝 1))
  have hR := (((tendsto_regularizedGaussHGFun_one_sub a b (a + b - c + 1)).const_mul A).add
    ((((tendsto_cpow_nhds_zero h₀).comp h1z).mul
      (tendsto_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1))).const_mul
        B)).mono_left (nhdsWithin_le_nhds (s := lens))
  have hparam : a + b - c + 1 = 1 - (c - a - b) := by ring
  rw [zero_mul, mul_zero, add_zero, hparam] at hR
  refine tendsto_nhds_unique (hR.congr' ?_) hF
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [h z hz, hparam, Function.comp_apply]

/-- The derivative of the representation, multiplied by `(1 - z) ^ (1 - (c - a - b))`. -/
private theorem IsConnection.deriv {A B : ℂ} (h : IsConnection a b c A B) (hz : z ∈ lens) :
    a * b * regularizedGaussHGFun (c - a) (c - b) (c + 1) z =
      A * ((1 - z) ^ (1 - (c - a - b)) *
        -(a * b * regularizedGaussHGFun (a + 1) (b + 1) (a + b - c + 1 + 1) (1 - z))) +
      B * (-((c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        (1 - z) * -((c - a) * (c - b) *
          regularizedGaussHGFun (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - z))) := by
  obtain ⟨hz₀, hz₁⟩ := mem_ball_zero_inter_ball_one_iff.mp hz
  have hs := one_sub_mem_slitPlane_of_norm_lt_one hz₀
  have hne := slitPlane_ne_zero hs
  have hR := ((hasDerivAt_regularizedGaussHGFun_one_sub a b (a + b - c + 1) hz₁).const_mul A).add
    (((((hasDerivAt_id z).const_sub 1).cpow_const (c := c - a - b) hs).mul
      (hasDerivAt_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1) hz₁)).const_mul B)
  have hL := (hasDerivAt_regularizedGaussHGFun a b c hz₀).unique (hR.congr_of_eventuallyEq
    (by filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hz] with w hw
        using h w hw))
  rw [regularizedGaussHGFun_euler (a + 1) (b + 1) (c + 1) hz₀] at hL
  simp only [add_sub_add_right_eq_sub, show c - a - (b + 1) = c - a - b - 1 by ring] at hL
  have e₁ : (1 - z) ^ (1 - (c - a - b)) * (1 - z) ^ (c - a - b - 1) = 1 := by
    rw [← cpow_add _ _ hne, sub_add_sub_cancel, sub_self, cpow_zero]
  have e₂ : (1 - z) ^ (1 - (c - a - b)) * (1 - z) ^ (c - a - b) = 1 - z := by
    rw [← cpow_add _ _ hne, sub_add_cancel, cpow_one]
  simp only [id] at hL
  linear_combination (1 - z) ^ (1 - (c - a - b)) * hL -
    (a * b * regularizedGaussHGFun (c - a) (c - b) (c + 1) z +
      B * (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) * e₁ -
    B * ((c - a) * (c - b) *
      regularizedGaussHGFun (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - z)) * e₂

/-- The second coefficient, from the limit of the derivative at `z = 1`. -/
private theorem IsConnection.right {A B : ℂ} (h : IsConnection a b c A B)
    (h₁ : (c - a - b).re < 1) :
    B * (Gamma (c - a - b))⁻¹ = -(Gamma (1 - (c - a - b)) * (Gamma a * Gamma b)⁻¹) := by
  have := nhdsWithin_ball_zero_inter_ball_one_neBot
  have hF := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := c - a) (b := c - b)
    (c := c + 1) (by simp only [sub_re, add_re, one_re] at h₁ ⊢; linarith)).const_mul (a * b)
  rw [← nhdsWithin_ball_zero_inter_ball_one,
    show c + 1 - (c - a) - (c - b) = 1 - (c - a - b) by ring,
    show c + 1 - (c - a) = a + 1 by ring, show c + 1 - (c - b) = b + 1 by ring] at hF
  have h1z : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_id (α := ℂ) (x := 𝓝 1))
  have hp := (tendsto_cpow_nhds_zero (s := 1 - (c - a - b)) (by simpa using h₁)).comp h1z
  have hR := (((hp.mul ((tendsto_regularizedGaussHGFun_one_sub (a + 1) (b + 1)
      (a + b - c + 1 + 1)).const_mul (a * b)).neg).const_mul A).add
    ((((tendsto_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1)).const_mul
      (c - a - b)).neg.add (h1z.mul ((tendsto_regularizedGaussHGFun_one_sub (c - a + 1) (c - b + 1)
        (c - a - b + 1 + 1)).const_mul ((c - a) * (c - b))).neg)).const_mul B)).mono_left
      (nhdsWithin_le_nhds (s := lens))
  have hlim := tendsto_nhds_unique (hR.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (h.deriv hz).symm)) hF
  have hs := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - a - b)
  have ha := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  have hb := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
  rw [hs, mul_inv, ha, hb]
  rw [div_eq_mul_inv, mul_inv] at hlim
  linear_combination -hlim

/-- The connection formula on the lens for `0 < re (c - a - b) < 1`. -/
private theorem regularizedGaussHGFun_connection_one_of_re (hz : z ∈ lens)
    (h₀ : 0 < (c - a - b).re) (h₁ : (c - a - b).re < 1) :
    sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z =
      (Gamma (c - a) * Gamma (c - b))⁻¹ * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have hint (n : ℤ) : c - a - b ≠ n := fun hn => by
    rw [hn, intCast_re] at h₀ h₁
    have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
    omega
  obtain ⟨A, B, hAB⟩ :=
    (Metric.isOpen_ball.inter Metric.isOpen_ball :
      IsOpen lens).exists_eq_mul_add_mul_regularizedGaussHGFun_one_sub_of_hypergeometricEquation
      ((convex_ball 0 1).inter (convex_ball 1 1)).isPreconnected
      (fun w hw => ⟨one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_inter_ball_one_iff.mp hw).1,
        (mem_ball_zero_inter_ball_one_iff.mp hw).2⟩) hint
      (fun w hw => (analyticAt_regularizedGaussHGFun a b c
        (mem_ball_zero_inter_ball_one_iff.mp hw).1).differentiableAt.differentiableWithinAt)
      (fun w hw => regularizedGaussHGFun_ode a b c (mem_ball_zero_inter_ball_one_iff.mp hw).1)
  have hA := IsConnection.left hAB h₀
  have hB := IsConnection.right hAB h₁
  have hΓ₀ : Gamma (c - a - b) ≠ 0 := Gamma_ne_zero_of_re_pos h₀
  have hΓ₁ : Gamma (1 - (c - a - b)) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using h₁)
  rw [mul_inv_eq_iff_eq_mul₀ hΓ₁, div_eq_mul_inv] at hA
  rw [mul_inv_eq_iff_eq_mul₀ hΓ₀] at hB
  rw [hAB z hz, hA, hB, ← inv_Gamma_mul_inv_Gamma_one_sub]
  field_simp
  ring

/-- **DLMF 15.8.4** for the series: for all complex `a`, `b`, `c` and `‖z‖ < 1`, `‖1 - z‖ < 1`,
the function `𝐅(a, b; c; z)` times `sin (π (c - a - b)) / π` is a combination of two functions of
`1 - z`. -/
theorem regularizedGaussHGFun_connection_one (a b c : ℂ) (hz : ‖z‖ < 1) (hz₁ : ‖1 - z‖ < 1) :
    sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z =
      (Gamma (c - a) * Gamma (c - b))⁻¹ * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have hne : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  have hΓ (d : ℂ) : Differentiable ℂ fun c => (Gamma (c - d))⁻¹ :=
    differentiable_one_div_Gamma.comp (differentiable_id.sub_const d)
  have hf : Differentiable ℂ fun c => sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z :=
    Differentiable.mul (by fun_prop) (Differentiable.regularizedGaussHGFun (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) fun _ => hz)
  have hg : Differentiable ℂ fun c => (Gamma (c - a) * Gamma (c - b))⁻¹ *
      regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
    simp only [mul_inv]
    refine (((hΓ a).mul (hΓ b)).mul (Differentiable.regularizedGaussHGFun (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) fun _ => hz₁)).sub
      (Differentiable.mul (Differentiable.mul_const (fun c => ?_) _)
        (Differentiable.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) fun _ => hz₁))
    exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hne)
  refine congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := a + b + 1 / 2) ?_) c
  have hcont : Continuous fun c : ℂ => (c - a - b).re := by fun_prop
  have hhalf : a + b + 1 / 2 - a - b = 1 / 2 := by ring
  filter_upwards [hcont.continuousAt.eventually_const_lt (u := 0) (by simp only [hhalf]; norm_num),
    hcont.continuousAt.eventually_lt_const (u := 1) (by simp only [hhalf]; norm_num)] with c h₀ h₁
  exact regularizedGaussHGFun_connection_one_of_re
    (mem_ball_zero_inter_ball_one_iff.mpr ⟨hz, hz₁⟩) h₀ h₁

end Complex
