/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Limits of the theta functions at the cusp `i∞`

As `im τ → ∞`, uniformly in `re τ` and locally uniformly in `z`, the theta functions `θ₃(z|τ)` and
`θ₄(z|τ)` tend to `1`, and the quotients `θ₂(z|τ)/θ₂(0|τ)` and `θ₁(z|τ)/θ₂(0|τ)` tend to `cos z`
and `sin z`. The local uniformity is expressed by letting `z` converge along the same filter as
`τ`. In particular the theta constants `θ₃(0|τ)` and `θ₄(0|τ)` tend to `1`.

## Main results

* `Filter.Tendsto.jacobiThetaThree_comap_im_atTop`,
  `Filter.Tendsto.jacobiThetaFour_comap_im_atTop`: `θ₃(z|τ) → 1` and `θ₄(z|τ) → 1` as
  `im τ → ∞` and `z → z₀`.
* `Filter.Tendsto.jacobiThetaTwo_div_jacobiThetaTwo_zero_comap_im_atTop`,
  `Filter.Tendsto.jacobiThetaOne_div_jacobiThetaTwo_zero_comap_im_atTop`:
  `θ₂(z|τ)/θ₂(0|τ) → cos z₀` and `θ₁(z|τ)/θ₂(0|τ) → sin z₀` as `im τ → ∞` and `z → z₀`.
* `TauCeti.tendstoLocallyUniformly_deriv_deriv_jacobiThetaFour_comap_im_atTop`: `θ₄′′(z|τ) → 0`
  locally uniformly in `z` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiThetaThree_zero_comap_im_atTop`: `θ₃(0|τ) → 1` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiThetaFour_zero_comap_im_atTop`: `θ₄(0|τ) → 1` as `im τ → ∞`.

## Attribution

The limits of `θ₁`, …, `θ₄` at a variable argument are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>),
`DLMF/JacobiElliptic/SpecialValues/ModulusLimits.lean`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.1.14)–(2.1.17), p. 26.
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

variable {α : Type*} {l : Filter α} {z τ : α → ℂ} {z₀ : ℂ}

/-! ### The theta functions -/

/-- `θ₃(z|τ) → 1` as `im τ → ∞` and `z → z₀`. -/
theorem _root_.Filter.Tendsto.jacobiThetaThree_comap_im_atTop (hz : Tendsto z l (𝓝 z₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiThetaThree (z x) (τ x)) l (𝓝 1) := by
  simp only [jacobiThetaThree_def]
  exact Tendsto.jacobiTheta₂_comap_im_atTop (hz.div_const _) hτ

/-- `θ₄(z|τ) → 1` as `im τ → ∞` and `z → z₀`. -/
theorem _root_.Filter.Tendsto.jacobiThetaFour_comap_im_atTop (hz : Tendsto z l (𝓝 z₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiThetaFour (z x) (τ x)) l (𝓝 1) := by
  simp only [jacobiThetaFour_def]
  exact Tendsto.jacobiTheta₂_comap_im_atTop ((hz.div_const _).add_const _) hτ

/-- `θ₂(z|τ)/θ₂(0|τ) → cos z₀` as `im τ → ∞` and `z → z₀`. -/
theorem _root_.Filter.Tendsto.jacobiThetaTwo_div_jacobiThetaTwo_zero_comap_im_atTop
    (hz : Tendsto z l (𝓝 z₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiThetaTwo (z x) (τ x) / jacobiThetaTwo 0 (τ x)) l (𝓝 (cos z₀)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hnum := Tendsto.jacobiTheta₂_add_div_two_comap_im_atTop (hz.div_const (π : ℂ)) hτ
  have hden := Tendsto.jacobiTheta₂_add_div_two_comap_im_atTop
    (tendsto_const_nhds (x := (0 : ℂ) / π)) hτ
  have hexp : Tendsto (fun x ↦ cexp (I * z x)) l (𝓝 (cexp (I * z₀))) :=
    (continuous_exp.tendsto _).comp (hz.const_mul I)
  -- the multiplier `M(0|τ) = e^{πiτ/4}` cancels in the quotient
  have hM (x : α) : thetaMultiplier (z x) (τ x) = cexp (I * z x) * thetaMultiplier 0 (τ x) := by
    rw [thetaMultiplier_def, thetaMultiplier_def, mul_zero, zero_add, exp_add]
  have hquot (x : α) : jacobiThetaTwo (z x) (τ x) / jacobiThetaTwo 0 (τ x) =
      cexp (I * z x) * jacobiTheta₂ (z x / π + τ x / 2) (τ x) /
        jacobiTheta₂ (0 / π + τ x / 2) (τ x) := by
    rw [jacobiThetaTwo_def, jacobiThetaTwo_def, hM, mul_right_comm,
      mul_comm (thetaMultiplier 0 _), mul_div_mul_right _ _ (thetaMultiplier_ne_zero 0 _)]
  have hcos : cexp (I * z₀) * (1 + cexp (-(2 * π * I * (z₀ / π)))) = 2 * cos z₀ := by
    rw [two_cos, mul_add, mul_one, ← exp_add]
    congr 2
    · ring
    · field_simp
      ring
  have hlim : cexp (I * z₀) * (1 + cexp (-(2 * π * I * (z₀ / π)))) /
      (1 + cexp (-(2 * π * I * (0 / π)))) = cos z₀ := by
    rw [hcos, zero_div, mul_zero, neg_zero, exp_zero, one_add_one_eq_two,
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [← hlim]
  exact ((hexp.mul hnum).div hden (by simp)).congr fun x ↦ (hquot x).symm

/-- `θ₁(z|τ)/θ₂(0|τ) → sin z₀` as `im τ → ∞` and `z → z₀`. -/
theorem _root_.Filter.Tendsto.jacobiThetaOne_div_jacobiThetaTwo_zero_comap_im_atTop
    (hz : Tendsto z l (𝓝 z₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiThetaOne (z x) (τ x) / jacobiThetaTwo 0 (τ x)) l (𝓝 (sin z₀)) := by
  rw [← cos_sub_pi_div_two]
  refine (Tendsto.jacobiThetaTwo_div_jacobiThetaTwo_zero_comap_im_atTop
    (hz.sub_const _) hτ).congr fun x ↦ ?_
  rw [← jacobiThetaOne_add_pi_div_two, sub_add_cancel]

/-- The second derivative of `θ₄(·|τ)` tends to `0` locally uniformly as `im τ → ∞`. -/
theorem tendstoLocallyUniformly_deriv_deriv_jacobiThetaFour_comap_im_atTop :
    TendstoLocallyUniformly (fun τ ↦ deriv (deriv (jacobiThetaFour · τ))) (fun _ ↦ 0)
      (comap im atTop) := by
  have h : TendstoLocallyUniformlyOn (fun τ w ↦ jacobiThetaFour w τ) (fun _ ↦ 1)
      (comap im atTop) Set.univ := by
    rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    exact fun w _ ↦ tendsto_const_nhds.prodMk_nhds
      (Tendsto.jacobiThetaFour_comap_im_atTop tendsto_snd tendsto_fst) |>.mono_right
        (nhds_le_uniformity _)
  have hτ : ∀ᶠ τ : ℂ in comap im atTop, 0 < τ.im := tendsto_comap.eventually_gt_atTop 0
  have h' := (h.deriv (hτ.mono fun τ hτ ↦ (differentiable_jacobiThetaFour hτ).differentiableOn)
    isOpen_univ).deriv (hτ.mono fun τ hτ ↦
      ((differentiable_jacobiThetaFour hτ).differentiableOn.deriv isOpen_univ)) isOpen_univ
  simpa [Function.comp_def] using tendstoLocallyUniformlyOn_univ.mp h'

/-! ### The theta constants -/

/-- `θ₃(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaThree_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaThree 0 τ) (comap im atTop) (𝓝 1) :=
  Tendsto.jacobiThetaThree_comap_im_atTop tendsto_const_nhds tendsto_id

/-- `θ₄(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaFour_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaFour 0 τ) (comap im atTop) (𝓝 1) :=
  Tendsto.jacobiThetaFour_comap_im_atTop tendsto_const_nhds tendsto_id

end TauCeti
