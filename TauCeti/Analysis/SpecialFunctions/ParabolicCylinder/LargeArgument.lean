/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The expansions of Weber's functions for large argument

For every complex `a`, Weber's parabolic cylinder functions have the Poincaré expansions
(DLMF 12.9.1 and 12.9.2)

* `U(a, z) ∼ e^{−z²/4} z^{−a−½} ∑ (−1)^s (½ + a)_{2s} / (s! (2z²)^s)` as `z → ∞` in
  `|arg z| ≤ 3π/4 − δ`;
* `V(a, z) ∼ √(2/π) e^{z²/4} z^{a−½} ∑ (½ − a)_{2s} / (s! (2z²)^s)` as `z → ∞` in
  `|arg z| ≤ π/4 − δ`,

for every `δ > 0`. So `U(a, ·)` is recessive and `V(a, ·)` is dominant along the positive axis.

For `Re a > −½` the Laplace form DLMF 12.5.1 of `U` may be taken along any ray `arg t = θ` with
`|θ| < π/4`, where `e^{−t²/2}` still decays. Both sides are entire in `z`, so the rotated form
holds for every `z`. Watson's lemma along the ray gives the expansion in `|arg z + θ| < π/2`, and
two rays, near `θ = ±π/4`, cover the sector `|arg z| ≤ 3π/4 − δ`. The recurrence DLMF 12.8.1 in
the form `G(a − 1, z) = G(a, z) + (a + ½) z^{−2} G(a + 1, z)`, for
`G(a, z) = e^{z²/4} z^{a+½} U(a, z)`, carries the expansion to every `a`. The expansion of `V`
follows from the connection formula DLMF 12.2.20, in which the term in `U(a, z)` is
exponentially small in the smaller sector.

## Main results

* `TauCeti.parabolicCylinderU_eq_rotated_integral`: the Laplace form of `U` along the ray
  `arg t = θ`, `|θ| < π/4`, for `Re a > −½` and every complex `z`, with absolute convergence
  `TauCeti.integrableOn_parabolicCylinderU_rotated_integrand`.
* `TauCeti.parabolicCylinderU_normalized_recurrence` and
  `TauCeti.parabolicCylinderU_sum_recurrence`: parameter shifts for the normalized function
  and its truncated expansion.
* `TauCeti.hasAsymptoticExpansion_parabolicCylinderU` and
  `TauCeti.isBigO_parabolicCylinderU_sub_sum`: the expansion DLMF 12.9.1 of `U`.
* `TauCeti.hasAsymptoticExpansion_parabolicCylinderV` and
  `TauCeti.isBigO_parabolicCylinderV_sub_sum`: the expansion DLMF 12.9.2 of `V`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.9(i)](https://dlmf.nist.gov/12.9.i),
  equations 12.9.1 and 12.9.2, and [§2.4(i)](https://dlmf.nist.gov/2.4.i) (rotation of the path
  of a Laplace integral).
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §10.6,
  equation (10.6.6), p. 292, and the recurrence (10.6.5). The proof for `U` follows this route: the
  Laplace integral, rotated rays for the full sector, and the recurrence in the parameter.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.5, p. 347.
-/

public section

open Asymptotics Bornology Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### The Laplace kernel of `U` in the sector `|arg t| < π/4` -/

/-- The kernel `t^{a−½} e^{−t²/2}` of the Laplace form of `U`. -/
private noncomputable def weberKernel (a t : ℂ) : ℂ := t ^ (a - 1 / 2) * cexp (-t ^ 2 / 2)

private theorem differentiableOn_weberKernel (a : ℂ) :
    DifferentiableOn ℂ (weberKernel a) {t | t ≠ 0 ∧ -(π / 4) < arg t ∧ arg t < π / 4} := by
  intro t ⟨ht0, ht₁, ht₂⟩
  have ht : t ∈ slitPlane := mem_slitPlane_of_abs_arg_lt
    ((abs_lt.2 ⟨ht₁, ht₂⟩).trans (by linarith [Real.pi_pos])) ht0
  exact ((differentiableAt_id.cpow_const ht).mul (by fun_prop)).differentiableWithinAt

/-- The expansion of the kernel at `0`: `t^{a−½} e^{−t²/2} ∼ ∑ (−1)^s/(2^s s!) t^{2s+a−½}`. -/
private theorem isBigO_weberKernel_sub_sum (a : ℂ) (N : ℕ) {S : Set ℂ}
    (hS : ∀ t ∈ S, t ≠ 0) :
    (fun t => weberKernel a t -
        ∑ s ∈ Finset.range N, (-1) ^ s / (2 ^ s * s !) * t ^ (2 * s + a + 1 / 2 - 1 : ℂ))
      =O[𝓝[S] 0] fun t => ‖t‖ ^ ((2 * N + a + 1 / 2 : ℂ).re - 1) := by
  have h0 : ∀ᶠ t in 𝓝[S] (0 : ℂ), t ≠ 0 := eventually_nhdsWithin_of_forall hS
  have hsq : Tendsto (fun t : ℂ => -t ^ 2 / 2) (𝓝[S] 0) (𝓝 0) := by
    have h : Continuous fun t : ℂ => -t ^ 2 / 2 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow := (isTheta_cpow_const_rpow (l := 𝓝[S] 0) (f := fun t : ℂ => t) (b := a - 1 / 2)
    fun _ _ => h0).isBigO
  have hN : (fun t : ℂ => (-t ^ 2 / 2) ^ N) =O[𝓝[S] 0] fun t => ‖t‖ ^ (2 * N) :=
    IsBigO.of_bound ((1 / 2) ^ N) (Eventually.of_forall fun t => le_of_eq <| by
      simp only [norm_pow, norm_div, norm_neg, norm_norm, RCLike.norm_ofNat, pow_mul]
      ring)
  refine (hpow.mul (((exp_sub_sum_range_isBigO_pow N).comp_tendsto hsq).trans hN)).congr' ?_ ?_
  · filter_upwards [h0] with t ht
    simp only [weberKernel, Function.comp_apply, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (2 * s + a + 1 / 2 - 1 : ℂ) = (a - 1 / 2) + (2 * s : ℕ) by push_cast; ring,
      cpow_add _ _ ht, cpow_natCast, pow_mul, div_pow, neg_pow]
    ring
  · filter_upwards [h0] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 ht)]
    congr 1
    simp
    ring

/-- In a closed subsector of `|arg z| < π/4`, `e^{−z²/2}` beats every power of `z`. -/
private theorem isBigO_cpow_mul_cexp_neg_sq (b : ℂ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (fun z : ℂ => z ^ b * cexp (-z ^ 2 / 2)) =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 4 - δ}]
      fun z => ‖z‖ ^ r := by
  have hsub : {z : ℂ | |arg z| ≤ π / 4 - δ} ⊆ {z | |2 * arg z| ≤ π / 2 - 2 * δ} := fun z hz => by
    rw [mem_ofPred_eq] at hz ⊢
    rw [abs_mul, abs_two]
    linarith
  refine ((isLittleO_cpow_mul_cexp_neg_mul_cpow_sector (c := 1 / 2) (α := 2)
    (θ := π / 2 - 2 * δ) (by norm_num) two_pos (by linarith) b r).isBigO.mono
      (inf_le_inf_left (cobounded ℂ) (principal_mono.2 hsub))).congr_left fun z => ?_
  rw [ofReal_ofNat, cpow_ofNat]
  congr 2
  push_cast
  ring

private theorem isBigO_weberKernel_cobounded (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    weberKernel a =O[cobounded ℂ ⊓ 𝓟 {t | -(π / 4) + δ ≤ arg t ∧ arg t ≤ π / 4 - δ}]
      fun t => Real.exp (0 * ‖t‖) := by
  have h := isBigO_cpow_mul_cexp_neg_sq (a - 1 / 2) hδ 0
  simp only [Real.rpow_zero] at h
  simp only [zero_mul, Real.exp_zero]
  exact h.mono (inf_le_inf_left _ (principal_mono.2 fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], ht.2⟩))

/-! ### The rotated Laplace form -/

/-- For `|θ| < π/4`, the integrand of the Laplace form of `U` along the ray `arg t = θ` is a
constant multiple of a Gaussian–Laplace integrand of rate `e^{2iθ}/2`. -/
private theorem rotated_integrand_eq (a : ℂ) {θ : ℝ} (hθ : |θ| < π / 4) (z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    cexp (-z * cexp (θ * I) * r) * ((r : ℂ) * cexp (θ * I)) ^ (a - 1 / 2) *
        cexp (-((r : ℂ) * cexp (θ * I)) ^ 2 / 2) =
      cexp (θ * I * (a - 1 / 2)) * ((r : ℂ) ^ (a + 1 / 2 - 1) *
        cexp (-(cexp (θ * I) ^ 2 / 2) * (r : ℂ) ^ 2 - z * cexp (θ * I) * r)) := by
  have hθ' := abs_lt.1 hθ
  have harg : arg ((r : ℂ) * cexp (θ * I)) = arg (r : ℂ) + θ := by
    rw [arg_ofReal_mul_exp_mul_I hr ⟨by linarith, by linarith⟩, arg_ofReal_of_nonneg hr.le,
      zero_add]
  rw [mul_exp_mul_I_cpow_of_arg_eq harg, show a + 1 / 2 - 1 = a - 1 / 2 by ring,
    show -(cexp (θ * I) ^ 2 / 2) * (r : ℂ) ^ 2 - z * cexp (θ * I) * r =
      -z * cexp (θ * I) * r + -((r : ℂ) * cexp (θ * I)) ^ 2 / 2 by ring, Complex.exp_add]
  ring

private theorem re_cexp_mul_I_sq_div_two_pos {θ : ℝ} (hθ : |θ| < π / 4) :
    0 < (cexp (θ * I) ^ 2 / 2).re := by
  have hθ' := abs_lt.1 hθ
  rw [div_ofNat_re, re_exp_ofReal_mul_I_pow, Nat.cast_ofNat]
  exact half_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- For `Re a > −½` and `|θ| < π/4`, the Laplace form of `U(a, z)` along the ray `arg t = θ`
converges absolutely for every complex `z`. -/
theorem integrableOn_parabolicCylinderU_rotated_integrand {a : ℂ} (ha : -1 / 2 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 4) (z : ℂ) :
    IntegrableOn (fun r : ℝ => cexp (-z * cexp (θ * I) * r) *
      ((r : ℂ) * cexp (θ * I)) ^ (a - 1 / 2) * cexp (-((r : ℂ) * cexp (θ * I)) ^ 2 / 2))
      (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (re_cexp_mul_I_sq_div_two_pos hθ)
      (s := a + 1 / 2) (by simp; linarith) (z * cexp (θ * I))).const_mul _)
    (fun _ hr => (rotated_integrand_eq a hθ z hr).symm) measurableSet_Ioi

/-- The Laplace integral of the kernel along the ray `arg t = θ`, at `z = e^ζ`. -/
private theorem rayLaplace_weberKernel (a : ℂ) (θ : ℝ) (ζ : ℂ) :
    rayLaplace (weberKernel a) θ ζ = cexp (θ * I) * ∫ r in Ioi (0 : ℝ),
      cexp (-cexp ζ * cexp (θ * I) * r) * ((r : ℂ) * cexp (θ * I)) ^ (a - 1 / 2) *
        cexp (-((r : ℂ) * cexp (θ * I)) ^ 2 / 2) := by
  simp only [rayLaplace_def, weberKernel, smul_eq_mul, Complex.exp_add, neg_mul, mul_assoc]

/-- The Laplace form DLMF 12.5.1 of `U`, written with the kernel. -/
private theorem parabolicCylinderU_eq_integral_weberKernel {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) :
    Gamma (1 / 2 + a) * (cexp (z ^ 2 / 4) * parabolicCylinderU a z) =
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • weberKernel a t := by
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hexp : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  have hint : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t)) =
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • weberKernel a t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [weberKernel, smul_eq_mul, sub_eq_add_neg, Complex.exp_add]
    ring
  rw [parabolicCylinderU_eq_integral ha, hint, ← mul_assoc, ← mul_assoc, mul_div_assoc',
    mul_assoc (Gamma _), hexp, mul_one, div_self hΓ, one_mul]

/-- **The rotated Laplace form of `U`**: for `Re a > −½`, `|θ| < π/4` and every complex `z`,
`Γ(½ + a) e^{z²/4} U(a, z) = e^{iθ} ∫₀^∞ e^{−z e^{iθ} r} (r e^{iθ})^{a−½} e^{−(r e^{iθ})²/2} dr`,
the integral `∫ e^{−zt} t^{a−½} e^{−t²/2} dt` along the ray `arg t = θ`. The case `θ = 0` is
DLMF 12.5.1. -/
theorem parabolicCylinderU_eq_rotated_integral {a : ℂ} (ha : -1 / 2 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 4) (z : ℂ) :
    Gamma (1 / 2 + a) * (cexp (z ^ 2 / 4) * parabolicCylinderU a z) =
      cexp (θ * I) * ∫ r in Ioi (0 : ℝ), cexp (-z * cexp (θ * I) * r) *
        ((r : ℂ) * cexp (θ * I)) ^ (a - 1 / 2) * cexp (-((r : ℂ) * cexp (θ * I)) ^ 2 / 2) := by
  have hs : 0 < (a + 1 / 2).re := by simp; linarith
  have hπ := Real.pi_pos
  -- both sides are entire
  have hL : Differentiable ℂ fun z =>
      Gamma (1 / 2 + a) * (cexp (z ^ 2 / 4) * parabolicCylinderU a z) := by
    have := differentiable_parabolicCylinderU a
    fun_prop
  have hR : Differentiable ℂ fun z => cexp (θ * I) * ∫ r in Ioi (0 : ℝ),
      cexp (-z * cexp (θ * I) * r) * ((r : ℂ) * cexp (θ * I)) ^ (a - 1 / 2) *
        cexp (-((r : ℂ) * cexp (θ * I)) ^ 2 / 2) := by
    have h := ((differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi
      (re_cexp_mul_I_sq_div_two_pos hθ) hs).comp
        (differentiable_id.mul_const (cexp (θ * I)))).const_mul
          (cexp (θ * I) * cexp (θ * I * (a - 1 / 2)))
    convert h using 1
    funext w
    simp only [Function.comp_apply, id_eq]
    rw [mul_assoc (cexp _), ← integral_const_mul (cexp (θ * I * (a - 1 / 2)))]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) =>
      rotated_integrand_eq a hθ w hr
  -- they agree near `z = 1`, where the rays `0` and `θ` both converge
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1) (fun z _ => hL.analyticAt z)
    (fun z _ => hR.analyticAt z) ?_) z
  have hmem (η : ℝ) (hη : |η| < π / 4) : rayLaplaceDomain 0 η ∈ 𝓝 (log 1) := by
    refine (isOpen_rayLaplaceDomain 0 η).mem_nhds ?_
    have h := abs_lt.1 hη
    rw [log_one, mem_rayLaplaceDomain, zero_add, exp_ofReal_mul_I_re, zero_im, zero_add]
    exact ⟨by linarith, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  have hlog : ContinuousAt log 1 := continuousAt_clog one_mem_slitPlane
  filter_upwards [hlog (hmem 0 (by simpa using by positivity)), hlog (hmem θ hθ),
    eventually_ne_nhds one_ne_zero] with w hw₀ hwθ hw
  have hglue := eqOn_rayLaplace (q := weberKernel a) (α₁ := -(π / 4)) (α₂ := π / 4) (σ := 0)
    (a := (a + 1 / 2).re) (θ := 0) (θ' := θ) (by linarith) (by linarith)
    (differentiableOn_weberKernel a) hs
    (fun δ _ => by
      simpa using isBigO_weberKernel_sub_sum a 0
        (S := {t | t ≠ 0 ∧ -(π / 4) + δ ≤ arg t ∧ arg t ≤ π / 4 - δ}) fun _ ht => ht.1)
    (fun δ hδ => isBigO_weberKernel_cobounded a hδ) ⟨by linarith, by linarith⟩ (abs_lt.1 hθ)
    ⟨hw₀, hwθ⟩
  rw [rayLaplace_weberKernel a θ, exp_log hw] at hglue
  rw [← hglue, rayLaplace_zero_angle, exp_log hw, parabolicCylinderU_eq_integral_weberKernel ha]

/-! ### The expansion of `U` -/

/-- The expansion of `U` for `Re a > −½` in the sector covered by one ray. -/
private theorem hasAsymptoticExpansion_parabolicCylinderU_ray {a : ℂ} (ha : -1 / 2 < a.re)
    {θ δ : ℝ} (hθ : |θ| < π / 4) (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z + θ| ≤ π / 2 - δ})
      (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s))
      fun z => cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z := by
  have hs : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have h0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z + θ| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  have hW := hasAsymptoticExpansion_rayLaplace (q := weberKernel a) (α₁ := -(π / 4))
    (α₂ := π / 4) (σ := 0) (α := fun s => 2 * s + a + 1 / 2)
    (c := fun s => (-1) ^ s / (2 ^ s * s !)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (differentiableOn_weberKernel a).continuousOn
    (fun s => by simp; linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])
    (fun δ _ N => isBigO_weberKernel_sub_sum a N fun _ ht => ht.1)
    (fun δ hδ => isBigO_weberKernel_cobounded a hδ) (abs_lt.1 hθ) hδ
  refine (((((hW.comp_tendsto (tendsto_log_cobounded_sector θ (π / 2 - δ))).smul_left
    fun z => z ^ (a + 1 / 2)).const_smul (Gamma (1 / 2 + a))⁻¹).congr_scale fun s => ?_).congr'
      ?_).congr_coeff fun s => ?_
  · filter_upwards [h0] with z hz
    have hpow : z ^ (2 * s) = cexp (2 * s * log z) := by
      rw [show (2 * s * log z : ℂ) = (2 * s : ℕ) * log z by push_cast; ring,
        Complex.exp_natCast_mul, exp_log hz]
    rw [cpow_def_of_ne_zero hz, ← Complex.exp_add, hpow, ← Complex.exp_neg]
    ring_nf
  · filter_upwards [h0] with z hz
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [rayLaplace_weberKernel, exp_log hz, ← parabolicCylinderU_eq_rotated_integral ha hθ,
      mul_left_comm _ (Gamma _), inv_mul_cancel_left₀ hΓ]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (2 * s + a + 1 / 2 : ℂ) = 1 / 2 + a + (2 * s : ℕ) by push_cast; ring,
      Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hs),
      mul_comm (Polynomial.eval _ _), mul_assoc, inv_mul_cancel_left₀ hΓ]
    ring

/-- The coefficients of 12.9.1 satisfy the recurrence of `e^{z²/4} z^{a+½} U(a, z)` in `a`. -/
private theorem parabolicCylinderU_coeff_succ (x : ℂ) (s : ℕ) :
    (-1) ^ (s + 1) * (ascPochhammer ℂ (2 * (s + 1))).eval (x - 1) / ((s + 1)! * 2 ^ (s + 1)) =
      (-1) ^ (s + 1) * (ascPochhammer ℂ (2 * (s + 1))).eval x / ((s + 1)! * 2 ^ (s + 1)) +
        x * ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (x + 1) / (s ! * 2 ^ s)) := by
  have h := congrFun (bwdDiff_ascPochhammer_succ_eval (R := ℂ) (2 * s + 1)) x
  rw [bwdDiff_apply, ascPochhammer_succ_eval_left (2 * s) x] at h
  have h1 : (s + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero s
  have h2 : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
  rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, Nat.factorial_succ]
  push_cast at h ⊢
  field_simp
  linear_combination (-1) ^ s * 2 ^ s * h

/-- The recurrence DLMF 12.8.1 for `G(a, z) = e^{z²/4} z^{a+½} U(a, z)`:
`G(a, z) = G(a + 1, z) + (a + 3/2) z^{−2} G(a + 2, z)`. -/
theorem parabolicCylinderU_normalized_recurrence (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z =
      cexp (z ^ 2 / 4) * z ^ (a + 1 + 1 / 2) * parabolicCylinderU (a + 1) z +
        (a + 3 / 2) * (z ^ 2)⁻¹ *
          (cexp (z ^ 2 / 4) * z ^ (a + 2 + 1 / 2) * parabolicCylinderU (a + 2) z) := by
  have hU := parabolicCylinderU_recurrence (a + 1) z
  rw [add_sub_cancel_right, show a + 1 + 1 = a + 2 by ring] at hU
  rw [show a + 1 + 1 / 2 = a + 1 / 2 + 1 by ring,
    show a + 2 + 1 / 2 = a + 1 / 2 + (2 : ℕ) by push_cast; ring,
    cpow_add (a + 1 / 2) 1 hz, cpow_add (a + 1 / 2) (2 : ℕ) hz, cpow_one, cpow_natCast]
  linear_combination -(cexp (z ^ 2 / 4) * z ^ (a + 1 / 2)) * hU -
    (a + 3 / 2) * cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU (a + 2) z *
      inv_mul_cancel₀ (pow_ne_zero 2 hz)

/-- The first `N + 1` terms of DLMF 12.9.1 obey the normalized recurrence, with only
`N` terms at `a + 2` because that sum is multiplied by `z⁻²`. -/
theorem parabolicCylinderU_sum_recurrence (a z : ℂ) (N : ℕ) :
    (∑ s ∈ Finset.range (N + 1), (z ^ (2 * s))⁻¹ •
      ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s))) =
    (∑ s ∈ Finset.range (N + 1), (z ^ (2 * s))⁻¹ •
      ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + (a + 1)) / (s ! * 2 ^ s))) +
    (a + 3 / 2) * (z ^ 2)⁻¹ * ∑ s ∈ Finset.range N, (z ^ (2 * s))⁻¹ •
      ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + (a + 2)) / (s ! * 2 ^ s)) := by
  have hc (s : ℕ) := parabolicCylinderU_coeff_succ (1 / 2 + (a + 1)) s
  rw [show 1 / 2 + (a + 1) - 1 = 1 / 2 + a by ring,
    show 1 / 2 + (a + 1) + 1 = 1 / 2 + (a + 2) by ring] at hc
  rw [Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N, Finset.mul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc, smul_eq_mul, smul_eq_mul, smul_eq_mul, show 2 * (s + 1) = 2 + 2 * s by ring,
      pow_add, mul_inv]
    ring
  · simp

/-- Downward step in the parameter: the expansions at `a + 1` and `a + 2` give the one at `a`. -/
private theorem hasAsymptoticExpansion_parabolicCylinderU_of_add_one {S : Set ℂ} {a : ℂ}
    (h : ∀ b ∈ ({a + 1, a + 2} : Set ℂ), HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 S)
      (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + b) / (s ! * 2 ^ s))
      fun z => cexp (z ^ 2 / 4) * z ^ (b + 1 / 2) * parabolicCylinderU b z) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 S) (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s))
      fun z => cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z := by
  have h₁ := h (a + 1) (by simp)
  have h₂ := h (a + 2) (by simp)
  have h0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 S, z ≠ 0 := mem_inf_of_left (eventually_ne_cobounded 0)
  have hinv : (fun z : ℂ => (z ^ 2)⁻¹) =O[cobounded ℂ ⊓ 𝓟 S] fun _ => (1 : ℂ) :=
    (((tendsto_inv₀_cobounded (α := ℂ)).comp (tendsto_pow_cobounded_cobounded two_ne_zero)
      ).mono_left inf_le_left).isBigO_one ℂ
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  cases N with
  | zero =>
    refine ((h₁.isBigO 0).add (((hinv.const_mul_left (a + 3 / 2)).mul
      (h₂.isBigO 0)).congr_right fun z => one_mul _)).congr' ?_ .rfl
    filter_upwards [h0] with z hz
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [parabolicCylinderU_normalized_recurrence a hz]
  | succ N =>
    refine ((h₁.isBigO (N + 1)).add ((((isBigO_refl (fun z : ℂ => (z ^ 2)⁻¹) _).const_mul_left
      (a + 3 / 2)).mul (h₂.isBigO N)).congr_right fun z => ?_)).congr' ?_ .rfl
    · rw [← mul_inv, ← pow_add, show 2 + 2 * N = 2 * (N + 1) by ring]
    · filter_upwards [h0] with z hz
      rw [parabolicCylinderU_normalized_recurrence a hz, mul_sub, sub_add_sub_comm]
      congr 1
      exact (parabolicCylinderU_sum_recurrence a z N).symm

/-- **The expansion of `U` for large argument** (DLMF 12.9.1): for every complex `a` and every
`δ > 0`, as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`e^{z²/4} z^{a+½} U(a, z) ∼ ∑ (−1)^s (½ + a)_{2s} / (s! 2^s) z^{−2s}`, with the principal
power. -/
theorem hasAsymptoticExpansion_parabolicCylinderU (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ})
      (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s))
      fun z => cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  rcases lt_or_ge (-1 / 2) a.re with ha | ha
  · -- the two rays `θ = ±(π/4 - ε/2)` cover the sector
    set ε := min δ (π / 2)
    have hε : 0 < ε := lt_min hδ (by positivity)
    have hεδ : ε ≤ δ := min_le_left _ _
    have hεπ : ε ≤ π / 2 := min_le_right _ _
    have hθ : |π / 4 - ε / 2| < π / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h₁ := hasAsymptoticExpansion_parabolicCylinderU_ray ha hθ (half_pos hε)
    have h₂ := hasAsymptoticExpansion_parabolicCylinderU_ray ha
      (θ := -(π / 4 - ε / 2)) (by rwa [abs_neg]) (half_pos hε)
    have hcover : cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ 3 * π / 4 - δ} ≤
        cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z + (π / 4 - ε / 2)| ≤ π / 2 - ε / 2} ⊔
          cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z + -(π / 4 - ε / 2)| ≤ π / 2 - ε / 2} := by
      rw [← inf_sup_left, sup_principal]
      refine inf_le_inf_left _ (principal_mono.2 fun z (hz : |arg z| ≤ 3 * π / 4 - δ) => ?_)
      have := abs_le.1 hz
      rcases le_total (arg z) 0 with h | h
      · left
        rw [mem_ofPred_eq, abs_le]
        constructor <;> linarith
      · right
        rw [mem_ofPred_eq, abs_le]
        constructor <;> linarith
    exact .of_isBigO fun N => ((h₁.isBigO N).sup (h₂.isBigO N)).mono hcover
  · have hn1 : 1 ≤ n := by
      by_contra h0
      rw [show n = 0 by omega, Nat.cast_zero] at hn
      linarith
    refine hasAsymptoticExpansion_parabolicCylinderU_of_add_one fun b hb => ?_
    refine ih (n - 1) (by omega) b ?_
    rw [Nat.cast_sub hn1, Nat.cast_one]
    rcases hb with rfl | rfl <;> simp <;> linarith

/-- The remainder form of an expansion in `z^{−2s}` with coefficients `c s / (s! 2^s)`. -/
private theorem isBigO_sub_sum_of_hasAsymptoticExpansion {l : Filter ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : HasAsymptoticExpansion l (fun s z => (z ^ (2 * s))⁻¹) (fun s => c s / (s ! * 2 ^ s)) f)
    (N : ℕ) :
    (fun z => f z - ∑ s ∈ Finset.range N, c s / (s ! * (2 * z ^ 2) ^ s))
      =O[l] fun z => ‖z‖ ^ (-(2 * N : ℝ)) := by
  refine ((h.isBigO N).congr_left fun z => ?_).norm_right.congr_right fun z => ?_
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_mul, mul_pow, pow_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [norm_inv, norm_pow, Real.rpow_neg (norm_nonneg z), ← Real.rpow_natCast]
    push_cast
    rfl

/-- **The expansion of `U` for large argument, with its remainder** (DLMF 12.9.1): for every
complex `a`, every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`e^{z²/4} z^{a+½} U(a, z) − ∑_{s<N} (−1)^s (½ + a)_{2s} / (s! (2z²)^s) = O(|z|^{−2N})`. -/
theorem isBigO_parabolicCylinderU_sub_sum (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z -
        ∑ s ∈ Finset.range N,
          (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * z ^ 2) ^ s))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) :=
  isBigO_sub_sum_of_hasAsymptoticExpansion (hasAsymptoticExpansion_parabolicCylinderU a hδ) N

/-! ### The expansion of `V` -/

/-- The connection formula DLMF 12.2.20 for the functions that are expanded: `V` at `z` is `U` at
`iz` with parameter `−a`, up to a multiple of `e^{−z²/2}`. -/
private theorem parabolicCylinderV_normalized_eq (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 4) :
    √(π / 2) * cexp (-z ^ 2 / 4) * z ^ (-a + 1 / 2) * parabolicCylinderV a z =
      -(√(π / 2) * I / Gamma (1 / 2 - a)) * (z ^ (-(2 * a)) * cexp (-z ^ 2 / 2)) *
          (cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z) +
        cexp ((I * z) ^ 2 / 4) * (I * z) ^ (-a + 1 / 2) * parabolicCylinderU (-a) (I * z) := by
  have harg' := abs_le.1 harg
  have hsqrt : (√(π / 2) : ℂ) * √(2 / π) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp,
      Real.sqrt_one, ofReal_one]
  have hI : (I * z) ^ (-a + 1 / 2) = cexp (-(I * π * (a / 2 - 1 / 4))) * z ^ (-a + 1 / 2) := by
    rw [mul_cpow (by rw [arg_I]; constructor <;> linarith [Real.pi_pos]), I_cpow]
    congr 2
    ring
  have hE : cexp (-z ^ 2 / 2) * cexp (z ^ 2 / 4) = cexp (-z ^ 2 / 4) := by
    rw [← Complex.exp_add]
    ring_nf
  have hP : z ^ (-(2 * a)) * z ^ (a + 1 / 2) = z ^ (-a + 1 / 2) := by
    rw [← cpow_add _ _ hz]
    ring_nf
  rw [parabolicCylinderV_eq_add_rotation a z 1 (.inl rfl), hI, mul_pow, I_sq, ← hE, ← hP]
  simp only [one_mul, neg_mul]
  rw [show -z ^ 2 / 4 = -z ^ 2 / 2 + z ^ 2 / 4 by ring, Complex.exp_add]
  linear_combination cexp (-z ^ 2 / 2) * cexp (z ^ 2 / 4) * z ^ (-(2 * a)) * z ^ (a + 1 / 2) *
    cexp (-(I * π * (a / 2 - 1 / 4))) * parabolicCylinderU (-a) (I * z) * hsqrt

/-- **The expansion of `V` for large argument** (DLMF 12.9.2): for every complex `a` and every
`δ > 0`, as `z → ∞` in `|arg z| ≤ π/4 − δ`,
`√(π/2) e^{−z²/4} z^{−a+½} V(a, z) ∼ ∑ (½ − a)_{2s} / (s! 2^s) z^{−2s}`, with the principal
power. -/
theorem hasAsymptoticExpansion_parabolicCylinderV (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 4 - δ})
      (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s))
      fun z => √(π / 2) * cexp (-z ^ 2 / 4) * z ^ (-a + 1 / 2) * parabolicCylinderV a z := by
  have hsub : {z : ℂ | |arg z| ≤ π / 4 - δ} ⊆ {z | |arg z| ≤ 3 * π / 4 - δ} := fun z hz => by
    rw [mem_ofPred_eq] at hz ⊢
    linarith [Real.pi_pos]
  -- the term in `U(a, z)` is exponentially small
  have hsmall : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 4 - δ})
      (fun s z => (z ^ (2 * s))⁻¹) 0
      fun z => -(√(π / 2) * I / Gamma (1 / 2 - a)) * (z ^ (-(2 * a)) * cexp (-z ^ 2 / 2)) *
        (cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z) := by
    refine hasAsymptoticExpansion_zero_iff.2 fun N => ?_
    have hU := ((hasAsymptoticExpansion_parabolicCylinderU a hδ).isBigO 0).mono
      (inf_le_inf_left (cobounded ℂ) (principal_mono.2 hsub))
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero, inv_one] at hU
    refine (((isBigO_cpow_mul_cexp_neg_sq (-(2 * a)) hδ (-((2 * N : ℕ) : ℝ))).const_mul_left
      _).norm_right.mul hU.norm_right).trans (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
    rw [norm_one, mul_one, one_mul, norm_norm, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast,
      norm_inv, norm_inv, norm_pow, norm_pow, norm_norm]
  -- the term in `U(-a, iz)` carries the expansion
  have hrot : Tendsto (fun z : ℂ => I * z) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 4 - δ})
      (cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ 3 * π / 4 - δ}) :=
    tendsto_const_mul_cobounded_sector I_ne_zero fun z (hz : |arg z| ≤ π / 4 - δ) hz0 => by
      have hz' := abs_le.1 hz
      rw [arg_I_mul hz0 (by linarith [Real.pi_pos])]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmain := ((hasAsymptoticExpansion_parabolicCylinderU (-a) hδ).comp_tendsto hrot).smul_scale
    (ψ := fun s z => (z ^ (2 * s))⁻¹) (κ := fun s => (-1) ^ s) fun s =>
      Eventually.of_forall fun z => by
        simp only [mul_pow, pow_mul, I_sq, mul_inv, ← inv_pow, inv_neg_one]
  refine ((hsmall.add hmain).congr_coeff fun s => ?_).congr' ?_
  · simp only [Pi.add_apply, Pi.zero_apply, zero_add, smul_eq_mul, ← sub_eq_add_neg]
    rw [mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π / 4 - δ)
    exact (parabolicCylinderV_normalized_eq a hz0 (hz.trans (by linarith))).symm

/-- **The expansion of `V` for large argument, with its remainder** (DLMF 12.9.2): for every
complex `a`, every `δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π/4 − δ`,
`√(π/2) e^{−z²/4} z^{−a+½} V(a, z) − ∑_{s<N} (½ − a)_{2s} / (s! (2z²)^s) = O(|z|^{−2N})`. -/
theorem isBigO_parabolicCylinderV_sub_sum (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => √(π / 2) * cexp (-z ^ 2 / 4) * z ^ (-a + 1 / 2) * parabolicCylinderV a z -
        ∑ s ∈ Finset.range N,
          (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * z ^ 2) ^ s))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) :=
  isBigO_sub_sum_of_hasAsymptoticExpansion (hasAsymptoticExpansion_parabolicCylinderV a hδ) N

end TauCeti
