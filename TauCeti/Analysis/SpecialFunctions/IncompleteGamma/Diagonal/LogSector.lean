/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Expansion
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral

/-!
# `Γ(z, z)` for large complex `z`

The upper incomplete Gamma function with both arguments equal has the expansion DLMF 8.11.12,
`z^{1 - z} e^z Γ(z, z) = √(π/2) z^{1/2} - 1/3 + √(2π)/24 z^{-1/2} - 4/135 z⁻¹ + √(2π)/576 z^{-3/2} +
8/2835 z⁻² + O(z^{-5/2})`,
as `z → ∞` in every sector `|ph z| ≤ 2π - δ`. This sector is wider than the slit plane, so the
expansion is stated for `Complex.upperIncompleteGammaLog`, at `z = e^w` with `ph z = Im w`. This
file proves it, and deduces the version for the principal function `Complex.upperIncompleteGamma`.
The real case, for `a → +∞`, is in
`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Diagonal.Basic`.

For `|ph z| < 3π/2` the integral of `Γ(z, z)` along the ray `arg s = -(2/3) ph z` has the integrand
`e^{-z (s - log (1 + s))} / (1 + s)`. On this ray the real part of `z (s - log (1 + s))` is at least
a positive multiple of `|z| r² / (1 + r)`, `r = |s|`. The coordinate `v` with
`v² / 2 = s - log (1 + s)` turns the expansion of the integrand at `s = 0` into six moments, each of
them a value of the Gamma function, and a remainder bounded on the whole ray. The rest of the sector
is reached from the continuation formula DLMF 8.2.9: a turn around the origin adds a multiple of
`Γ(z)`, and Stirling's formula shows that the added term has the effect of the substitution
`z^{1/2} ↦ -z^{1/2}` in the expansion.

## Main results

* `Complex.isBigO_exp_mul_upperIncompleteGammaLog_diag_sub`: DLMF 8.11.12 in
  `|ph z| ≤ 2π - δ`;
* `Complex.isBigO_cpow_mul_exp_mul_upperIncompleteGamma_diag_sub`: the expansion of the principal
  function `Γ(z, z)` as `z → ∞` in the slit plane, up to the cut.

## References

* NIST Digital Library of Mathematical Functions, §8.11(v), Eq. 8.11.12,
  <https://dlmf.nist.gov/8.11.v>, and §8.2(ii), Eq. 8.2.9, <https://dlmf.nist.gov/8.2.ii>.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### The quadratic coordinate at the saddle point -/

/-- `v / s`, for the coordinate `v` with `v² / 2 = s - log (1 + s)` and `v ∼ s` at `s = 0`. -/
private def diagRoot (s : ℂ) : ℂ := (2 * (s - log (1 + s)) / s ^ 2) ^ (1 / 2 : ℂ)

/-- The Taylor polynomial of degree `5` of `v / s` as a function of `v`. -/
private def diagPoly (v : ℂ) : ℂ :=
  1 - 1 / 3 * v + 1 / 12 * v ^ 2 - 2 / 135 * v ^ 3 + 1 / 864 * v ^ 4 + 1 / 2835 * v ^ 5

/-- The Taylor polynomial of degree `5` of `v / s` as a function of `s`. -/
private def diagRootTaylor (s : ℂ) : ℂ :=
  1 - 1 / 3 * s + 7 / 36 * s ^ 2 - 73 / 540 * s ^ 3 + 1331 / 12960 * s ^ 4 - 22409 / 272160 * s ^ 5

/-- The quotient polynomial `(diagRootTaylor s - diagPoly (s * diagRootTaylor s)) / s ^ 6`. -/
private def diagRest (s : ℂ) : ℂ :=
  -(46693 / 680400) + 9181 / 255150 * s - 2012861 / 97977600 * s ^ 2 + 239347 / 19683000 * s ^ 3 -
    397487257 / 54867456000 * s ^ 4 + 347389817 / 82301184000 * s ^ 5 -
    594354609671 / 266655836160000 * s ^ 6 + 57140426401 / 66663959040000 * s ^ 7 -
    437625538163 / 1599935016960000 * s ^ 8 + 1275044451151 / 25198976517120000 * s ^ 9 +
    1930404351017 / 80636724854784000 * s ^ 10 - 1172506913743 / 25198976517120000 * s ^ 11 +
    4064263045535227 / 87087662843166720000 * s ^ 12 -
    178240462127681 / 4838203491287040000 * s ^ 13 +
    33557111856610642807 / 1463072735765200896000000 * s ^ 14 -
    2769589762622926447 / 219460910364780134400000 * s ^ 15 +
    1774186878449619973 / 263353092437736161280000 * s ^ 16 -
    2254693670776878211 / 658382731094340403200000 * s ^ 17 +
    38363498933588732339 / 23701778319396254515200000 * s ^ 18 -
    572607251486656009777 / 829562241178868908032000000 * s ^ 19 +
    388368507829855510319 / 1493212034121964034457600000 * s ^ 20 -
    30825850470205973249 / 319974007311849435955200000 * s ^ 21 +
    14212026027432878053 / 447963610236589210337280000 * s ^ 22 -
    335635555804415683091 / 40316724921293028930355200000 * s ^ 23 +
    5650831833224005291049 / 4233256116735768037687296000000 * s ^ 24

private theorem diagRootTaylor_sub_diagPoly (s : ℂ) :
    diagRootTaylor s - diagPoly (s * diagRootTaylor s) = s ^ 6 * diagRest s := by
  simp only [diagRootTaylor, diagPoly, diagRest]
  ring

private theorem diagRoot_sq (s : ℂ) : diagRoot s ^ 2 = 2 * (s - log (1 + s)) / s ^ 2 := by
  rw [diagRoot, one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]

private theorem isBigO_two_mul_sub_log_div_sub :
    (fun s : ℂ => 2 * (s - log (1 + s)) / s ^ 2 - diagRootTaylor s ^ 2)
      =O[𝓝[≠] 0] fun s => s ^ 6 := by
  have hlog : (fun s : ℂ => log (1 + s) - logTaylor 8 s) =O[𝓝[≠] 0] fun s => s ^ 8 := by
    refine .of_bound 1 ?_
    have hsmall : ∀ᶠ s : ℂ in 𝓝[≠] 0, ‖s‖ < 1 / 2 :=
      ((eventually_norm_sub_lt 0 one_half_pos).filter_mono nhdsWithin_le_nhds).mono
        fun s hs => by rwa [sub_zero] at hs
    filter_upwards [hsmall] with s hs
    refine (norm_log_sub_logTaylor_le 7 (hs.trans one_half_lt_one)).trans ?_
    rw [norm_pow, one_mul, mul_div_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    have : (1 - ‖s‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    push_cast
    linarith
  have hpoly : (fun s : ℂ => s ^ 6 * (-(307829 / 2721600) + 8717 / 145800 * s -
      4286071 / 130636800 * s ^ 2 + 29826379 / 1763596800 * s ^ 3 -
      502163281 / 74071065600 * s ^ 4)) =O[𝓝[≠] 0] fun s => s ^ 6 := by
    refine ((isBigO_refl (fun s : ℂ => s ^ 6) _).mul (((by fun_prop : Continuous fun s : ℂ =>
      -(307829 / 2721600) + 8717 / 145800 * s - 4286071 / 130636800 * s ^ 2 +
      29826379 / 1763596800 * s ^ 3 - 502163281 / 74071065600 * s ^ 4).tendsto 0).mono_left
      nhdsWithin_le_nhds |>.isBigO_one ℂ)).congr_right fun s => mul_one _
  have hdiv := (((isBigO_refl (fun s : ℂ => (s ^ 2)⁻¹) (𝓝[≠] 0)).mul hlog).const_mul_left
    (-2)).congr' .rfl (g₂ := fun s => s ^ 6) (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      field_simp)
  refine (hdiv.add hpoly).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  simp only [logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, diagRootTaylor]
  field_simp
  push_cast
  ring

private theorem tendsto_diagRoot : Tendsto diagRoot (𝓝[≠] 0) (𝓝 1) := by
  have h6 : Tendsto (fun s : ℂ => s ^ 6) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun s : ℂ => s ^ 6).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hT : Tendsto (fun s : ℂ => diagRootTaylor s ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    unfold diagRootTaylor
    exact ((by fun_prop : Continuous _).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have h := (isBigO_two_mul_sub_log_div_sub.trans_tendsto h6).add hT
  simp only [sub_add_cancel, zero_add] at h
  unfold diagRoot
  simpa only [one_cpow] using h.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) one_mem_slitPlane

/-- `v / s` agrees with its Taylor polynomial in `v` up to `O(s⁶)`. -/
private theorem isBigO_diagRoot_sub_diagPoly :
    (fun s => diagRoot s - diagPoly (s * diagRoot s)) =O[𝓝[≠] 0] fun s => s ^ 6 := by
  have hTc : Continuous diagRootTaylor := by unfold diagRootTaylor; fun_prop
  have hT : Tendsto diagRootTaylor (𝓝[≠] 0) (𝓝 1) :=
    (hTc.tendsto' 0 1 (by simp [diagRootTaylor])).mono_left nhdsWithin_le_nhds
  -- the square root of the previous estimate
  have h1 : (fun s => diagRoot s - diagRootTaylor s) =O[𝓝[≠] 0] fun s => s ^ 6 := by
    have hsum := tendsto_diagRoot.add hT
    have hinv := (hsum.inv₀ (by norm_num)).isBigO_one ℂ
    refine (isBigO_two_mul_sub_log_div_sub.mul hinv).congr' ?_ (.of_forall fun s => mul_one _)
    filter_upwards [hsum.eventually_ne (by norm_num : (1 + 1 : ℂ) ≠ 0)] with s hs
    rw [← diagRoot_sq]
    field_simp
    ring
  -- `diagPoly` is Lipschitz near `0`
  have hs0 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : (fun s => diagPoly (s * diagRoot s) - diagPoly (s * diagRootTaylor s))
      =O[𝓝[≠] 0] fun s => s ^ 6 := by
    have hd : HasStrictDerivAt diagPoly (deriv diagPoly 0) 0 :=
      ContDiff.hasStrictDerivAt (n := 1) (by unfold diagPoly; fun_prop) one_ne_zero
    have ht := (hs0.mul tendsto_diagRoot).prodMk_nhds (hs0.mul hT)
    simp only [zero_mul] at ht
    refine (hd.hasStrictFDerivAt.isBigO_sub.comp_tendsto ht).trans ?_
    refine (((hs0.isBigO_one ℂ).mul h1).congr (fun s => ?_) fun s => one_mul _)
    simp [mul_sub]
  have h3 : (fun s => diagRootTaylor s - diagPoly (s * diagRootTaylor s))
      =O[𝓝[≠] 0] fun s => s ^ 6 :=
    ((isBigO_refl (fun s : ℂ => s ^ 6) _).mul (((by unfold diagRest; fun_prop :
      Continuous diagRest).tendsto 0).mono_left nhdsWithin_le_nhds |>.isBigO_one ℂ)).congr
      (fun s => (diagRootTaylor_sub_diagPoly s).symm) fun s => mul_one _
  exact ((h1.sub h2).add h3).congr_left fun s => by ring

/-! ### The rotated ray -/

/-- `e^{iβ} + r e^{-iβ}`, which is `1 + s` up to a phase at `s = r e^{-2iβ}`. -/
private def diagDen (β r : ℝ) : ℂ := cexp (β * I) + r * cexp (-(β * I))

/-- The phase `e^{3iβ} (s - log (1 + s))` along the ray `s = r e^{-2iβ}`. -/
private def diagRay (β r : ℝ) : ℂ :=
  cexp (3 * β * I) * (r * cexp ((-2 * β : ℝ) * I) - log (1 + r * cexp ((-2 * β : ℝ) * I)))

private theorem one_add_eq_exp_mul_diagDen (β r : ℝ) :
    1 + r * cexp ((-2 * β : ℝ) * I) = cexp (-(β * I)) * diagDen β r := by
  rw [diagDen, mul_add, ← exp_add, mul_left_comm, ← exp_add]
  push_cast
  ring_nf
  simp [add_comm]

private theorem norm_diagDen_eq (β r : ℝ) :
    ‖diagDen β r‖ = ‖1 + r * cexp ((-2 * β : ℝ) * I)‖ := by
  rw [one_add_eq_exp_mul_diagDen, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]

private theorem mul_cos_le_norm_diagDen (β r : ℝ) :
    (1 + r) * Real.cos β ≤ ‖diagDen β r‖ := by
  have h := one_add_mul_cos_div_two_le_norm_one_add_ofReal_mul_exp_mul_I (-2 * β) r
  rwa [show -2 * β / 2 = -β by ring, Real.cos_neg, ← norm_diagDen_eq] at h

private theorem norm_diagDen_le {β r : ℝ} (hr : 0 ≤ r) : ‖diagDen β r‖ ≤ 1 + r := by
  rw [norm_diagDen_eq]
  simpa [abs_of_nonneg hr] using norm_one_add_ofReal_mul_exp_mul_I_le (-2 * β) r

private theorem re_diagDen (β r : ℝ) : (diagDen β r).re = (1 + r) * Real.cos β := by
  rw [diagDen, ← neg_mul, ← ofReal_neg, add_re, re_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_re, Real.cos_neg]
  ring

variable {β : ℝ}

private theorem diagDen_ne_zero (hβ : 0 < Real.cos β) {r : ℝ} (hr : 0 ≤ r) : diagDen β r ≠ 0 :=
  norm_pos_iff.1 ((mul_pos (by linarith) hβ).trans_le (mul_cos_le_norm_diagDen β r))

private theorem hasDerivAt_diagRay (hβ : |β| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (diagRay β) (r / diagDen β r) r := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  have hslit : 1 + r * cexp ((-2 * β : ℝ) * I) ∈ slitPlane :=
    one_add_ofReal_mul_exp_mul_I_mem_slitPlane (by rw [abs_mul]; norm_num; linarith) hr
  have hs : HasDerivAt (fun r : ℝ => (r : ℂ) * cexp ((-2 * β : ℝ) * I))
      (cexp ((-2 * β : ℝ) * I)) r := by
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const (cexp ((-2 * β : ℝ) * I))
  refine ((hs.sub (HasDerivAt.clog_real (hs.const_add 1) hslit)).const_mul
    (cexp (3 * β * I))).congr_deriv ?_
  have h0 := diagDen_ne_zero hcos hr
  have he := exp_ne_zero (-(β * I))
  have hD : cexp (-(β * I)) * diagDen β r - r * cexp ((-2 * β : ℝ) * I) = 1 := by
    rw [← one_add_eq_exp_mul_diagDen, add_sub_cancel_right]
  have hphase : cexp (3 * β * I) * cexp ((-2 * β : ℝ) * I) * cexp ((-2 * β : ℝ) * I) =
      cexp (-(β * I)) := by
    rw [← exp_add, ← exp_add]
    push_cast
    ring_nf
  rw [one_add_eq_exp_mul_diagDen]
  generalize cexp ((-2 * β : ℝ) * I) = u at hD hphase ⊢
  field_simp
  linear_combination cexp (3 * β * I) * u * hD + r * hphase

/-! ### Bounds along the ray -/

/-- The decay rate `r² / (2 (1 + r))` of the phase along the ray. -/
private def diagDecay (r : ℝ) : ℝ := r ^ 2 / (2 * (1 + r))

private theorem norm_div_diagDen_le (hβ : 0 < Real.cos β) {r : ℝ} (hr : 0 ≤ r) :
    ‖r / diagDen β r‖ ≤ r / Real.cos β := by
  have h : Real.cos β ≤ ‖diagDen β r‖ :=
    le_trans (by nlinarith) (mul_cos_le_norm_diagDen β r)
  rw [norm_div, norm_real, Real.norm_of_nonneg hr]
  gcongr

private theorem mul_div_le_re_div_diagDen (hβ : 0 < Real.cos β) {r : ℝ} (hr : 0 ≤ r) :
    Real.cos β * (r / (1 + r)) ≤ (r / diagDen β r).re := by
  have hD := norm_pos_iff.2 (diagDen_ne_zero hβ hr)
  have hre : (r / diagDen β r).re = r * ((1 + r) * Real.cos β) / ‖diagDen β r‖ ^ 2 := by
    rw [div_eq_mul_inv, re_ofReal_mul, inv_re, re_diagDen, normSq_eq_norm_sq, mul_div_assoc']
  rw [hre]
  calc Real.cos β * (r / (1 + r)) = r * ((1 + r) * Real.cos β) / (1 + r) ^ 2 := by field_simp
    _ ≤ _ := by gcongr; exact norm_diagDen_le hr

private theorem diagRay_zero : diagRay β 0 = 0 := by simp [diagRay]

private theorem norm_diagRay_le (hβ : |β| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    ‖diagRay β r‖ ≤ r ^ 2 / (2 * Real.cos β) := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
    (B := fun x => x ^ 2 / (2 * Real.cos β)) (B' := fun x => x / Real.cos β)
    (fun x hx => (hasDerivAt_diagRay hβ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_diagRay hβ hx.1).hasDerivWithinAt) (by simp [diagRay_zero])
    (fun x => ?_) (fun x hx => norm_div_diagDen_le hcos hx.1) (right_mem_Icc.2 hr)
  refine ((hasDerivAt_pow 2 x).div_const (2 * Real.cos β)).congr_deriv ?_
  field_simp
  norm_num

private theorem mul_diagDecay_le_re_diagRay (hβ : |β| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    Real.cos β * diagDecay r ≤ (diagRay β r).re := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  have hre {x : ℝ} (hx : 0 ≤ x) := reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_diagRay hβ hx)
  have hdec {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (fun x => Real.cos β * diagDecay x)
      (Real.cos β * ((x ^ 2 + 2 * x) / (2 * (1 + x) ^ 2))) x := by
    have h1 : 2 * (1 + x) ≠ 0 := by positivity
    refine (((hasDerivAt_pow 2 x).div (((hasDerivAt_id x).const_add 1).const_mul 2)
      h1).const_mul _).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := r)
    (fun x hx => (hdec hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hdec hx.1).hasDerivWithinAt) (by simp [diagRay_zero, diagDecay])
    (fun x hx => (hre hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hre hx.1).hasDerivWithinAt) (fun x hx => ?_) (right_mem_Icc.2 hr)
  refine le_trans ?_ (mul_div_le_re_div_diagDen hcos hx.1)
  have hx0 := hx.1
  gcongr Real.cos β * ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx0 (sq_nonneg (1 + x)), mul_nonneg (sq_nonneg x) hx0]

private theorem sub_one_div_two_le_diagDecay {r : ℝ} (hr : 0 ≤ r) : (r - 1) / 2 ≤ diagDecay r := by
  rw [diagDecay, div_le_div_iff₀ two_pos (by linarith)]
  nlinarith

private theorem diagDecay_pos {r : ℝ} (hr : 0 < r) : 0 < diagDecay r := by
  unfold diagDecay; positivity

private theorem re_diagRay_pos (hβ : |β| < π / 2) {r : ℝ} (hr : 0 < r) : 0 < (diagRay β r).re :=
  (mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)) (diagDecay_pos hr)).trans_le
    (mul_diagDecay_le_re_diagRay hβ hr.le)

/-- The square root of the phase along the ray, a multiple of the coordinate `v`. -/
private def diagSqrt (β r : ℝ) : ℂ := diagRay β r ^ (1 / 2 : ℂ)

private theorem norm_diagSqrt_sq (β r : ℝ) : ‖diagSqrt β r‖ ^ 2 = ‖diagRay β r‖ := by
  rw [← norm_pow, diagSqrt, one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]

private theorem norm_diagSqrt_le (hβ : |β| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    ‖diagSqrt β r‖ ≤ r / Real.cos β := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_diagSqrt_sq, div_pow]
  refine (norm_diagRay_le hβ hr).trans ?_
  gcongr
  nlinarith [Real.cos_le_one β]

private theorem le_norm_diagSqrt_sq (hβ : |β| < π / 2) {r : ℝ} (hr : 0 ≤ r) :
    Real.cos β * diagDecay r ≤ ‖diagSqrt β r‖ ^ 2 :=
  norm_diagSqrt_sq β r ▸ (mul_diagDecay_le_re_diagRay hβ hr).trans (re_le_norm _)

private theorem diagSqrt_ne_zero (hβ : |β| < π / 2) {r : ℝ} (hr : 0 < r) : diagSqrt β r ≠ 0 :=
  fun h => by
    have := le_norm_diagSqrt_sq hβ hr.le
    rw [h, norm_zero, zero_pow two_ne_zero] at this
    exact this.not_gt (mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)) (diagDecay_pos hr))

private theorem norm_inv_diagSqrt_le (hβ : |β| < π / 2) {r : ℝ} (hr : 0 < r) :
    r * ‖diagSqrt β r‖⁻¹ ≤ 2 * (1 + r) / Real.cos β := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  have hy := norm_pos_iff.2 (diagSqrt_ne_zero hβ hr)
  rw [← div_eq_mul_inv, div_le_div_iff₀ hy hcos]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h := le_norm_diagSqrt_sq hβ hr.le
  have h2 : Real.cos β * r ^ 2 = 2 * (1 + r) * (Real.cos β * diagDecay r) := by
    unfold diagDecay; field_simp
  calc (r * Real.cos β) ^ 2 = Real.cos β * (Real.cos β * r ^ 2) := by ring
    _ ≤ 1 * (Real.cos β * r ^ 2) := by gcongr; exact Real.cos_le_one β
    _ = 2 * (1 + r) * (Real.cos β * diagDecay r) := by rw [one_mul, h2]
    _ ≤ (2 * (1 + r)) ^ 2 * ‖diagSqrt β r‖ ^ 2 := by
      have h0 : 0 ≤ Real.cos β * diagDecay r := (mul_pos hcos (diagDecay_pos hr)).le
      gcongr
      exact le_self_pow₀ (by linarith) two_ne_zero
    _ = _ := by ring

private theorem norm_exp_neg_mul_diagRay_le (hβ : |β| < π / 2) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) :
    ‖cexp (-(R * diagRay β r))‖ ≤ Real.exp (-(R * Real.cos β * diagDecay r)) := by
  rw [norm_exp, neg_re, re_ofReal_mul, mul_assoc]
  gcongr
  exact mul_diagDecay_le_re_diagRay hβ hr

/-! ### The decay integrals -/

private theorem integrableOn_pow_mul_exp_neg_diagDecay {c : ℝ} (hc : 0 < c) (n m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * (1 + r) ^ m * Real.exp (-(c * diagDecay r))) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (b := c / 4) (by positivity) ?_ ?_
  · unfold diagDecay
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rexp (ContinuousOn.neg
      (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_))))
    have : (0 : ℝ) ≤ r := hr
    positivity
  · have h := (isLittleO_pow_exp_pos_mul_atTop (k := n + m)
      (by positivity : 0 < c / 4)).isBigO.mul
        (isBigO_refl (fun r : ℝ => Real.exp (-(c / 2 * r))) atTop)
    refine IsBigO.trans ?_ (h.congr_right fun r => ?_) (g := fun r : ℝ =>
      r ^ (n + m) * Real.exp (-(c / 2 * r)))
    · refine .of_bound (2 ^ m * Real.exp (c / 2)) ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hdec := sub_one_div_two_le_diagDecay (by linarith : 0 ≤ r)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc r ^ n * (1 + r) ^ m * Real.exp (-(c * diagDecay r))
          ≤ r ^ n * (2 * r) ^ m * Real.exp (c / 2 + -(c / 2 * r)) := by
            gcongr
            · linarith
            · nlinarith
        _ = _ := by rw [Real.exp_add, mul_pow]; ring
    · rw [← Real.exp_add]; ring_nf

/-- The decay integral with its large parameter scaled out. -/
private theorem integral_pow_mul_exp_neg_diagDecay_le {c : ℝ} (hc : 1 ≤ c) (n m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * (1 + r) ^ m * Real.exp (-(c * diagDecay r)) ≤
      (√c)⁻¹ ^ (n + 1) *
        ∫ r in Ioi (0 : ℝ), r ^ n * (1 + r) ^ m * Real.exp (-(1 * diagDecay r)) := by
  have hc0 : 0 < c := by linarith
  set μ : ℝ := (√c)⁻¹
  have hμ : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hc)
  have hcμ : c * μ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hc0.le, mul_inv_cancel₀ hc0.ne']
  have hsub := integral_comp_mul_left_Ioi
    (fun r : ℝ => r ^ n * (1 + r) ^ m * Real.exp (-(c * diagDecay r))) 0 hμ
  rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hsub
  rw [← hsub, pow_succ', mul_assoc, ← integral_const_mul (μ ^ n)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_
    ((integrableOn_pow_mul_exp_neg_diagDecay one_pos n m).const_mul _) measurableSet_Ioi
    fun r (hr : 0 < r) => ?_) hμ.le
  · exact (integrableOn_Ioi_comp_mul_left_iff _ 0 hμ).2
      (by simpa using integrableOn_pow_mul_exp_neg_diagDecay hc0 n m)
  · have hμr : μ * r ≤ r := mul_le_of_le_one_left hr.le hμ1
    have hdec : 1 * diagDecay r ≤ c * diagDecay (μ * r) := by
      have h : c * diagDecay (μ * r) = c * μ ^ 2 * r ^ 2 / (2 * (1 + μ * r)) := by
        unfold diagDecay; ring
      rw [h, hcμ, diagDecay, ← mul_div_assoc]
      gcongr
    calc (μ * r) ^ n * (1 + μ * r) ^ m * Real.exp (-(c * diagDecay (μ * r)))
        ≤ (μ * r) ^ n * (1 + r) ^ m * Real.exp (-(1 * diagDecay r)) := by gcongr
      _ = _ := by rw [mul_pow]; ring

/-! ### The moments of the phase -/

/-- The integrand `y^k (Φ' / y) e^{-RΦ}` of the `k`-th moment, for the phase `Φ` along the ray and
its square root `y`. -/
private def diagMomentKernel (β R : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  diagSqrt β r ^ k * (r / diagDen β r / diagSqrt β r) * cexp (-(R * diagRay β r))

private theorem norm_div_diagDen_div_diagSqrt_le (hβ : |β| < π / 2) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) / diagDen β r / diagSqrt β r‖ ≤ 2 * (1 + r) / Real.cos β ^ 2 := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  rw [norm_div]
  calc ‖(r : ℂ) / diagDen β r‖ / ‖diagSqrt β r‖
      ≤ r / Real.cos β / ‖diagSqrt β r‖ := by
        gcongr; exact norm_div_diagDen_le hcos hr.le
    _ = r * ‖diagSqrt β r‖⁻¹ / Real.cos β := by ring
    _ ≤ 2 * (1 + r) / Real.cos β / Real.cos β := by
        gcongr; exact norm_inv_diagSqrt_le hβ hr
    _ = _ := by rw [div_div, sq]

private theorem norm_diagMomentKernel_le (hβ : |β| < π / 2) {R r : ℝ} (hR : 0 ≤ R) (k : ℕ)
    (hr : 0 < r) :
    ‖diagMomentKernel β R k r‖ ≤ 2 / Real.cos β ^ (k + 2) *
      (r ^ k * (1 + r) ^ 1 * Real.exp (-(R * Real.cos β * diagDecay r))) := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  rw [diagMomentKernel, norm_mul, norm_mul, norm_pow]
  calc _ ≤ (r / Real.cos β) ^ k * (2 * (1 + r) / Real.cos β ^ 2) *
        Real.exp (-(R * Real.cos β * diagDecay r)) := by
        gcongr
        · exact norm_diagSqrt_le hβ hr.le
        · exact norm_div_diagDen_div_diagSqrt_le hβ hr
        · exact norm_exp_neg_mul_diagRay_le hβ hR hr.le
    _ = _ := by rw [div_pow, pow_add]; ring

private theorem continuousOn_diagRay (hβ : |β| < π / 2) : ContinuousOn (diagRay β) (Ici 0) :=
  fun _ hr => (hasDerivAt_diagRay hβ hr).continuousAt.continuousWithinAt

private theorem continuous_diagDen : Continuous (diagDen β) := by unfold diagDen; fun_prop

private theorem continuousOn_diagSqrt (hβ : |β| < π / 2) : ContinuousOn (diagSqrt β) (Ioi 0) :=
  ((continuousOn_diagRay hβ).mono Ioi_subset_Ici_self).cpow continuousOn_const
    fun _ hr => Or.inl (re_diagRay_pos hβ hr)

private theorem integrableOn_diagMomentKernel (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    IntegrableOn (diagMomentKernel β R k) (Ioi 0) := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  refine Integrable.mono' ((integrableOn_pow_mul_exp_neg_diagDecay (mul_pos hR hcos) k 1).const_mul
    (2 / Real.cos β ^ (k + 2))) (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
  · refine (((continuousOn_diagSqrt hβ).pow k).mul (((by fun_prop : ContinuousOn _ _).div
      continuous_diagDen.continuousOn fun r (hr : 0 < r) => diagDen_ne_zero hcos hr.le).div
      (continuousOn_diagSqrt hβ) fun r hr => diagSqrt_ne_zero hβ hr)).mul ?_
    exact (continuousOn_const.mul ((continuousOn_diagRay hβ).mono Ioi_subset_Ici_self)).neg.cexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_diagMomentKernel_le hβ hR.le k hr

/-- The square root of `R Φ` is `√R y`. -/
private theorem ofReal_mul_diagRay_cpow (hβ : |β| < π / 2) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R * diagRay β r) ^ (1 / 2 : ℂ) = √R * diagSqrt β r := by
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_diagRay_pos hβ hr)))
  rw [mul_cpow, ← diagSqrt, Real.sqrt_eq_rpow, ofReal_cpow hR.le]
  · norm_num
  · rw [arg_ofReal_of_nonneg hR.le, zero_add]
    constructor <;> linarith [Real.pi_pos]

private theorem cpow_half_sub_one {ζ : ℂ} (hζ : ζ ≠ 0) (k : ℕ) :
    ζ ^ (((k + 1 : ℕ) : ℂ) / 2 - 1) = (ζ ^ (1 / 2 : ℂ)) ^ k / ζ ^ (1 / 2 : ℂ) := by
  rw [← cpow_nat_mul, ← cpow_sub _ _ hζ]
  congr 1
  push_cast
  ring

private theorem hasDerivAt_upperIncompleteGamma_diagRay (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => -((√R : ℂ)⁻¹ ^ (k + 1) *
      upperIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2) (R * diagRay β r)))
      (diagMomentKernel β R k r) r := by
  have hre : 0 < (R * diagRay β r).re := by
    rw [re_ofReal_mul]; exact mul_pos hR (re_diagRay_pos hβ hr)
  have hy := diagSqrt_ne_zero hβ hr
  have hR2 : (√R : ℂ) ^ 2 = R := by rw [← ofReal_pow, Real.sq_sqrt hR.le]
  refine (((hasDerivAt_upperIncompleteGamma (Or.inl hre) (((k + 1 : ℕ) : ℂ) / 2)).comp r
    ((hasDerivAt_diagRay hβ hr.le).const_mul (R : ℂ))).const_mul
      ((√R : ℂ)⁻¹ ^ (k + 1))).neg.congr_deriv ?_
  rw [cpow_half_sub_one (slitPlane_ne_zero (Or.inl hre)), ofReal_mul_diagRay_cpow hβ hR hr,
    diagMomentKernel, ← hR2, mul_pow, inv_pow]
  field_simp
  ring

private theorem mul_sub_one_div_two_le_re_mul_diagRay (hβ : |β| < π / 2) {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) : R * Real.cos β * ((r - 1) / 2) ≤ (R * diagRay β r).re := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  rw [re_ofReal_mul, mul_assoc]
  gcongr
  refine le_trans ?_ (mul_diagDecay_le_re_diagRay hβ hr.le)
  gcongr
  exact sub_one_div_two_le_diagDecay hr.le

private theorem tendsto_re_mul_diagRay (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r => (R * diagRay β r).re) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun _ hr =>
    mul_sub_one_div_two_le_re_mul_diagRay hβ hR hr)
    (((tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_div_const two_pos).const_mul_atTop
      (mul_pos hR (Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ))))

private theorem tendsto_upperIncompleteGamma_diagRay (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R)
    (k : ℕ) :
    Tendsto (fun r => upperIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2) (R * diagRay β r)) atTop
      (𝓝 0) := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  have hRc : 0 < R * Real.cos β := mul_pos hR hcos
  have hreT := tendsto_re_mul_diagRay hβ hR
  have hcob : Tendsto (fun r => R * diagRay β r) atTop (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane) := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1
      (tendsto_atTop_mono (fun r => re_le_norm _) hreT), tendsto_principal.2 ?_⟩
    filter_upwards [hreT.eventually_gt_atTop 0] with r hr using Or.inl hr
  refine ((isBigO_upperIncompleteGamma _).comp_tendsto hcob).trans_tendsto ?_
  set b : ℝ := R * Real.cos β / 2 with hb
  have hlim : Tendsto (fun r : ℝ => (√R / Real.cos β) ^ k * Real.exp b *
      (r ^ k / Real.exp (b * r))) atTop (𝓝 0) := by
    simpa using (isLittleO_pow_exp_pos_mul_atTop k (half_pos hRc)).tendsto_div_nhds_zero.const_mul
      ((√R / Real.cos β) ^ k * Real.exp b)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0, hreT.eventually_ge_atTop 1] with r hr hr1
  have hζ : (R * diagRay β r) ≠ 0 := slitPlane_ne_zero (Or.inl (by linarith))
  have hy1 : 1 ≤ ‖√R * diagSqrt β r‖ := by
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_mul, mul_pow, norm_diagSqrt_sq, norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hR.le, ← abs_of_pos hR, ← Real.norm_eq_abs, ← norm_real, ← norm_mul]
    exact hr1.trans (re_le_norm _)
  rw [Function.comp_apply, cpow_half_sub_one hζ, ofReal_mul_diagRay_cpow hβ hR hr, norm_mul,
    norm_div, norm_pow]
  have h1 : ‖√R * diagSqrt β r‖ ≤ √R / Real.cos β * r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div,
      mul_div_assoc]
    gcongr
    exact norm_diagSqrt_le hβ hr.le
  have h2 : ‖cexp (-(R * diagRay β r))‖ ≤ Real.exp (b + -(b * r)) := by
    have h := mul_sub_one_div_two_le_re_mul_diagRay hβ hR hr
    have hb' : R * Real.cos β * ((r - 1) / 2) = b * r - b := by rw [hb]; ring
    rw [norm_exp, neg_re]
    gcongr
    linarith
  calc _ ≤ (√R / Real.cos β * r) ^ k * Real.exp (b + -(b * r)) := by
        gcongr
        exact (div_le_self (by positivity) hy1).trans (by gcongr)
    _ = _ := by rw [Real.exp_add, Real.exp_neg, mul_pow]; ring

private theorem continuousWithinAt_upperIncompleteGamma_diagRay (hβ : |β| < π / 2) {R : ℝ}
    (hR : 0 < R) (k : ℕ) :
    ContinuousWithinAt (fun r => upperIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2) (R * diagRay β r))
      (Ici 0) 0 := by
  have hk : 0 < (((k + 1 : ℕ) : ℂ) / 2).re := by
    rw [div_ofNat_re, natCast_re]; positivity
  have hK : ContinuousWithinAt (fun r => R * diagRay β r) (Ici 0) 0 :=
    ((hasDerivAt_diagRay hβ le_rfl).continuousAt.const_mul (R : ℂ)).continuousWithinAt
  have hlow : ContinuousAt (lowerIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2))
      (R * diagRay β 0) := by
    rw [diagRay_zero, mul_zero]
    simp only [funext (lowerIncompleteGamma_def _), funext (regularizedGamma_def _)]
    exact continuousAt_const.mul ((continuousAt_cpow_const_of_re_pos (by simp) hk).mul
      (differentiable_tricomiIncompleteGamma _).continuous.continuousAt)
  have h0 : upperIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2) (R * diagRay β 0) =
      Gamma (((k + 1 : ℕ) : ℂ) / 2) -
        lowerIncompleteGamma (((k + 1 : ℕ) : ℂ) / 2) (R * diagRay β 0) := by
    rw [diagRay_zero, mul_zero, upperIncompleteGamma_zero_right hk, lowerIncompleteGamma_zero_right,
      sub_zero]
  refine (ContinuousWithinAt.congr
    (continuousWithinAt_const (b := Gamma (((k + 1 : ℕ) : ℂ) / 2)) |>.sub
    (hlow.comp_continuousWithinAt (f := fun r => R * diagRay β r) hK)) (fun r hr => ?_) h0)
  · rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr
    · exact h0
    · simp only [Pi.sub_apply, Function.comp_apply]
      rw [← upperIncompleteGamma_add_lowerIncompleteGamma (ne_neg_natCast_of_re_pos hk)
        (Or.inl (by rw [re_ofReal_mul]; exact mul_pos hR (re_diagRay_pos hβ hr))),
        add_sub_cancel_right]

/-- **The moments of the phase along the rotated ray** are Gamma values, as on the real axis. -/
private theorem integral_diagMomentKernel (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), diagMomentKernel β R k r =
      (√R : ℂ)⁻¹ ^ (k + 1) * Gamma (((k + 1 : ℕ) : ℂ) / 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuousWithinAt_upperIncompleteGamma_diagRay hβ hR k).const_mul
      ((√R : ℂ)⁻¹ ^ (k + 1))).neg
    (fun r hr => hasDerivAt_upperIncompleteGamma_diagRay hβ hR k hr)
    (integrableOn_diagMomentKernel hβ hR k)
    ((tendsto_upperIncompleteGamma_diagRay hβ hR k).const_mul ((√R : ℂ)⁻¹ ^ (k + 1))).neg
  have hk : 0 < (((k + 1 : ℕ) : ℂ) / 2).re := by
    rw [div_ofNat_re, natCast_re]; positivity
  simp only [Pi.neg_apply, diagRay_zero, mul_zero, upperIncompleteGamma_zero_right hk] at h
  rw [h]
  ring

/-! ### Comparison of the kernel with six moments -/

private theorem diagRoot_ray (hβ : |β| < π / 2) {r : ℝ} (hr : 0 < r) :
    r * diagRoot (r * cexp ((-2 * β : ℝ) * I)) = √2 * cexp (β / 2 * I) * diagSqrt β r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hπ := Real.pi_pos
  have hβ' := abs_lt.1 hβ
  have hphase : 2 * (r * cexp ((-2 * β : ℝ) * I) - log (1 + r * cexp ((-2 * β : ℝ) * I))) /
      (r * cexp ((-2 * β : ℝ) * I)) ^ 2 = cexp (β * I) * ((2 / r ^ 2 : ℝ) * diagRay β r) := by
    have h : cexp (β * I) * cexp (3 * β * I) * cexp ((-2 * β : ℝ) * I) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_eq_one_iff]
      exact ⟨0, by push_cast; ring⟩
    have h0 := exp_ne_zero ((-2 * β : ℝ) * I)
    rw [diagRay, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hr0 h0))]
    generalize cexp ((-2 * β : ℝ) * I) = u at h h0 ⊢
    generalize cexp (3 * β * I) = v at h ⊢
    push_cast
    field_simp
    linear_combination -(r * u - log (1 + r * u)) * h
  have harg : arg (cexp (β * I)) = β := by
    rw [exp_mul_I]
    exact arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
  have harg' : |arg ((2 / r ^ 2 : ℝ) * diagRay β r)| < π / 2 := by
    refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    rw [re_ofReal_mul]
    exact mul_pos (by positivity) (re_diagRay_pos hβ hr)
  have harg'' := abs_lt.1 harg'
  have hexp : cexp (β * I) ^ (1 / 2 : ℂ) = cexp (β / 2 * I) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using by linarith)
      (by simpa using by linarith)]
    ring_nf
  have hsqrt : ((√(2 / r ^ 2) : ℝ) : ℂ) = √2 / r := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hr.le, ofReal_div]
  rw [diagRoot, hphase, mul_cpow (by rw [harg]; constructor <;> linarith), hexp,
    ofReal_mul_diagRay_cpow hβ (by positivity) hr, hsqrt]
  field_simp

/-- The coefficients of `diagPoly`. -/
private def diagCoeff : ℕ → ℂ
  | 0 => 1 | 1 => -1 / 3 | 2 => 1 / 12 | 3 => -2 / 135 | 4 => 1 / 864 | 5 => 1 / 2835 | _ => 0

private theorem diagPoly_eq_sum (v : ℂ) :
    diagPoly v = ∑ k ∈ Finset.range 6, diagCoeff k * v ^ k := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, diagPoly, diagCoeff]
  ring

private theorem norm_diagPoly_le (v : ℂ) : ‖diagPoly v‖ ≤ 6 * (1 + ‖v‖) ^ 5 := by
  rw [diagPoly_eq_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => (1 + ‖v‖) ^ 5) fun k hk => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat])
  have hk6 := Finset.mem_range.1 hk
  have hc : ‖diagCoeff k‖ ≤ 1 := by
    interval_cases k <;> norm_num [diagCoeff]
  rw [norm_mul, norm_pow]
  calc ‖diagCoeff k‖ * ‖v‖ ^ k ≤ 1 * (1 + ‖v‖) ^ k := by gcongr; linarith
    _ ≤ (1 + ‖v‖) ^ 5 := by
      rw [one_mul]
      exact pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by omega)

/-- `v / s` minus its Taylor polynomial, bounded on the whole ray, uniformly for `β` in compact
subsets of `(-π/2, π/2)`. -/
private theorem exists_norm_diagRoot_sub_diagPoly_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, |β| < π / 2 → c ≤ Real.cos β → ∀ r : ℝ, 0 < r →
      ‖diagRoot (r * cexp ((-2 * β : ℝ) * I)) - diagPoly (r * cexp ((-2 * β : ℝ) * I) *
        diagRoot (r * cexp ((-2 * β : ℝ) * I)))‖ ≤ C * (r ^ 6 * (1 + r) ^ 5) := by
  obtain ⟨C, hC⟩ := isBigO_diagRoot_sub_diagPoly.bound
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC)
  set M : ℝ := 2 / c + 6 * (1 + 2 / c) ^ 5
  refine ⟨max C 0 + M / ρ ^ 6, by positivity, fun β hβ hcβ r hr => ?_⟩
  set s : ℂ := r * cexp ((-2 * β : ℝ) * I) with hs
  have hsn : ‖s‖ = r := by
    rw [hs, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  rcases lt_or_ge r ρ with hrρ | hrρ
  · have h := hball (by simpa [hsn] using hrρ) (norm_pos_iff.1 (hsn ▸ hr) : s ≠ 0)
    rw [norm_pow, hsn] at h
    calc _ ≤ C * r ^ 6 := h
      _ ≤ (max C 0 + M / ρ ^ 6) * (r ^ 6 * (1 + r) ^ 5) := by
        have h1 : 1 ≤ (1 + r) ^ 5 := one_le_pow₀ (by linarith)
        have h2 : C ≤ max C 0 + M / ρ ^ 6 :=
          (le_max_left C 0).trans (le_add_of_nonneg_right (by positivity))
        gcongr
        exact le_mul_of_one_le_right (by positivity) h1
  · have hV : ‖s * diagRoot s‖ ≤ 2 / c * r := by
      have h := congrArg norm (diagRoot_ray hβ hr)
      have he : ‖cexp ((β / 2 : ℂ) * I)‖ = 1 := by
        rw [← ofReal_ofNat, ← ofReal_div, norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, he, mul_one, norm_real, norm_real,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
      rw [norm_mul, hsn, h]
      calc √2 * ‖diagSqrt β r‖ ≤ 2 * (r / Real.cos β) := by
            gcongr
            · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
            · exact norm_diagSqrt_le hβ hr.le
        _ ≤ 2 * (r / c) := by gcongr
        _ = _ := by ring
    have hroot : ‖diagRoot s‖ ≤ 2 / c := by
      rw [norm_mul, hsn, mul_comm] at hV
      exact le_of_mul_le_mul_right hV hr
    have h1 : 1 ≤ (1 + r) ^ 5 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ r ^ 6 / ρ ^ 6 := by
      rw [← div_pow]; exact one_le_pow₀ ((one_le_div hρ).2 hrρ)
    calc _ ≤ ‖diagRoot s‖ + ‖diagPoly (s * diagRoot s)‖ := norm_sub_le _ _
      _ ≤ 2 / c + 6 * (1 + 2 / c * r) ^ 5 := by
        refine add_le_add hroot ((norm_diagPoly_le _).trans ?_)
        gcongr
      _ ≤ 2 / c * (1 + r) ^ 5 + 6 * ((1 + 2 / c) * (1 + r)) ^ 5 := by
        gcongr
        · exact le_mul_of_one_le_right (by positivity) h1
        · nlinarith [div_pos two_pos hc]
      _ = M * (1 * (1 + r) ^ 5) := by rw [mul_pow]; ring
      _ ≤ M * (r ^ 6 / ρ ^ 6 * (1 + r) ^ 5) := by gcongr
      _ = M / ρ ^ 6 * (r ^ 6 * (1 + r) ^ 5) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (le_max_right _ _)

/-- The first six terms of the expansion, as a polynomial in `q = e^{-w/2}`. -/
private def diagSum (q : ℂ) : ℂ :=
  √(π / 2) * q - 1 / 3 * q ^ 2 + √(2 * π) / 24 * q ^ 3 - 4 / 135 * q ^ 4 +
    √(2 * π) / 576 * q ^ 5 + 8 / 2835 * q ^ 6

private theorem sum_diagCoeff_mul_Gamma (q : ℂ) :
    ∑ k ∈ Finset.range 6, (√2 : ℂ)⁻¹ * diagCoeff k * √2 ^ k *
      (q ^ (k + 1) * Gamma (((k + 1 : ℕ) : ℂ) / 2)) = diagSum q := by
  have h2 : (√2 : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have h3 : (√2 : ℂ) ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  have h4 : (√2 : ℂ) ^ 4 = 4 := by rw [pow_succ, h3, mul_assoc, ← sq, h2]; norm_num
  have h5 : (√2 : ℂ) ^ 5 = 4 * √2 := by rw [pow_succ, h4]
  have hinv : (√2 : ℂ)⁻¹ = √2 / 2 := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by simp), ← sq, h2]
  have hG1 : Gamma (1 / 2 : ℂ) = √π := by
    rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num
  have hG3 : Gamma (3 / 2 : ℂ) = √π / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), hG1]
    ring
  have hG5 : Gamma (5 / 2 : ℂ) = 3 * √π / 4 := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), hG3]
    ring
  have hG4 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  have hG6 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Gamma_add_one _ two_ne_zero, hG4, mul_one]
  have hs1 : ((√(π / 2) : ℝ) : ℂ) = √π * (√2 / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le, ofReal_div, div_eq_mul_inv, hinv]
  have hs2 : ((√(2 * π) : ℝ) : ℂ) = √2 * √π := by rw [Real.sqrt_mul zero_le_two, ofReal_mul]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, diagCoeff, diagSum, hs1,
    hs2, hinv]
  norm_num [hG1, hG3, hG5, hG4, hG6]
  rw [h3, h4, h5, h2]
  linear_combination (-(1 / 6) * q ^ 2 - 2 / 135 * q ^ 4 + 4 / 2835 * q ^ 6) * h2

/-- The kernel of the ray integral minus six moment kernels, in terms of `v / s` minus its Taylor
polynomial. -/
private theorem kernel_sub_sum_eq (hβ : |β| < π / 2) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    cexp ((-2 * β : ℝ) * I) *
        (cexp (-(R * diagRay β r)) / (1 + r * cexp ((-2 * β : ℝ) * I))) -
      ∑ k ∈ Finset.range 6, (√2 : ℂ)⁻¹ * diagCoeff k * √2 ^ k *
        (cexp (-(3 * β / 2 * I)) ^ (k + 1) * diagMomentKernel β R k r) =
      (√2 : ℂ)⁻¹ * cexp (-(3 * β / 2 * I)) * (r / diagDen β r / diagSqrt β r) *
        cexp (-(R * diagRay β r)) * (diagRoot (r * cexp ((-2 * β : ℝ) * I)) -
          diagPoly (r * cexp ((-2 * β : ℝ) * I) * diagRoot (r * cexp ((-2 * β : ℝ) * I)))) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hy := diagSqrt_ne_zero hβ hr
  have hD := diagDen_ne_zero (Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)) hr.le
  have h20 : (√2 : ℂ) ≠ 0 := by simp
  have hroot := diagRoot_ray hβ hr
  set s : ℂ := r * cexp ((-2 * β : ℝ) * I) with hs
  have hsum : ∑ k ∈ Finset.range 6, (√2 : ℂ)⁻¹ * diagCoeff k * √2 ^ k *
      (cexp (-(3 * β / 2 * I)) ^ (k + 1) * diagMomentKernel β R k r) =
      (√2 : ℂ)⁻¹ * cexp (-(3 * β / 2 * I)) * (r / diagDen β r / diagSqrt β r) *
        cexp (-(R * diagRay β r)) * diagPoly (s * diagRoot s) := by
    have hV : s * diagRoot s = √2 * cexp (-(3 * β / 2 * I)) * diagSqrt β r := by
      have h : cexp ((-2 * β : ℝ) * I) * cexp (β / 2 * I) = cexp (-(3 * β / 2 * I)) := by
        rw [← exp_add]; push_cast; ring_nf
      rw [hs, ← hs, mul_right_comm, hroot, ← h]
      ring
    rw [hV, diagPoly_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diagMomentKernel]
    ring
  have hfac : cexp ((-2 * β : ℝ) * I) * (cexp (-(R * diagRay β r)) / (1 + s)) =
      (√2 : ℂ)⁻¹ * cexp (-(3 * β / 2 * I)) * (r / diagDen β r / diagSqrt β r) *
        cexp (-(R * diagRay β r)) * diagRoot s := by
    have hroot' : diagRoot s = √2 * cexp (β / 2 * I) * diagSqrt β r / r := by
      rw [← hroot]; field_simp
    have h1 : cexp (-(3 * β / 2 * I)) * cexp (β / 2 * I) * cexp (-(β * I)) =
        cexp ((-2 * β : ℝ) * I) := by
      rw [← exp_add, ← exp_add]; push_cast; ring_nf
    have he := exp_ne_zero (-(β * I))
    rw [hs, one_add_eq_exp_mul_diagDen, ← hs, hroot', ← h1]
    field_simp
  rw [hsum, hfac, ← mul_sub]

/-- The kernel of the ray integral splits into six moment kernels and a small remainder. -/
private theorem norm_kernel_sub_sum_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, |β| < π / 2 → c ≤ Real.cos β → ∀ R : ℝ, 0 < R → ∀ r : ℝ, 0 < r →
      ‖cexp ((-2 * β : ℝ) * I) *
          (cexp (-(R * diagRay β r)) / (1 + r * cexp ((-2 * β : ℝ) * I))) -
        ∑ k ∈ Finset.range 6, (√2 : ℂ)⁻¹ * diagCoeff k * √2 ^ k *
          (cexp (-(3 * β / 2 * I)) ^ (k + 1) * diagMomentKernel β R k r)‖ ≤
      C * (r ^ 6 * (1 + r) ^ 6 * Real.exp (-(R * c * diagDecay r))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_diagRoot_sub_diagPoly_le hc
  refine ⟨C * 2 / c ^ 2, by positivity, fun β hβ hcβ R hR r hr => ?_⟩
  have hrem := hC β hβ hcβ r hr
  rw [kernel_sub_sum_eq hβ R hr, norm_mul, norm_mul, norm_mul, norm_mul]
  have hn1 : ‖(√2 : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have hn2 : ‖cexp (-(3 * β / 2 * I))‖ = 1 := by
    rw [show -(3 * β / 2 * I : ℂ) = (-(3 * β / 2) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hn3 : ‖(r : ℂ) / diagDen β r / diagSqrt β r‖ ≤ 2 * (1 + r) / c ^ 2 :=
    (norm_div_diagDen_div_diagSqrt_le hβ hr).trans (by gcongr)
  have hn4 : ‖cexp (-(R * diagRay β r))‖ ≤ Real.exp (-(R * c * diagDecay r)) := by
    refine (norm_exp_neg_mul_diagRay_le hβ hR.le hr.le).trans ?_
    have := (diagDecay_pos hr).le
    gcongr
  calc _ ≤ 1 * 1 * (2 * (1 + r) / c ^ 2) * Real.exp (-(R * c * diagDecay r)) *
        (C * (r ^ 6 * (1 + r) ^ 5)) := by
        rw [hn2]
        gcongr
    _ = _ := by ring

/-! ### The expansion on `|Im w| < 3π/2` -/

/-- The integrand of the ray integral, along the ray on which the phase is `R` times `diagRay`. -/
private theorem rayLaplace_diag_eq (hβ : |β| < π / 2) {w : ℂ} (hw : w.im = 3 * β) :
    TauCeti.rayLaplace (fun t => (1 + t) ^ (cexp w - 1)) (-2 * β) w =
      ∫ r in Ioi (0 : ℝ), cexp ((-2 * β : ℝ) * I) *
        (cexp (-((Real.exp w.re : ℝ) * diagRay β r)) / (1 + r * cexp ((-2 * β : ℝ) * I))) := by
  have hz : cexp w = (Real.exp w.re : ℝ) * cexp (3 * β * I) := by
    rw [ofReal_exp, ← exp_add]
    congr 1
    apply Complex.ext <;> simp [hw]
  rw [TauCeti.rayLaplace_def, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have h0 : 1 + r * cexp ((-2 * β : ℝ) * I) ≠ 0 := by
    rw [one_add_eq_exp_mul_diagDen]
    exact mul_ne_zero (exp_ne_zero _)
      (diagDen_ne_zero (Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)) hr.le)
  simp only [smul_eq_mul]
  rw [cpow_sub _ _ h0, cpow_one, cpow_def_of_ne_zero h0, ← mul_div_assoc, ← exp_add, diagRay,
    ← mul_assoc _ (cexp (3 * β * I)), ← hz, exp_add w]
  ring_nf

private theorem integrableOn_exp_neg_mul_diagRay_div (hβ : |β| < π / 2) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => cexp (-(R * diagRay β r)) / (1 + r * cexp ((-2 * β : ℝ) * I)))
      (Ioi 0) := by
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.1 hβ)
  have hden (r : ℝ) (hr : 0 < r) : Real.cos β ≤ ‖1 + r * cexp ((-2 * β : ℝ) * I)‖ := by
    rw [← norm_diagDen_eq]
    exact le_trans (by nlinarith) (mul_cos_le_norm_diagDen β r)
  refine Integrable.mono' ((integrableOn_pow_mul_exp_neg_diagDecay (mul_pos hR hcos) 0 0).div_const
    (Real.cos β)) (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
  · exact (continuousOn_const.mul
      ((continuousOn_diagRay hβ).mono Ioi_subset_Ici_self)).neg.cexp.div (by fun_prop)
      fun r hr => norm_pos_iff.1 (hcos.trans_le (hden r hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_div, pow_zero, pow_zero, one_mul, one_mul]
    gcongr
    · exact norm_exp_neg_mul_diagRay_le hβ hR.le hr.le
    · exact hden r hr

private theorem norm_mul_rayLaplace_sub_diagSum_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ β : ℝ, |β| < π / 2 → c ≤ Real.cos β → ∀ w : ℂ, w.im = 3 * β →
      1 ≤ Real.exp w.re * c →
      ‖cexp w * (TauCeti.rayLaplace (fun t => (1 + t) ^ (cexp w - 1)) (-2 * β) w -
        diagSum (cexp (-(w / 2))))‖ ≤ C * ‖cexp (-(w / 2)) ^ 5‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_kernel_sub_sum_le hc
  set J := ∫ r in Ioi (0 : ℝ), r ^ 6 * (1 + r) ^ 6 * Real.exp (-(1 * diagDecay r))
  refine ⟨C * J * (√c)⁻¹ ^ 7, fun β hβ hcβ w hw hR1 => ?_⟩
  set R : ℝ := Real.exp w.re with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hq : cexp (-(w / 2)) = (√R : ℂ)⁻¹ * cexp (-(3 * β / 2 * I)) := by
    have h1 : √R = Real.exp (w.re / 2) := by rw [hRdef, Real.exp_half]
    rw [h1, ofReal_exp, ← exp_neg, ← exp_add]
    congr 1
    apply Complex.ext <;> simp [hw]
  have hkernel : IntegrableOn (fun r : ℝ => cexp ((-2 * β : ℝ) * I) *
      (cexp (-(R * diagRay β r)) / (1 + r * cexp ((-2 * β : ℝ) * I)))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_diagRay_div hβ hR).const_mul _
  have hsum : diagSum (cexp (-(w / 2))) = ∫ r in Ioi (0 : ℝ), ∑ k ∈ Finset.range 6,
      (√2 : ℂ)⁻¹ * diagCoeff k * √2 ^ k *
        (cexp (-(3 * β / 2 * I)) ^ (k + 1) * diagMomentKernel β R k r) := by
    rw [integral_finsetSum _ fun k _ => ((integrableOn_diagMomentKernel hβ hR k).const_mul
      _).const_mul _, ← sum_diagCoeff_mul_Gamma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_diagMomentKernel hβ hR, hq, mul_pow]
    ring
  have hint : ‖TauCeti.rayLaplace (fun t => (1 + t) ^ (cexp w - 1)) (-2 * β) w -
      diagSum (cexp (-(w / 2)))‖ ≤ C * ((√(R * c))⁻¹ ^ 7 * J) := by
    rw [rayLaplace_diag_eq hβ hw, hsum, ← integral_sub hkernel (integrable_finsetSum _ fun k _ =>
      ((integrableOn_diagMomentKernel hβ hR k).const_mul _).const_mul _)]
    refine (norm_integral_le_of_norm_le ((integrableOn_pow_mul_exp_neg_diagDecay
      (mul_pos hR hc) 6 6).const_mul C) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hC β hβ hcβ R hR r hr
    · rw [integral_const_mul]
      gcongr
      exact integral_pow_mul_exp_neg_diagDecay_le hR1 6 6
  have hqn : ‖cexp (-(w / 2)) ^ 5‖ = (√R)⁻¹ ^ 5 := by
    rw [hq, norm_pow, norm_mul, show -(3 * β / 2 * I : ℂ) = (-(3 * β / 2) : ℝ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_real,
      Real.norm_of_nonneg hsR.le]
  have hRs : R = √R ^ 2 := (Real.sq_sqrt hR.le).symm
  rw [norm_mul, norm_exp, ← hRdef, hqn]
  calc R * _ ≤ R * (C * ((√(R * c))⁻¹ ^ 7 * J)) := by gcongr
    _ = √R ^ 2 * (C * ((√R * √c)⁻¹ ^ 7 * J)) := by rw [Real.sqrt_mul hR.le, ← hRs]
    _ = _ := by
      have := Real.sqrt_pos.2 hc
      field_simp

/-- The normalized function `e^{(1 - z) w + z} Γ(z, z)` at `z = e^w`. -/
private def diagNorm (w : ℂ) : ℂ :=
  cexp ((1 - cexp w) * w + cexp w) * upperIncompleteGammaLog (cexp w) w

private theorem isBigO_diagNorm_sub {δ : ℝ} (hδ : 0 < δ) :
    (fun w => diagNorm w - cexp w * diagSum (cexp (-(w / 2))))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}] fun w => cexp (-(w / 2)) ^ 5 := by
  set η := min δ π / 3
  have hη : 0 < η := by positivity
  have hηπ : η ≤ π / 3 := by have := min_le_right δ π; dsimp only [η]; gcongr
  have hηδ : η ≤ δ / 3 := by have := min_le_left δ π; dsimp only [η]; gcongr
  have hc : 0 < Real.cos (π / 2 - η) := by
    rw [Real.cos_pi_div_two_sub]; exact Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
  obtain ⟨C, hC⟩ := norm_mul_rayLaplace_sub_diagSum_le hc
  refine .of_bound C ?_
  have hlarge : ∀ᶠ w : ℂ in comap re atTop, 1 ≤ Real.exp w.re * Real.cos (π / 2 - η) :=
    ((Real.tendsto_exp_atTop.comp tendsto_comap).atTop_mul_const hc).eventually_ge_atTop 1
  filter_upwards [mem_inf_of_left hlarge, mem_inf_of_right (mem_principal_self _)] with w hw1 hw
  have hw' : |w.im / 3| ≤ π / 2 - η := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : |w.im| ≤ 3 * π / 2 - δ := hw
    linarith
  have hβ : |w.im / 3| < π / 2 := by linarith
  have hθ : |-2 * (w.im / 3)| < π := by rw [abs_mul]; norm_num; linarith
  have hθw : |w.im + -2 * (w.im / 3)| < π / 2 := by
    rwa [show w.im + -2 * (w.im / 3) = w.im / 3 by ring]
  have hcosβ : Real.cos (π / 2 - η) ≤ Real.cos (w.im / 3) := by
    rw [← Real.cos_abs (w.im / 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hw'
  have h := hC (w.im / 3) hβ hcosβ w (by ring) hw1
  have hnorm : diagNorm w = cexp w *
      TauCeti.rayLaplace (fun t => (1 + t) ^ (cexp w - 1)) (-2 * (w.im / 3)) w := by
    rw [diagNorm, upperIncompleteGammaLog_eq_exp_mul_rayLaplace _ hθ hθw, ← mul_assoc, ← exp_add]
    ring_nf
  rwa [hnorm, ← mul_sub]

/-! ### Continuation to `|Im w| < 2π` -/

private theorem diagSum_sub_diagSum_neg (q : ℂ) :
    diagSum q - diagSum (-q) = √(2 * π) * (q + q ^ 3 / 12 + q ^ 5 / 288) := by
  have h : 2 * ((√(π / 2) : ℝ) : ℂ) = √(2 * π) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two,
      ofReal_mul, ofReal_ofNat]
  simp only [diagSum]
  linear_combination q * h

private theorem tendsto_exp_neg_half :
    Tendsto (fun w : ℂ => cexp (-(w / 2))) (comap re atTop) (𝓝 0) := by
  rw [tendsto_exp_nhds_zero_iff]
  simp only [neg_re, div_ofNat_re]
  exact tendsto_neg_atTop_atBot.comp (tendsto_comap.atTop_div_const two_pos)

/-- The term `e^{(1 - z) w + z} Γ(z)` which the continuation formula adds. -/
private def diagGamma (w : ℂ) : ℂ := cexp ((1 - cexp w) * w + cexp w) * Gamma (cexp w)

private theorem isBigO_diagGamma_sub {η : ℝ} (hη : 0 < η) :
    (fun w => diagGamma w -
        cexp w * (diagSum (cexp (-(w / 2))) - diagSum (-cexp (-(w / 2)))))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η}] fun w => cexp (-(w / 2)) ^ 5 := by
  have ht : Tendsto cexp (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η})
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - η}) := by
    simpa using tendsto_exp_add_mul_I_cobounded_sector 0 (π - η)
  have hexp : ∀ w : ℂ, cexp w = (cexp (-(w / 2)) ^ 2)⁻¹ := fun w => by
    rw [← exp_natCast_mul, ← exp_neg]; ring_nf
  have hq0 := tendsto_exp_neg_half.mono_left
    (inf_le_left (a := comap re atTop) (b := 𝓟 {w | |w.im| ≤ π - η}))
  have h1 := (isBigO_refl (fun w : ℂ => (cexp (-(w / 2)))⁻¹)
    (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η})).mul
      ((isBigO_mul_Gamma_sub_stirling hη).comp_tendsto ht)
  -- the term of order `z^{-3}` is absorbed in the remainder
  have h2 : (fun w : ℂ => -(√(2 * π) * 139 / 51840 : ℂ) * cexp (-(w / 2)) ^ 5)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η}] fun w => cexp (-(w / 2)) ^ 5 :=
    (isBigO_refl _ _).const_mul_left _
  have h3 : (fun w : ℂ => (cexp (-(w / 2)))⁻¹ * (cexp w ^ 4)⁻¹)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η}] fun w => cexp (-(w / 2)) ^ 5 := by
    refine (((hq0.pow 2).isBigO_one ℂ).mul (isBigO_refl (fun w : ℂ => cexp (-(w / 2)) ^ 5)
      _)).congr (fun w => ?_) fun w => one_mul _
    have := exp_ne_zero (-(w / 2))
    rw [hexp w]
    field_simp
  refine ((h1.trans h3).add h2).congr' ?_ .rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w (hw : |w.im| ≤ π - η)
  have hw' := abs_lt.1 (hw.trans_lt (by linarith) : |w.im| < π)
  have hpow : cexp w ^ (1 / 2 - cexp w) * cexp (cexp w) =
      cexp (-(w / 2)) * cexp ((1 - cexp w) * w + cexp w) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero w), log_exp hw'.1 hw'.2.le, ← exp_add, ← exp_add]
    ring_nf
  have hq := exp_ne_zero (-(w / 2))
  rw [Function.comp_apply, hpow, diagSum_sub_diagSum_neg, diagGamma]
  generalize cexp ((1 - cexp w) * w + cexp w) = E
  generalize Gamma (cexp w) = G
  rw [hexp w]
  field_simp
  ring

private theorem diagNorm_add_two_pi_mul_I {w : ℂ} (hw : |w.im| < π) (m : ℤ) :
    diagNorm (w + 2 * π * I * m) =
      diagNorm w - diagGamma w + cexp (-(2 * π * I * m * cexp w)) * diagGamma w := by
  have hz : cexp (w + 2 * π * I * m) = cexp w := by
    rw [exp_add, mul_comm _ (m : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have hne := TauCeti.ne_neg_natCast_of_mem_slitPlane (exp_mem_slitPlane_of_abs_im_lt hw)
  have h1 : cexp ((1 - cexp w) * (w + 2 * π * I * m) + cexp w) =
      cexp ((1 - cexp w) * w + cexp w) * cexp (-(2 * π * I * m * cexp w)) := by
    rw [show (1 - cexp w) * (w + 2 * π * I * m) + cexp w = (1 - cexp w) * w + cexp w +
      -(2 * π * I * m * cexp w) + m * (2 * π * I) by ring, exp_add, exp_int_mul_two_pi_mul_I,
      mul_one, exp_add]
  have h2 : cexp (-(2 * π * I * m * cexp w)) * cexp (2 * π * I * m * cexp w) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [diagNorm, diagNorm, diagGamma, hz, h1, upperIncompleteGammaLog_add_two_pi_mul_I hne]
  linear_combination (cexp ((1 - cexp w) * w + cexp w) *
    (upperIncompleteGammaLog (cexp w) w - Gamma (cexp w))) * h2

private theorem isBigO_diagGamma {η : ℝ} (hη : 0 < η) :
    diagGamma =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η}] fun w => (cexp (-(w / 2)))⁻¹ := by
  set l := comap re atTop ⊓ 𝓟 {w : ℂ | |w.im| ≤ π - η}
  have hq0 := tendsto_exp_neg_half.mono_left (inf_le_left : l ≤ comap re atTop)
  have hb (p : ℂ → ℂ) (hp : Continuous p) :
      (fun w => (cexp (-(w / 2)))⁻¹ * p (cexp (-(w / 2)))) =O[l]
        fun w => (cexp (-(w / 2)))⁻¹ := by
    simpa only [mul_one, Function.comp_apply] using
      (isBigO_refl (fun w : ℂ => (cexp (-(w / 2)))⁻¹) l).mul
        (((hp.tendsto 0).comp hq0).isBigO_one ℂ)
  refine (((isBigO_diagGamma_sub hη).trans
    ((hb (fun q => q ^ 6) (by fun_prop)).congr_left fun w => ?_)).add
    (hb (fun q => √(2 * π) * (1 + q ^ 2 / 12 + q ^ 4 / 288)) (by fun_prop))).congr_left
      fun w => ?_
  · have := exp_ne_zero (-(w / 2))
    field_simp
  · have := exp_ne_zero (-(w / 2))
    have hz : cexp w = (cexp (-(w / 2)) ^ 2)⁻¹ := by
      rw [← exp_natCast_mul, ← exp_neg]; ring_nf
    generalize diagGamma w = G
    rw [diagSum_sub_diagSum_neg, hz]
    field_simp
    ring

/-- The factor of the added Gamma term is exponentially small on the strips `η ≤ ∓Im w ≤ π - η`. -/
private theorem isBigO_exp_neg_two_pi_mul_I_mul_exp {η : ℝ} (hη : 0 < η) (hηπ : η < π) {m : ℤ}
    (hm : m = 1 ∨ m = -1) :
    (fun w => cexp (-(2 * π * I * m * cexp w)))
      =O[comap re atTop ⊓ 𝓟 {w | η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η}]
        fun w => cexp (-(w / 2)) ^ 6 := by
  have hκ : 0 < 2 * π * Real.sin η :=
    mul_pos Real.two_pi_pos (Real.sin_pos_of_pos_of_lt_pi hη hηπ)
  have hO := ((isLittleO_pow_exp_pos_mul_atTop 3 hκ).isBigO.inv_rev (by
    filter_upwards [eventually_gt_atTop 0] with x hx h
    exact absurd h (pow_pos hx 3).ne')).comp_tendsto
      (Real.tendsto_exp_atTop.comp (tendsto_comap (f := re) (x := atTop)) |>.mono_left
        (inf_le_left (b := 𝓟 {w : ℂ | η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η})))
  refine IsBigO.trans (.of_bound 1 ?_) (IsBigO.trans hO (.of_bound 1 ?_))
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    have hre : (-(2 * π * I * m * cexp w)).re =
        -(2 * π * (Real.exp w.re * Real.sin (-(m * w.im)))) := by
      have h : -(2 * π * I * m * cexp w) = ((2 * π * m : ℝ) : ℂ) * -(I * cexp w) := by
        push_cast; ring
      rw [h, re_ofReal_mul, neg_re, I_mul_re, exp_im]
      rcases hm with rfl | rfl <;> push_cast <;> simp [Real.sin_neg]
    have hsin : Real.sin η ≤ Real.sin (-(m * w.im)) := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_div_two_sub, ← Real.cos_abs (_ - -_)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_le]
      constructor <;> linarith [hw.1, hw.2]
    simp only [Function.comp_apply]
    rw [one_mul, norm_exp, hre, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hsin (mul_pos Real.two_pi_pos (Real.exp_pos w.re)).le]
  · refine .of_forall fun w => ?_
    simp only [Function.comp_apply]
    rw [one_mul, norm_inv, norm_pow, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    refine (congrArg Real.exp ?_).le
    simp only [neg_re, div_ofNat_re]
    push_cast
    ring

private theorem isBigO_diagNorm_shift_sub {η : ℝ} (hη : 0 < η) (hηπ : η < π) {m : ℤ}
    (hm : m = 1 ∨ m = -1) :
    (fun w => diagNorm (w + 2 * π * I * m) - cexp w * diagSum (-cexp (-(w / 2))))
      =O[comap re atTop ⊓ 𝓟 {w | η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η}]
        fun w => cexp (-(w / 2)) ^ 5 := by
  set l := comap re atTop ⊓ 𝓟 {w : ℂ | η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η}
  have hstrip : ∀ {w : ℂ}, η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η → |w.im| ≤ π - η := by
    intro w h
    rw [abs_le]
    rcases hm with rfl | rfl <;> push_cast at h <;> constructor <;> linarith
  have hl : l ≤ comap re atTop ⊓ 𝓟 {w | |w.im| ≤ π - η} :=
    inf_le_inf_left _ (principal_mono.2 fun w hw => hstrip hw)
  have h1 := (isBigO_diagNorm_sub (δ := π / 2 + η) (by positivity)).mono (hl.trans_eq (by
    rw [show 3 * π / 2 - (π / 2 + η) = π - η by ring]))
  have h2 := (isBigO_diagGamma_sub hη).mono hl
  -- the added Gamma term is exponentially small
  have h3 := (isBigO_exp_neg_two_pi_mul_I_mul_exp hη hηπ hm).mul ((isBigO_diagGamma hη).mono hl)
  refine ((h1.sub h2).add (h3.congr_right fun w => ?_)).congr' ?_ .rfl
  · have := exp_ne_zero (-(w / 2))
    field_simp
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [diagNorm_add_two_pi_mul_I ((hstrip hw).trans_lt (by linarith))]
    ring

/-- The expansion on the outer strips `5π/4 ≤ ±Im w ≤ 2π - δ`, by the continuation formula. -/
private theorem isBigO_diagNorm_sub_outer {δ : ℝ} (hδ : 0 < δ) {m : ℤ} (hm : m = 1 ∨ m = -1) :
    (fun w => diagNorm w - cexp w * diagSum (cexp (-(w / 2))))
      =O[comap re atTop ⊓ 𝓟 {w | 5 * π / 4 ≤ m * w.im ∧ m * w.im ≤ 2 * π - δ}]
        fun w => cexp (-(w / 2)) ^ 5 := by
  have := Real.pi_pos
  set η : ℝ := min δ (π / 4)
  have hη : 0 < η := by positivity
  have hηδ : η ≤ δ := min_le_left _ _
  have hηπ : η ≤ π / 4 := min_le_right _ _
  have hτ : Tendsto (fun w : ℂ => w - 2 * π * I * m)
      (comap re atTop ⊓ 𝓟 {w | 5 * π / 4 ≤ m * w.im ∧ m * w.im ≤ 2 * π - δ})
      (comap re atTop ⊓ 𝓟 {w | η ≤ -(m * w.im) ∧ -(m * w.im) ≤ π - η}) := by
    refine Tendsto.inf (tendsto_comap_iff.2 (tendsto_comap.congr fun w => by simp))
      (tendsto_principal_principal.2 fun w hw => ?_)
    have him : (w - 2 * π * I * m).im = w.im - 2 * π * m := by simp
    have hw' : 5 * π / 4 ≤ m * w.im ∧ m * w.im ≤ 2 * π - δ := hw
    rw [Set.mem_ofPred_eq, him]
    rcases hm with rfl | rfl <;> push_cast at hw' ⊢ <;> constructor <;> linarith
  have hqτ (w : ℂ) : cexp (-((w - 2 * π * I * m) / 2)) = -cexp (-(w / 2)) := by
    have h : -((w - 2 * π * I * m) / 2) = -(w / 2) + m * (π * I) := by ring
    rw [h, exp_add]
    rcases hm with rfl | rfl <;> simp [exp_neg]
  refine (((isBigO_diagNorm_shift_sub hη (by linarith) hm).comp_tendsto hτ).congr (fun w => ?_)
    fun w => ?_).neg_right.congr_right fun w => neg_neg _
  · simp only [Function.comp_apply, sub_add_cancel, hqτ, neg_neg]
    rw [exp_sub, mul_comm (2 * π * I : ℂ) m, exp_int_mul_two_pi_mul_I, div_one]
  · simp only [Function.comp_apply, hqτ]
    ring

private theorem isBigO_diagNorm_sub_of_abs_im_le {δ : ℝ} (hδ : 0 < δ) :
    (fun w => diagNorm w - cexp w * diagSum (cexp (-(w / 2))))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 2 * π - δ}] fun w => cexp (-(w / 2)) ^ 5 := by
  have := Real.pi_pos
  refine (((isBigO_diagNorm_sub (δ := π / 4) (by positivity)).sup
    (isBigO_diagNorm_sub_outer hδ (Or.inl rfl))).sup
    (isBigO_diagNorm_sub_outer hδ (Or.inr rfl))).mono ?_
  rw [← inf_sup_left, ← inf_sup_left, sup_principal, sup_principal]
  refine inf_le_inf_left _ (principal_mono.2 fun w (hw : |w.im| ≤ 2 * π - δ) => ?_)
  simp only [mem_union, mem_ofPred_eq]
  push_cast
  rcases le_or_gt |w.im| (3 * π / 2 - π / 4) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total 0 w.im with h0 | h0
    · rw [abs_of_nonneg h0] at h hw
      exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos h0] at h hw
      exact Or.inr ⟨by linarith, by linarith⟩

/-! ### The expansion -/

/-- **DLMF 8.11.12** in logarithmic coordinates: for `z = e^w`, the function
`z^{1 - z} e^z Γ(z, z)` equals
`√(π/2) z^{1/2} - 1/3 + √(2π)/24 z^{-1/2} - 4/135 z⁻¹ + √(2π)/576 z^{-3/2} + 8/2835 z⁻²` up to
`O(z^{-5/2})`, as `z → ∞` uniformly in `|ph z| ≤ 2π - δ`. Here `ph z = Im w`, the second argument of
`Γ(z, z)` lies on the sheet given by `w`, and `z^c` is `e^{cw}`. -/
theorem isBigO_exp_mul_upperIncompleteGammaLog_diag_sub {δ : ℝ} (hδ : 0 < δ) :
    (fun w => cexp ((1 - cexp w) * w + cexp w) * upperIncompleteGammaLog (cexp w) w -
      (√(π / 2) * cexp (w / 2) - 1 / 3 + √(2 * π) / 24 * cexp (-(w / 2)) - 4 / 135 * cexp (-w) +
        √(2 * π) / 576 * cexp (-(3 * w / 2)) + 8 / 2835 * cexp (-(2 * w))))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 2 * π - δ}] fun w => cexp (-(5 * w / 2)) := by
  have hpow (n : ℕ) (w : ℂ) : cexp (-(w / 2)) ^ n = cexp (-(n * w / 2)) := by
    rw [← exp_natCast_mul]; ring_nf
  -- both sides in terms of `q = e^{-w/2}`
  refine (isBigO_diagNorm_sub_of_abs_im_le hδ).congr (fun w => ?_) fun w => by simpa using hpow 5 w
  have hq := exp_ne_zero (-(w / 2))
  have h1 : cexp (w / 2) = (cexp (-(w / 2)))⁻¹ := by rw [← exp_neg, neg_neg]
  have h2 : cexp w = (cexp (-(w / 2)) ^ 2)⁻¹ := by rw [hpow, ← exp_neg]; push_cast; ring_nf
  have h3 : cexp (-w) = cexp (-(w / 2)) ^ 2 := by rw [hpow]; push_cast; ring_nf
  have h4 : cexp (-(3 * w / 2)) = cexp (-(w / 2)) ^ 3 := by rw [hpow]; norm_num
  have h5 : cexp (-(2 * w)) = cexp (-(w / 2)) ^ 4 := by rw [hpow]; push_cast; ring_nf
  rw [diagNorm, h1, h3, h4, h5]
  congr 1
  rw [h2, diagSum]
  field_simp

/-- **DLMF 8.11.12 on the principal sheet**: the expansion of `z^{1 - z} e^z Γ(z, z)` as `z → ∞` in
the slit plane, with principal powers. It is uniform up to the cut. -/
theorem isBigO_cpow_mul_exp_mul_upperIncompleteGamma_diag_sub :
    (fun z => z ^ (1 - z) * cexp z * upperIncompleteGamma z z -
      (√(π / 2) * z ^ (1 / 2 : ℂ) - 1 / 3 + √(2 * π) / 24 * z ^ (-(1 / 2) : ℂ) -
        4 / 135 * z⁻¹ + √(2 * π) / 576 * z ^ (-(3 / 2) : ℂ) + 8 / 2835 * (z ^ 2)⁻¹))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 slitPlane] fun z => z ^ (-(5 / 2) : ℂ) := by
  have hlog : Tendsto log (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane)
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 2 * π - π}) := by
    refine tendsto_log_cobounded.inf (tendsto_principal_principal.2 fun z _ => ?_)
    rw [Set.mem_ofPred_eq, log_im]
    linarith [abs_arg_le_pi z]
  have hmem : ∀ᶠ z : ℂ in Bornology.cobounded ℂ ⊓ 𝓟 slitPlane, z ∈ slitPlane :=
    mem_inf_of_right (mem_principal_self _)
  refine ((isBigO_exp_mul_upperIncompleteGammaLog_diag_sub Real.pi_pos).comp_tendsto hlog).congr'
    ?_ ?_
  · filter_upwards [hmem] with z hz
    have hz0 := slitPlane_ne_zero hz
    have h2 : cexp (-(2 * log z)) = (z ^ 2)⁻¹ := by
      rw [exp_neg, ← exp_log hz0, ← exp_natCast_mul, exp_log hz0, Nat.cast_ofNat]
    simp only [Function.comp_apply, cpow_def_of_ne_zero hz0]
    rw [h2, exp_neg (log z), exp_add, exp_log hz0, upperIncompleteGammaLog_log hz]
    ring_nf
  · filter_upwards [hmem] with z hz
    rw [Function.comp_apply, cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    ring_nf

end Complex
