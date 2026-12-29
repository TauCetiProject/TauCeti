/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Sector.RealPart

/-!
# Two-sided complex exponential decay

For a complex rate `a` with positive real part, the function
`x ↦ exp (-(a * |x|))` is little-o of every real power of `|x|` outside compact
subsets of the real line. Its norm is the real exponential with rate `a.re`, so it is at most one
for a nonnegative real part and a nonnegative parameter. In particular an oscillatory exponential
with nonnegative frequency and parameter has norm at most one on the closed upper half-plane. On
the closed left half-plane `Re z ≤ 0` the exponential is `1`-Lipschitz, so
`‖1 - exp (-ζ)‖ ≤ ‖ζ‖` for `0 ≤ ζ.re`.

As `z → ∞` in `ℂ`, `e^{-z} = o(1)` in every closed sector `|arg z| ≤ π/2 - δ` with `δ > 0`, but
not in the open right half-plane `|arg z| < π/2` (DLMF §2.1(i), after 2.1.7). These follow the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`.

## Main results

* `Complex.norm_exp_neg_mul_ofReal`: `‖exp (-(a r))‖ = exp (-(a.re r))` for real `r`.
* `Complex.norm_exp_neg_mul_ofReal_le_one`: `‖exp (-w u)‖ ≤ 1` for `0 ≤ w.re` and `0 ≤ u`.
* `Complex.norm_exp_mul_I_mul_ofReal_mul_le_one`: `‖exp (c i (u z))‖ ≤ 1` for `0 ≤ c`, `0 ≤ u`
  and `0 ≤ z.im`.
* `TauCeti.norm_cexp_neg_mul_lt_one`: `‖exp (-(h : ℂ) * z)‖ < 1` for `h > 0` and `0 < z.re`.
* `TauCeti.cexp_neg_mul_abs_isLittleO_abs_rpow_cocompact`: two-sided decay with a
  complex rate of positive real part.
* `TauCeti.log_pow_mul_cexp_neg_mul_isLittleO_rpow_atTop`: `(ln t)ʲ e^{−zt}` is little-o of every
  real power of `t` as `t → ∞`, for `0 < z.re`.
* `Complex.lipschitzOnWith_exp_setOf_re_nonpos`: `exp` is `1`-Lipschitz on `Re z ≤ 0`.
* `Complex.norm_one_sub_exp_neg_le`: `‖1 - exp (-ζ)‖ ≤ ‖ζ‖` for `0 ≤ ζ.re`.
* `TauCeti.cexp_neg_isLittleO_one_sector`, `TauCeti.not_cexp_neg_isLittleO_one_rightHalfPlane`:
  `e^{-z} = o(1)` as `z → ∞` in `|arg z| ≤ π/2 - δ` with `δ > 0`, and not in `|arg z| < π/2`.
-/

public section

open Filter Asymptotics

/-- For real `r`, the norm of `exp (-(a r))` is the real exponential `exp (-(a.re r))`. -/
theorem Complex.norm_exp_neg_mul_ofReal (a : ℂ) (r : ℝ) :
    ‖Complex.exp (-(a * r))‖ = Real.exp (-(a.re * r)) := by
  simp only [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]

/-- For `0 ≤ w.re`, the norm of `exp (-(w * t))` is nonincreasing in the real variable `t`. -/
theorem Complex.antitone_norm_exp_neg_mul_ofReal {w : ℂ} (hw : 0 ≤ w.re) :
    Antitone (fun t : ℝ ↦ ‖Complex.exp (-(w * t))‖) := by
  intro x y h
  simp only [Complex.norm_exp_neg_mul_ofReal, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h hw)

/-- For `0 ≤ w.re` and `0 ≤ u`, the exponential `exp (-w * u)` has norm at most one. -/
theorem Complex.norm_exp_neg_mul_ofReal_le_one {w : ℂ} (hw : 0 ≤ w.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (-w * u)‖ ≤ 1 := by
  rw [neg_mul, Complex.norm_exp_neg_mul_ofReal, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hw hu

open scoped ComplexOrder in
/-- For `0 ≤ c` in the complex order and nonnegative `u` and imaginary part of `z`,
`exp (c * I * (u * z))` has norm at most one: it is `exp (-w * u)` with `w = -(c * I * z)`, and
`w.re = c.re * z.im`. -/
theorem Complex.norm_exp_mul_I_mul_ofReal_mul_le_one {c z : ℂ} {u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hz : 0 ≤ z.im) :
    ‖Complex.exp (c * Complex.I * (u * z))‖ ≤ 1 := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hc
  have hw : (-(c * Complex.I * z)).re = c.re * z.im := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← him]
    ring
  have hphase : c * Complex.I * (u * z) = -(-(c * Complex.I * z)) * u := by ring
  rw [hphase]
  exact Complex.norm_exp_neg_mul_ofReal_le_one (by rw [hw]; exact mul_nonneg hre hz) hu

/-- On the closed left half-plane `Re z ≤ 0` the exponential is `1`-Lipschitz: its derivative
`exp z` has norm `exp (Re z) ≤ 1` there. -/
theorem Complex.lipschitzOnWith_exp_setOf_re_nonpos :
    LipschitzOnWith 1 Complex.exp {z : ℂ | z.re ≤ 0} :=
  (convex_halfSpace_re_le 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) fun z hz => by
      simpa only [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Complex.norm_exp,
        Real.exp_le_one_iff, Set.mem_ofPred_eq] using hz

/-- On the closed right half-plane, `‖1 - exp (-ζ)‖ ≤ ‖ζ‖`: the case `0`, `-ζ` of
`Complex.lipschitzOnWith_exp_setOf_re_nonpos`. -/
theorem Complex.norm_one_sub_exp_neg_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖1 - Complex.exp (-ζ)‖ ≤ ‖ζ‖ := by
  have h := Complex.lipschitzOnWith_exp_setOf_re_nonpos.norm_sub_le
    (x := 0) (y := -ζ) (by simp) (by simpa using hζ)
  simpa using h

namespace TauCeti

/-- For `h > 0` and `0 < z.re`, the complex exponential `exp (-(h : ℂ) * z)` has norm strictly less
than `1`. -/
theorem norm_cexp_neg_mul_lt_one {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp (-(h : ℂ) * z)‖ < 1 := by
  rw [neg_mul, mul_comm (h : ℂ) z, Complex.norm_exp_neg_mul_ofReal]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hz hh))

/-- **Two-sided complex exponential decay beats every real power.** If a complex rate
has positive real part, then `exp (-(a * |x|))` is little-o of `|x| ^ s` as
`|x|` tends to infinity, for every real `s`.

The real-valued estimate is `exp_neg_mul_abs_isLittleO_abs_rpow_cocompact`.

Adapted from `ForTauCeti/Analysis/Fourier/ExponentialAbs.lean` in
[AIQ-Kitware/aiq-dkps-formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Apache-2.0; copyright 2026 Kitware, Inc.; authors Jon Crall and GPT 5.6 High). -/
theorem cexp_neg_mul_abs_isLittleO_abs_rpow_cocompact
    {a : ℂ} (ha : 0 < a.re) (s : ℝ) :
    (fun x : ℝ => Complex.exp (-(a * |x|)))
      =o[cocompact ℝ] (fun x : ℝ => |x| ^ s) := by
  apply IsLittleO.of_norm_left
  simpa only [Complex.norm_exp_neg_mul_ofReal] using
    (exp_neg_mul_abs_isLittleO_abs_rpow_cocompact ha s)

/-- For a complex rate with positive real part, the kernel `(ln t)ʲ e^{−zt}` is little-o of every
real power of `t` as `t → ∞`. -/
theorem log_pow_mul_cexp_neg_mul_isLittleO_rpow_atTop (j : ℕ) {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    (fun t : ℝ => (Real.log t : ℂ) ^ j * Complex.exp (-(z * t))) =o[atTop] fun t => t ^ r := by
  have hlog : (fun t : ℝ => (Real.log t : ℂ) ^ j) =O[atTop] fun t => t ^ (j : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hl : 0 ≤ Real.log t := Real.log_nonneg ht
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (by linarith) j), one_mul]
    exact pow_le_pow_left₀ hl (Real.log_le_self (by linarith)) j
  have hexp : (fun t : ℝ => Complex.exp (-(z * t))) =o[atTop] fun t => t ^ (r - j) := by
    refine IsLittleO.of_norm_left ?_
    simpa only [Complex.norm_exp_neg_mul_ofReal, neg_mul] using
      isLittleO_exp_neg_mul_rpow_atTop hz (r - j)
  refine (hlog.mul_isLittleO hexp).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Real.rpow_add ht, add_sub_cancel]

section Sector

open Complex
open scoped Topology Real

/-- DLMF §2.1(i), after 2.1.7: `e^{-z} = o(1)` as `z → ∞` in the closed sector
`|arg z| ≤ π/2 - δ`, for every `δ > 0`. -/
theorem cexp_neg_isLittleO_one_sector {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ => exp (-z)) =o[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun _ => (1 : ℂ) := by
  refine (isLittleO_one_iff ℂ).mpr (tendsto_exp_nhds_zero_iff.mpr ?_)
  simp only [neg_re]
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_re_cobounded_inf_principal_abs_arg_le (by linarith : π / 2 - δ < π / 2))

/-- DLMF §2.1(i), after 2.1.7: `e^{-z} = o(1)` fails as `z → ∞` in the open half-plane
`|arg z| < π/2`. Along `z = 1 + it`, `|e^{-z}| = e^{-1}`. -/
theorem not_cexp_neg_isLittleO_one_rightHalfPlane :
    ¬ (fun z : ℂ => exp (-z)) =o[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| < π / 2}]
      fun _ => (1 : ℂ) := by
  intro h
  have ht := tendsto_exp_nhds_zero_iff.mp ((isLittleO_one_iff ℂ).mp h)
  set γ : ℝ → ℂ := fun t => 1 + t * I with hγ
  -- The coordinates of `γ t`, computed once.
  have hre (t : ℝ) : (γ t).re = 1 := by simp [hγ]
  have him (t : ℝ) : (γ t).im = t := by simp [hγ]
  have hγt : Tendsto γ atTop (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| < π / 2}) := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr
      (Eventually.of_forall fun t => abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hre])))⟩
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    calc t ≤ |(γ t).im| := by rw [him]; exact le_abs_self t
      _ ≤ ‖γ t‖ := abs_im_le_norm _
  -- Along `γ` the real part of `-z` is constantly `-1`, which does not tend to `-∞`.
  refine not_tendsto_const_atBot (-1 : ℝ) (atTop : Filter ℝ) ?_
  simpa [Function.comp_def, hre] using ht.comp hγt

end Sector

end TauCeti
