/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Meromorphic.Complex
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Continued
import TauCeti.Analysis.MellinTransform.Muntz
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Mellin pairs with the Riemann zeta function

The Mellin transform `∫₀^∞ x^{s-1} f(x) dx` of the Bose function `1/(e^x - 1)` is `Γ(s) ζ(s)` for
`Re s > 1`. Subtracting the terms of its expansion `1/x - 1/2 + x/12 - ⋯` at `0` moves the strip of
convergence to the left and keeps the value: `1/(e^x - 1) - 1/x` has transform `Γ(s) ζ(s)` for
`0 < Re s < 1` (`TauCeti.hasMellin_one_div_exp_sub_one_sub_inv`), and here the next term is added.
The Fermi function `1/(e^x + 1) = 1/(e^x - 1) - 2/(e^{2x} - 1)` has transform
`(1 - 2^{1-s}) Γ(s) ζ(s)` for `Re s > 0`, `s ≠ 1`. At `s = 1` its transform is `log 2`, while the
formula has the value `0`: there the zero of `1 - 2^{1-s}` meets the pole of `ζ`, and Mathlib's
`riemannZeta` takes a finite value at the pole.

Both are obtained by analytic continuation from the strip `0 < Re s < 1`.

## Main results

* `TauCeti.hasMellin_one_div_exp_sub_one_sub_inv_add_half`: `1/(e^x - 1) - 1/x + 1/2` has Mellin
  transform `Γ(s) ζ(s)` for `-1 < Re s < 0`.
* `TauCeti.hasMellin_one_div_exp_add_one`: `1/(e^x + 1)` has Mellin transform
  `(1 - 2^{1-s}) Γ(s) ζ(s)` for `Re s > 0`, `s ≠ 1`.
* `TauCeti.hasMellin_one_div_exp_add_one_at_one`: at `s = 1` its Mellin transform is `log 2`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (4.1.3), p. 118, and (4.1.5)–(4.1.7), p. 119.
* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (4-7-12), p. 285.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {s : ℂ}

/-! ### The second continuation of the Bose pair -/

/-- `1/(e^x - 1) - 1/x = O(1/x)` as `x → ∞`. -/
private theorem isBigO_one_div_exp_sub_one_sub_inv_atTop :
    (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ)) =O[atTop] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
  have h : (fun x : ℝ ↦ (Real.exp x - 1)⁻¹ - x⁻¹) =O[atTop] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
    refine (Real.isBigO_inv_exp_sub_one.trans ?_).sub ?_
    · simpa using (isLittleO_exp_neg_mul_rpow_atTop one_pos (-1)).isBigO
    · simpa only [Real.rpow_neg_one] using isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop
  refine (isBigO_ofReal_left.mpr h).congr_left fun x ↦ ?_
  push_cast
  rw [one_div, one_div]

/-- The remainder of `1/(e^x - 1) - 1/x` after the constant term `-1/2` is `O(x)` as `x → 0+`. -/
private theorem isBigO_one_div_exp_sub_one_sub_inv_nhdsGT_zero :
    (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ) -
      ∑ k ∈ Finset.range 1, (x : ℂ) ^ (k : ℂ) • (-1 / 2 : ℂ)) =O[𝓝[>] 0]
        fun x : ℝ ↦ (x : ℂ) ^ ((1 : ℕ) : ℂ) := by
  have h := isBigO_ofReal_left.mpr (Real.isBigO_one_div_sub_one_div_exp_sub_one_sub_half_nhdsNE_zero
    |>.mono (nhdsGT_le_nhdsNE 0)).neg_left
  refine (isBigO_ofReal_right.mpr h).congr (fun x ↦ ?_) fun x ↦ by simp
  push_cast
  simp only [Finset.sum_range_one, Nat.cast_zero, cpow_zero, one_smul]
  ring

/-- `Γ ζ` continues the Mellin transform of `1/(e^x - 1) - 1/x` from `0 < Re s < 1` to
`-1 < Re s < 0`. -/
private theorem mellinContAtZero_one_div_exp_sub_one_sub_inv (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    mellinContAtZero (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ)) (fun _ ↦ -1 / 2)
      (fun k ↦ (k : ℂ)) 1 s = Gamma s * riemannZeta s := by
  set h : ℝ → ℂ := fun x ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ)
  set G := mellinContAtZero h (fun _ ↦ -1 / 2) (fun k ↦ (k : ℂ)) 1
  have hloc : LocallyIntegrableOn h (Ioi 0) := (hasMellin_one_div_exp_sub_one_sub_inv (s := 1 / 2)
    (by norm_num) (by norm_num)).1.locallyIntegrableOn
  have hG (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) : G z = Gamma z * riemannZeta z := by
    have hz' := hasMellin_one_div_exp_sub_one_sub_inv hz.1 hz.2
    rw [← hz'.2, ← mellinContAtZero_zero_eq_mellin hz'.1]
    exact mellinContAtZero_succ (by simpa [h] using hz'.1.mono_set Ioc_subset_Ioi_self)
      (Or.inr (by simpa using hz.1))
  have hstrip (a : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hreg := differentiableOn_mellinContAtZero_sub_sum hloc
    isBigO_one_div_exp_sub_one_sub_inv_nhdsGT_zero isBigO_one_div_exp_sub_one_sub_inv_atTop
  rw [Nat.cast_one, one_re] at hreg
  have hGm : MeromorphicOn G {z | -1 < z.re ∧ z.re < 1} := fun z hz ↦ by
    have hpole : MeromorphicAt (fun z ↦ ∑ k ∈ Finset.range 1, (z + (k : ℂ))⁻¹ • (-1 / 2 : ℂ)) z :=
      MeromorphicAt.fun_sum fun k _ ↦
        ((MeromorphicAt.id z).fun_add (.const _ z)).fun_inv.fun_smul (.const _ z)
    simpa only [sub_add_cancel] using
      (hreg.analyticAt ((hstrip (-1)).mem_nhds hz)).meromorphicAt.fun_add hpole
  refine hGm.eq_of_isPreconnected (x := 1 / 2) (g := fun z ↦ Gamma z * riemannZeta z)
    (fun z _ ↦ (MeromorphicOn.Gamma z (mem_univ z)).fun_mul (meromorphic_riemannZeta z))
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected
    (by norm_num) ⟨hs₀, hs₁.trans one_pos⟩ (eventually_nhdsWithin_of_eventually_nhds <|
      eventually_of_mem ((hstrip 0).mem_nhds (by norm_num)) hG) ?_ ?_
  · refine (differentiableAt_mellinContAtZero hloc isBigO_one_div_exp_sub_one_sub_inv_nhdsGT_zero
      isBigO_one_div_exp_sub_one_sub_inv_atTop (by simpa using hs₀) (hs₁.trans one_pos)
      fun k hk h0 ↦ ?_).continuousAt
    rw [Nat.lt_one_iff.mp hk, Nat.cast_zero, add_zero] at h0
    simp [h0] at hs₁
  · have hz1 : s ≠ 1 := fun h ↦ absurd hs₁ (by simp [h])
    refine ((differentiableAt_Gamma s fun m hm ↦ ?_).mul
      (differentiableAt_riemannZeta hz1)).continuousAt
    rw [hm, neg_re, natCast_re] at hs₀ hs₁
    have h0 : 0 < m := by exact_mod_cast neg_lt_zero.mp hs₁
    have h1 : m < 1 := by exact_mod_cast neg_lt_neg_iff.mp hs₀
    lia

/-- **Second continuation of the Bose pair.** For `-1 < Re s < 0`, the Mellin transform of
`1/(e^x - 1) - 1/x + 1/2` converges absolutely and is `Γ(s) ζ(s)`. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv_add_half (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) - 1) - 1 / (x : ℂ) + 1 / 2) s
      (Gamma s * riemannZeta s) := by
  have hloc := (hasMellin_one_div_exp_sub_one_sub_inv (s := 1 / 2)
    (by norm_num) (by norm_num)).1.locallyIntegrableOn
  rw [← mellinContAtZero_one_div_exp_sub_one_sub_inv hs₀ hs₁]
  refine (hasMellin_congr fun x _ ↦ ?_).mp (hasMellin_sub_sum_mellinContAtZero
    (integrableOn_Ioc_cpow_smul_of_isBigO
      (hloc.sub (locallyIntegrableOn_sum_cpow_smul (fun k ↦ (k : ℂ)) (fun _ ↦ -1 / 2) 1))
      (isBigO_one_div_exp_sub_one_sub_inv_nhdsGT_zero.trans_ofReal_cpow_rpow
        eventually_mem_nhdsWithin (by simp)) hs₀)
    (integrableOn_Ioi_cpow_smul_of_isBigO hloc isBigO_one_div_exp_sub_one_sub_inv_atTop
      (hs₁.trans one_pos)) fun k hk ↦ by simpa [Nat.lt_one_iff.mp hk] using hs₁)
  simp only [Finset.sum_range_one, Nat.cast_zero, cpow_zero, one_smul]
  ring

/-! ### The Fermi pair -/

/-- The Fermi pair on the strip `0 < Re s < 1`. -/
private theorem hasMellin_one_div_exp_add_one_of_re_lt_one (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) s
      ((1 - 2 ^ (1 - s)) * Gamma s * riemannZeta s) := by
  have h := hasMellin_one_div_exp_sub_one_sub_inv hs₀ hs₁
  have h2 := h.comp_mul_right two_pos
  have h2' := hasMellin_const_smul h2.1 (2 : ℂ)
  have hd := hasMellin_sub h.1 h2'.1
  rw [h.2, h2'.2, h2.2] at hd
  have hval : Gamma s * riemannZeta s - (2 : ℂ) • ((2 : ℝ) : ℂ) ^ (-s) •
      (Gamma s * riemannZeta s) = (1 - 2 ^ (1 - s)) * Gamma s * riemannZeta s := by
    rw [sub_eq_add_neg 1 s, cpow_add _ _ two_ne_zero, cpow_one, ofReal_ofNat, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hval] at hd
  refine (hasMellin_congr fun x (hx : 0 < x) ↦ ?_).mp hd
  -- `1/(E - 1) - 2/(E^2 - 1) = 1/(E + 1)` with `E = e^x`, and the terms `1/x` cancel.
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1 : (Real.exp x : ℂ) - 1 ≠ 0 := by exact_mod_cast Real.exp_sub_one_ne_zero hx.ne'
  have h2 : (Real.exp x : ℂ) + 1 ≠ 0 := by
    exact_mod_cast ((Real.exp_pos x).trans (lt_add_one _)).ne'
  have h3 : (Real.exp (x * 2) : ℂ) - 1 = ((Real.exp x : ℂ) - 1) * ((Real.exp x : ℂ) + 1) := by
    rw [Real.exp_mul, Real.rpow_ofNat]
    push_cast
    ring
  rw [h3, ofReal_mul, ofReal_ofNat, smul_eq_mul]
  field_simp
  ring

/-- `1/(e^x + 1)` is locally integrable on `(0, ∞)`. -/
private theorem locallyIntegrableOn_one_div_exp_add_one :
    LocallyIntegrableOn (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) (Ioi 0) :=
  (hasMellin_one_div_exp_add_one_of_re_lt_one (s := 1 / 2) (by norm_num)
    (by norm_num)).1.locallyIntegrableOn

/-- `‖1/(e^x + 1)‖ ≤ e^{-x}`. -/
private theorem norm_one_div_exp_add_one_le (x : ℝ) :
    ‖1 / ((Real.exp x : ℂ) + 1)‖ ≤ Real.exp (-x) := by
  have h : 1 / ((Real.exp x : ℂ) + 1) = ((Real.exp x + 1)⁻¹ : ℝ) := by push_cast; ring
  rw [h, norm_real, Real.norm_of_nonneg (by positivity), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos x) (by linarith)

private theorem isBigO_one_div_exp_add_one_atTop :
    (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) =O[atTop] fun x ↦ Real.exp (-1 * x) :=
  .of_bound 1 <| .of_forall fun x ↦ by
    simpa [abs_of_pos (Real.exp_pos _)] using norm_one_div_exp_add_one_le x

private theorem isBigO_one_div_exp_add_one_nhdsGT_zero :
    (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) =O[𝓝[>] 0] fun x ↦ x ^ (-(0 : ℝ)) :=
  .of_bound 1 <| eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by
    simpa using (norm_one_div_exp_add_one_le x).trans (Real.exp_le_one_iff.mpr (by linarith))

private theorem differentiableAt_mellin_one_div_exp_add_one (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp one_pos locallyIntegrableOn_one_div_exp_add_one
    isBigO_one_div_exp_add_one_atTop isBigO_one_div_exp_add_one_nhdsGT_zero hs

private theorem mellinConvergent_one_div_exp_add_one (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) s :=
  mellinConvergent_of_isBigO_rpow_exp one_pos locallyIntegrableOn_one_div_exp_add_one
    isBigO_one_div_exp_add_one_atTop isBigO_one_div_exp_add_one_nhdsGT_zero hs

/-- **The Fermi pair.** For `Re s > 0` and `s ≠ 1`, the Mellin transform of `1/(e^x + 1)` converges
absolutely and is `(1 - 2^{1-s}) Γ(s) ζ(s)`. -/
theorem hasMellin_one_div_exp_add_one (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    HasMellin (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) s
      ((1 - 2 ^ (1 - s)) * Gamma s * riemannZeta s) := by
  refine ⟨mellinConvergent_one_div_exp_add_one hs, ?_⟩
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hfac : Differentiable ℂ fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z) := by fun_prop (disch := norm_num)
  refine MeromorphicOn.eq_of_isPreconnected (x := 1 / 2) (U := {z | 0 < z.re})
    (g := fun z ↦ (1 - 2 ^ (1 - z)) * Gamma z * riemannZeta z)
    (fun z hz ↦ (DifferentiableOn.analyticAt (fun w hw ↦
      (differentiableAt_mellin_one_div_exp_add_one hw).differentiableWithinAt)
      (hopen.mem_nhds hz)).meromorphicAt)
    (fun z _ ↦ ((hfac.analyticAt z).meromorphicAt.fun_mul (MeromorphicOn.Gamma z
      (mem_univ z))).fun_mul (meromorphic_riemannZeta z))
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num) hs
    (eventually_nhdsWithin_of_eventually_nhds <| eventually_of_mem
      ((hopen.inter (isOpen_lt continuous_re continuous_const)).mem_nhds (by norm_num))
      fun z hz ↦ (hasMellin_one_div_exp_add_one_of_re_lt_one hz.1 hz.2).2)
    (differentiableAt_mellin_one_div_exp_add_one hs).continuousAt ?_
  exact (((hfac s).mul (hasDerivAt_Gamma_of_re_pos hs).differentiableAt).mul
    (differentiableAt_riemannZeta hs₁)).continuousAt

/-- The exceptional point `s = 1` of the Fermi pair: the Mellin transform of `1/(e^x + 1)` at `1`,
that is `∫₀^∞ dx/(e^x + 1)`, converges absolutely and is `log 2`. -/
theorem hasMellin_one_div_exp_add_one_at_one :
    HasMellin (fun x : ℝ ↦ 1 / ((Real.exp x : ℂ) + 1)) 1 (Real.log 2) := by
  have h1 : 0 < (1 : ℂ).re := one_pos
  refine ⟨mellinConvergent_one_div_exp_add_one h1, ?_⟩
  -- The transform is continuous at `1`, where `(1 - 2^{1-z}) Γ(z) ζ(z)` has the limit `log 2`.
  refine tendsto_nhds_unique
    (((differentiableAt_mellin_one_div_exp_add_one h1).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] (1 : ℂ)) _) ?_
  have hder : HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2) 1 := by
    have h := (((hasDerivAt_id (1 : ℂ)).const_sub 1).const_cpow (c := 2)
      (Or.inl two_ne_zero)).const_sub 1
    simpa [ofReal_log] using h
  have hG : Tendsto Gamma (𝓝[≠] 1) (𝓝 1) := by
    simpa using (hasDerivAt_Gamma_of_re_pos h1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := ((hasDerivAt_iff_tendsto_slope.mp hder).mul hG).mul riemannZeta_residue_one
  rw [mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_const continuous_re).mem_nhds h1)] with z hz hz0
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [(hasMellin_one_div_exp_add_one hz0 hz).2, slope_def_field, sub_self, cpow_zero, sub_self,
    sub_zero]
  field_simp

end TauCeti
