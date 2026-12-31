/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Airy.Connection
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.FourthRoot

/-!
# The Airy functions at the two ends of the real axis

This file gives the leading asymptotic forms of `Ai′`, `Bi` and `Bi′` at `+∞` and of the two modulus
functions at `−∞`. Write `ζ = (2/3) x^{3/2}`. As `x → +∞`,

`Ai′(x) ∼ −x^{1/4} e^{−ζ}/(2√π)`,  `Bi(x) ∼ e^{ζ}/(√π x^{1/4})`,  `Bi′(x) ∼ x^{1/4} e^{ζ}/√π`,

which complete `Real.isEquivalent_airyAi`, and as `x → −∞` the modulus functions
`M = (Ai² + Bi²)^{1/2}` and `N = (Ai′² + Bi′²)^{1/2}` satisfy

`M(x) ∼ π^{−1/2} |x|^{−1/4}`,  `N(x) ∼ π^{−1/2} |x|^{1/4}`.

All of them come from the expansions of `Ai` and `Ai′` in the sectors `|arg z| ≤ π − δ`, read
along a ray `z = x e^{iθ}`: the rays `θ = ±2π/3` give `Bi` and `Bi′`, by the connection formulas,
and the ray `θ = −π/3` gives `Ai − i Bi` on the negative axis, whose absolute value is `M`.

## Main results

* `TauCeti.tendsto_airyAi_ray`, `TauCeti.tendsto_deriv_airyAi_ray`: the leading behaviour of `Ai`
  and `Ai′`, with its phase, along every ray `arg z = θ` with `|θ| < π`.
* `Real.isEquivalent_deriv_airyAi`, `Real.isEquivalent_airyBi`, `Real.isEquivalent_deriv_airyBi`:
  the leading forms at `+∞`.
* `Real.isEquivalent_airyModulus_atBot`, `Real.isEquivalent_airyDerivModulus_atBot`: the leading
  forms of the modulus functions at `−∞`.
* `Real.tendsto_pi_mul_sqrt_abs_mul_airyModulus_sq_atBot`: `π |x|^{1/2} M(x)² → 1` at `−∞`.

## References

* NIST Digital Library of Mathematical Functions, §§9.7(ii), 9.8(iv), <https://dlmf.nist.gov/9.7>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 11, §§1–2.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter Topology
open scoped Real

namespace TauCeti

/-! ### Leading behaviour along a ray -/

/-- A function with an expansion in powers of `ζ⁻¹ = ((2/3) z^{3/2})⁻¹` and leading coefficient
`1` in a sector tends to `1` there. -/
private theorem tendsto_one_of_hasAsymptoticExpansion {δ : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : a 0 = 1)
    (hF : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ k)⁻¹) a F) :
    Tendsto F (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) (𝓝 1) := by
  rw [← ha]
  refine (hF.congr_scale fun k ↦ .of_forall fun z ↦ (inv_pow _ k).symm).tendsto_coeff_zero_of_pow
    (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  simpa using ((tendsto_norm_rpow_cobounded (E := ℂ) (a := -(3 / 2)) (by norm_num)).const_mul
    (3 / 2)).mono_left inf_le_left |>.congr fun z ↦ by
      simpa using (norm_inv_two_thirds_mul_cpow_three_halves_pow z 1).symm

/-- The quarter power along the ray `arg z = θ`, with the real power of `x`. -/
private theorem ray_cpow_one_div_four {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Set.Ioc (-π) π) :
    ((x : ℂ) * cexp (θ * I)) ^ (1 / 4 : ℂ) = (x ^ (1 / 4 : ℝ) : ℝ) * cexp (θ / 4 * I) := by
  rw [ofReal_mul_exp_mul_I_cpow hx hθ, ofReal_cpow hx]
  push_cast
  ring_nf

/-- **Leading behaviour of `Ai` along a ray** (DLMF 9.7.5 with one term): for `|θ| < π` and
`z = x e^{iθ}`, `2 √π z^{1/4} e^{ζ} Ai(z) → 1` as `x → ∞`, where `z^{1/4} = x^{1/4} e^{iθ/4}` and
`ζ = (2/3) z^{3/2} = (2/3) x^{3/2} e^{3iθ/2}`. -/
theorem tendsto_airyAi_ray {θ : ℝ} (hθ : |θ| < π) :
    Tendsto (fun x : ℝ ↦ 2 * √π * ((x ^ (1 / 4 : ℝ) : ℝ) * cexp (θ / 4 * I)) *
      cexp (Real.airyZeta x * cexp (3 * θ / 2 * I)) * airyAi (x * cexp (θ * I))) atTop (𝓝 1) := by
  have h := (tendsto_one_of_hasAsymptoticExpansion (by simp)
    (hasAsymptoticExpansion_airyAi (sub_pos.2 hθ))).comp
      (tendsto_ofReal_mul_exp_mul_I_cobounded_sector (θ := θ) (by linarith))
  have hθ' : θ ∈ Set.Ioc (-π) π := ⟨(abs_lt.1 hθ).1, (abs_lt.1 hθ).2.le⟩
  refine h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  rw [Function.comp_apply, ray_cpow_one_div_four hx.le hθ',
    two_thirds_mul_ofReal_mul_exp_mul_I_cpow_three_halves hx.le hθ']

/-- **Leading behaviour of `Ai′` along a ray** (DLMF 9.7.6 with one term): for `|θ| < π` and
`z = x e^{iθ}`, `−2 √π z^{−1/4} e^{ζ} Ai′(z) → 1` as `x → ∞`, where `z^{1/4} = x^{1/4} e^{iθ/4}`
and `ζ = (2/3) z^{3/2} = (2/3) x^{3/2} e^{3iθ/2}`. -/
theorem tendsto_deriv_airyAi_ray {θ : ℝ} (hθ : |θ| < π) :
    Tendsto (fun x : ℝ ↦ -(2 * √π * cexp (Real.airyZeta x * cexp (3 * θ / 2 * I)) *
      deriv airyAi (x * cexp (θ * I)) / ((x ^ (1 / 4 : ℝ) : ℝ) * cexp (θ / 4 * I))))
      atTop (𝓝 1) := by
  have h := (tendsto_one_of_hasAsymptoticExpansion (by simp)
    (hasAsymptoticExpansion_deriv_airyAi (sub_pos.2 hθ))).comp
      (tendsto_ofReal_mul_exp_mul_I_cobounded_sector (θ := θ) (by linarith))
  have hθ' : θ ∈ Set.Ioc (-π) π := ⟨(abs_lt.1 hθ).1, (abs_lt.1 hθ).2.le⟩
  refine h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  rw [Function.comp_apply, ray_cpow_one_div_four hx.le hθ',
    two_thirds_mul_ofReal_mul_exp_mul_I_cpow_three_halves hx.le hθ']

/-! ### The positive axis -/

/-- The rays `arg z = ±2π/3` lie in the open sector `|arg z| < π`. -/
private theorem abs_two_pi_div_three_lt : |2 * π / 3| < π := by
  rw [abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- The exponentials that occur on the rays `arg z = ±2π/3`. -/
private theorem rotation_exponents :
    cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) ∧
    cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(2 * π * I / 3)) ∧
    cexp (((2 * π / 3 : ℝ) : ℂ) / 4 * I) = cexp (π * I / 6) ∧
    cexp (((-(2 * π / 3) : ℝ) : ℂ) / 4 * I) = cexp (-(π * I / 6)) ∧
    cexp (3 * ((2 * π / 3 : ℝ) : ℂ) / 2 * I) = -1 ∧
    cexp (3 * ((-(2 * π / 3) : ℝ) : ℂ) / 2 * I) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; ring_nf
  · push_cast; ring_nf
  · push_cast; ring_nf
  · push_cast; ring_nf
  · rw [← exp_pi_mul_I]; push_cast; ring_nf
  · rw [← exp_neg_pi_mul_I]; push_cast; ring_nf

/-- **Leading behaviour of `Ai′` on the positive axis** (DLMF 9.7.6 with one term): as `x → ∞`,
`Ai′(x) ∼ −x^{1/4} e^{−ζ}/(2√π)` with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_deriv_airyAi :
    deriv Real.airyAi ~[atTop]
      fun x ↦ -(x ^ (1 / 4 : ℝ) * Real.exp (-Real.airyZeta x) / (2 * √π)) := by
  refine isEquivalent_of_tendsto_one ?_
  have h := tendsto_deriv_airyAi_ray (θ := 0) (by simpa using Real.pi_pos)
  rw [← tendsto_ofReal_iff]
  refine h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  have hx4 : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [ofReal_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero, mul_one, Pi.div_apply,
    ofReal_div, ofReal_neg, ofReal_mul, Real.ofReal_deriv_real_airyAi, ofReal_exp, Complex.exp_neg,
    ofReal_ofNat]
  field_simp

/-- **Leading behaviour of `Bi` on the positive axis** (DLMF 9.7.7 with one term): as `x → ∞`,
`Bi(x) ∼ e^{ζ}/(√π x^{1/4})` with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_airyBi :
    Real.airyBi ~[atTop] fun x ↦ Real.exp (Real.airyZeta x) / (√π * x ^ (1 / 4 : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  have h := ((tendsto_airyAi_ray (θ := 2 * π / 3) abs_two_pi_div_three_lt).add
    (tendsto_airyAi_ray (θ := -(2 * π / 3)) (by simpa using abs_two_pi_div_three_lt))).div_const 2
  rw [← tendsto_ofReal_iff]
  refine (h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)).trans_eq (by norm_num)
  have hx4 : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [rotation_exponents]
  simp only [Pi.div_apply, ofReal_div, ofReal_mul, Real.ofReal_real_airyBi, ofReal_exp,
    airyBi_eq_airyAi_rotations, mul_neg_one, Complex.exp_neg]
  field_simp
  ring

/-- **Leading behaviour of `Bi′` on the positive axis** (DLMF 9.7.8 with one term): as `x → ∞`,
`Bi′(x) ∼ x^{1/4} e^{ζ}/√π` with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_deriv_airyBi :
    deriv Real.airyBi ~[atTop] fun x ↦ x ^ (1 / 4 : ℝ) * Real.exp (Real.airyZeta x) / √π := by
  refine isEquivalent_of_tendsto_one ?_
  have h := ((tendsto_deriv_airyAi_ray (θ := 2 * π / 3) abs_two_pi_div_three_lt).add
    (tendsto_deriv_airyAi_ray (θ := -(2 * π / 3))
      (by simpa using abs_two_pi_div_three_lt))).div_const 2
  rw [← tendsto_ofReal_iff]
  refine (h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)).trans_eq (by norm_num)
  have hx4 : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h6 : cexp (5 * π * I / 6) = -(cexp (π * I / 6))⁻¹ := by
    rw [← Complex.exp_neg, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add]
    ring_nf
  have h6' : cexp (-(5 * π * I / 6)) = -cexp (π * I / 6) := by
    rw [Complex.exp_neg, h6, inv_neg, inv_inv]
  simp only [rotation_exponents]
  simp only [Pi.div_apply, ofReal_div, ofReal_mul, Real.ofReal_deriv_real_airyBi, ofReal_exp,
    deriv_airyBi_eq_deriv_airyAi_rotations, mul_neg_one, h6, h6', Complex.exp_neg]
  field_simp
  ring

/-! ### The modulus functions on the negative axis -/

/-- The point `−x` rotated by `2π/3` lies on the ray `arg z = −π/3`. -/
private theorem neg_mul_exp_eq_ray (x : ℝ) :
    ((-x : ℝ) : ℂ) * cexp (2 * π * I / 3) = x * cexp ((-(π / 3) : ℝ) * I) := by
  rw [ofReal_neg, neg_mul, ← mul_neg, neg_exp_two_pi_mul_I_div_three]
  push_cast
  ring_nf

/-- The ray `arg z = −π/3` lies in the open sector `|arg z| < π`. -/
private theorem abs_neg_pi_div_three_lt : |-(π / 3)| < π := by
  rw [abs_neg, abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- On the ray `arg z = −π/3` the exponential `e^ζ` has absolute value `1`. -/
private theorem norm_cexp_airyZeta_ray (x : ℝ) :
    ‖cexp (Real.airyZeta x * cexp (3 * (-(π / 3) : ℝ) / 2 * I))‖ = 1 := by
  rw [show (3 * (-(π / 3) : ℝ) / 2 * I : ℂ) = -π / 2 * I by push_cast; ring,
    exp_neg_pi_div_two_mul_I, show (Real.airyZeta x * -I : ℂ) = (-Real.airyZeta x : ℝ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]

/-- The factor `e^{iθ/4}` of the quarter power has absolute value `1`. -/
private theorem norm_cexp_ray_div_four (θ : ℝ) : ‖cexp (θ / 4 * I)‖ = 1 := by
  exact_mod_cast norm_exp_ofReal_mul_I (θ / 4)

/-- **Leading behaviour of the modulus at `−∞`** (DLMF 9.8.20 with one term):
`M(x) ∼ π^{−1/2} |x|^{−1/4}`. -/
theorem _root_.Real.isEquivalent_airyModulus_atBot :
    Real.airyModulus ~[atBot] fun x ↦ (√π)⁻¹ * (-x) ^ (-(1 / 4 : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_airyAi_ray abs_neg_pi_div_three_lt).norm.comp tendsto_neg_atBot_atTop
  rw [norm_one] at h
  refine h.congr' ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
  have hx' : 0 < -x := neg_pos.2 hx
  have hπ : 0 < √π := by positivity
  have hx4 : 0 < (-x) ^ (1 / 4 : ℝ) := by positivity
  have hexp : ‖cexp (π * I / 3)‖ = 1 := by simp [Complex.norm_exp]
  have hM : ‖((Real.airyAi x : ℝ) : ℂ) - I * (Real.airyBi x : ℝ)‖ = Real.airyModulus x := by
    simpa [sub_eq_add_neg, mul_comm, Real.airyModulus_def] using
      norm_add_mul_I (Real.airyAi x) (-Real.airyBi x)
  rw [Function.comp_apply, ← neg_mul_exp_eq_ray, neg_neg,
    airyAi_mul_exp_two_pi_mul_I_div_three, ← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi]
  simp only [norm_mul, hM, norm_cexp_airyZeta_ray, norm_cexp_ray_div_four, norm_real,
    Real.norm_of_nonneg hπ.le, Real.norm_of_nonneg hx4.le,
    hexp, Pi.div_apply, Real.rpow_neg hx'.le]
  norm_num
  field_simp

/-- `π |x|^{1/2} M(x)² → 1` as `x → −∞`, the square of the leading form of the modulus. -/
theorem _root_.Real.tendsto_pi_mul_sqrt_abs_mul_airyModulus_sq_atBot :
    Tendsto (fun x ↦ π * √|x| * Real.airyModulus x ^ 2) atBot (𝓝 1) := by
  have h := ((isEquivalent_iff_tendsto_one ((eventually_lt_atBot 0).mono fun x hx ↦ by
    have : 0 < -x := neg_pos.2 hx
    positivity)).1 Real.isEquivalent_airyModulus_atBot).pow 2
  rw [one_pow] at h
  refine h.congr' ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
  have hx' : 0 < -x := neg_pos.2 hx
  simp only [Pi.div_apply, div_pow, mul_pow, inv_pow, Real.rpow_neg hx'.le,
    Real.rpow_one_div_four_sq hx'.le, Real.sq_sqrt Real.pi_pos.le, abs_of_neg hx]
  field_simp

/-- **Leading behaviour of the modulus of the derivatives at `−∞`** (DLMF 9.8.21 with one term):
`N(x) ∼ π^{−1/2} |x|^{1/4}`. -/
theorem _root_.Real.isEquivalent_airyDerivModulus_atBot :
    Real.airyDerivModulus ~[atBot] fun x ↦ (√π)⁻¹ * (-x) ^ (1 / 4 : ℝ) := by
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_deriv_airyAi_ray abs_neg_pi_div_three_lt).norm.comp tendsto_neg_atBot_atTop
  rw [norm_one] at h
  refine h.congr' ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
  have hx' : 0 < -x := neg_pos.2 hx
  have hπ : 0 < √π := by positivity
  have hx4 : 0 < (-x) ^ (1 / 4 : ℝ) := by positivity
  have hexp : ‖cexp (-(π * I / 3))‖ = 1 := by simp [Complex.norm_exp]
  have hM : ‖((deriv Real.airyAi x : ℝ) : ℂ) - I * (deriv Real.airyBi x : ℝ)‖ =
      Real.airyDerivModulus x := by
    simpa [sub_eq_add_neg, mul_comm, Real.airyDerivModulus_def] using
      norm_add_mul_I (deriv Real.airyAi x) (-deriv Real.airyBi x)
  rw [Function.comp_apply, ← neg_mul_exp_eq_ray, neg_neg,
    deriv_airyAi_mul_exp_two_pi_mul_I_div_three, ← Real.ofReal_deriv_real_airyAi,
    ← Real.ofReal_deriv_real_airyBi]
  simp only [norm_neg, norm_div, norm_mul, hM, norm_cexp_airyZeta_ray,
    norm_cexp_ray_div_four, norm_real, Real.norm_of_nonneg hπ.le,
    Real.norm_of_nonneg hx4.le, hexp, Pi.div_apply]
  norm_num
  field_simp

end TauCeti
