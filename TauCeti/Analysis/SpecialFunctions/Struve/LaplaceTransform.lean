/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.IntervalIntegral
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexInvQuadratic
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Laplace transforms of the Struve functions of orders zero and one

With principal square roots and logarithms, the Struve functions `𝐇₀`, `𝐇₁` have the Laplace
transforms (DLMF 11.7.13–11.7.14), for `Re a > 0`,

`∫₀^∞ e^{−at} 𝐇₀(t) dt = (2/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`,
`∫₀^∞ e^{−at} 𝐇₁(t) dt = 2/(πa) − (2a/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`,

and the modified Struve functions `𝐋₀`, `𝐋₁` have the Laplace transforms (DLMF 11.7.15–11.7.16),
for `Re a > 1`,

`∫₀^∞ e^{−at} 𝐋₀(t) dt = (2/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2})`,
`∫₀^∞ e^{−at} 𝐋₁(t) dt = (2a/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2}) − 2/(πa)`.

All four integrals converge absolutely, and they are stated with `TauCeti.HasLaplace`. The
transforms of `𝐇₀` and `𝐋₀` follow from Poisson's integrals
`𝐇₀(t) = (2/π) ∫₀¹ (1 − s²)^{−1/2} sin(ts) ds` and the same with `sinh` for `𝐋₀`, by Fubini's
theorem, the exponential transform (`TauCeti.hasLaplace_cexp_mul`), the substitution
`s = cos θ`, `u = sin θ`, and the elementary integrals of `1/(1 + a² − u²)` and `1/(a² − 1 + u²)`
over the unit interval
(`Complex.integral_inv_sq_add_one_sub_sq`, `Complex.integral_inv_sq_add_sq_of_re_ne_zero`).
The transforms of `𝐇₁` and `𝐋₁` follow from `𝐇₀′ = 2/π − 𝐇₁` and `𝐋₀′ = 2/π + 𝐋₁` by the rule
for the transform of a derivative. In the last two formulas `arctan((a² − 1)^{−1/2})` replaces
DLMF's `arcsin(1/a)`: Mathlib has the principal complex arctangent but no complex arcsine.

## Main results

* `Complex.hasLaplace_struveH_zero`, `Complex.hasLaplace_struveH_one`: DLMF 11.7.13–11.7.14.
* `Complex.hasLaplace_struveL_zero`, `Complex.hasLaplace_struveL_one`: DLMF 11.7.15–11.7.16.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/IntegralRelations.lean` (`hasIntegralAtTop_exp_mul_struveH_zero`,
`hasIntegralAtTop_exp_mul_struveH_one`, `hasIntegralAtTop_exp_mul_struveL_zero`,
`hasIntegralAtTop_exp_mul_struveL_one`,
`integral_recip_one_add_sq_sub_sq`, `integral_recip_sq_sub_one_add_sq_arctan`) and
`DLMF/Struve/Representations/Mellin.lean` (`laplace_poissonWeight`, `laplace_sin_mul`,
`laplace_sinh_mul`).

## References

* *NIST Digital Library of Mathematical Functions*, §11.7(iv), <https://dlmf.nist.gov/11.7.iv>,
  equations 11.7.13–11.7.16.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  Academic Press, 2007, 6.821.3–6.821.4, p. 762.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped Real

namespace Complex

/-! ### Growth of the order-one Poisson integrals -/

/-- The order-one Poisson prefactor contributes a factor of `x`, which can be absorbed
by increasing the exponential growth rate from `β` to any `σ > β`. -/
private theorem exists_norm_poisson_one_le {β σ : ℝ} (h : β < σ) :
    ∃ C : ℝ, ∀ {x : ℝ} {k : ℝ → ℂ}, 0 ≤ x → (∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ Real.exp (β * x)) →
      ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ) * ((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2) * k t‖ ≤ C * Real.exp (σ * x) := by
  set w : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2)
  refine ⟨‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * (∫ t in (0 : ℝ)..1, ‖w t‖) / (σ - β),
    fun {x k} hx hM => ?_⟩
  have hw : IntervalIntegrable w volume 0 1 :=
    intervalIntegrable_one_sub_sq_cpow (s := (1 : ℂ) - 1 / 2) (by norm_num)
  have hint : ‖∫ t in (0 : ℝ)..1, w t * k t‖ ≤ Real.exp (β * x) * ∫ t in (0 : ℝ)..1, ‖w t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) (hw.norm.const_mul _)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  have hσ : 0 < σ - β := sub_pos.mpr h
  have hx' : x ≤ Real.exp ((σ - β) * x) / (σ - β) := by
    rw [le_div_iff₀ hσ, mul_comm]
    linarith [Real.add_one_le_exp ((σ - β) * x)]
  have hw' : 0 ≤ ∫ t in (0 : ℝ)..1, ‖w t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have h2 : ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ)‖ = x := by
    rw [cpow_one, mul_div_cancel₀ _ two_ne_zero, norm_real, Real.norm_of_nonneg hx]
  rw [norm_mul, norm_mul, h2]
  calc x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * ‖∫ t in (0 : ℝ)..1, w t * k t‖
      ≤ x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * (Real.exp (β * x) * ∫ t in (0 : ℝ)..1, ‖w t‖) := by
        gcongr
    _ ≤ Real.exp ((σ - β) * x) / (σ - β) * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ *
        (Real.exp (β * x) * ∫ t in (0 : ℝ)..1, ‖w t‖) := by gcongr
    _ = _ := by
      rw [sub_mul, Real.exp_sub]
      field_simp

/-! ### Fubini's theorem and the substitution -/

/-- For the order-zero kernels `k(t,s) = d sinh(bst)` with `db = 1`, subtract the two
exponential transforms under the Poisson integral and substitute `s = cos θ`, `u = sin θ`.
The ordinary and modified cases use `b = i` and `b = 1`, respectively. -/
private theorem hasLaplace_poisson_zero {a b d : ℂ} (hb : |b.re| < a.re) (hd : d * b = 1)
    {k : ℝ → ℝ → ℂ} (heq : ∀ t s : ℝ, k t s = d * sinh (b * s * t)) :
    HasLaplace (fun t : ℝ => (2 : ℂ) / π *
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * k t s) a
      (2 / π * ∫ u in (0 : ℝ)..1, (a ^ 2 - b ^ 2 + b ^ 2 * ((u ^ 2 : ℝ) : ℂ))⁻¹) := by
  rw [← integral_one_sub_sq_cpow_neg_half_mul_comp (fun v => (a ^ 2 - b ^ 2 + b ^ 2 * (v : ℂ))⁻¹)]
  have hk : Measurable (Function.uncurry k) := by
    change Measurable (fun p : ℝ × ℝ => k p.1 p.2)
    simp only [heq]
    fun_prop
  have hkb : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (uIoc (0 : ℝ) 1))),
      ‖k p.1 p.2‖ ≤ ‖d‖ * Real.exp (|b.re| * p.1) := by
    rw [Measure.prod_restrict, uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    obtain ⟨ht, hs⟩ := hp
    rw [heq, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sinh_le_exp_abs_re _).trans
      (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
    simp only [mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re, abs_mul,
      abs_of_pos ht, abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hs.2) ht.le
  have hw := intervalIntegrable_one_sub_sq_cpow (s := -(1 / 2 : ℂ)) (by norm_num)
  convert (hasLaplace_intervalIntegral_smul hb hw hk.aestronglyMeasurable hkb).const_smul
    (2 / π : ℂ) using 1
  rw [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hs' : |(b * s).re| < a.re := by
    rw [mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans_lt hb
  have hp := (le_abs_self _).trans_lt hs'
  have hm := (neg_le_abs _).trans_lt hs'
  have hn : a - b * s ≠ 0 := sub_ne_zero.mpr fun h => hp.ne (congrArg re h.symm)
  have hn' : a + b * s ≠ 0 := fun h => by
    have h' := congrArg re h
    rw [add_re, zero_re] at h'
    linarith
  have h := ((hasLaplace_cexp_mul hp).sub
    (hasLaplace_cexp_mul (w := -(b * s)) (s := a) (by simpa using hm))).const_smul (d / 2)
  have ht := h.congr_ae (g := fun t => k t s) (.of_forall fun t => by
    simp only [heq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinh, neg_mul]
    ring)
  rw [smul_eq_mul, ht.integral_eq, sub_neg_eq_add, smul_eq_mul, inv_sub_inv hn hn', ← mul_div_assoc]
  push_cast
  have hden : a ^ 2 - b ^ 2 + b ^ 2 * (1 - (s : ℂ) ^ 2) = (a - b * s) * (a + b * s) := by
    ring
  rw [hden, div_eq_mul_inv]
  congr 2
  linear_combination -(s : ℂ) * hd

/-- Recover the order-one transform from the order-zero derivative identity, with
`σ = -1` for `𝐇` and `σ = 1` for `𝐋`. -/
private theorem hasLaplace_poisson_one {f₀ f₁ : ℝ → ℂ} {a A σ : ℂ} (ha : 0 < a.re)
    (hσ : σ ^ 2 = 1) (hcont : ContinuousWithinAt f₀ (Ici 0) 0) (hzero : f₀ 0 = 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f₀ (2 / π + σ * f₁ t) t)
    (hf : HasLaplace f₀ a A)
    (hint : Integrable (fun t : ℝ => exp (-a * t) • f₁ t) (volume.restrict (Ioi 0))) :
    HasLaplace f₁ a (σ * (a * A - 2 / (π * a))) := by
  have hc := hasLaplace_const (2 / π : ℂ) ha
  have hd := hasLaplace_deriv (f' := fun t => 2 / π + σ * f₁ t) hcont hderiv hf
    (by simpa only [Pi.add_def, smul_eq_mul, mul_add, mul_left_comm σ] using
      hc.integrable.add (hint.const_mul σ))
  convert (hd.sub hc).const_smul σ using 1
  · funext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
      ← mul_assoc, ← sq, hσ, one_mul]
  · simp only [smul_eq_mul, hzero, sub_zero, div_eq_mul_inv, mul_inv_rev]
    ring

/-! ### The Laplace transforms -/

/-- **The Laplace transform of `𝐇₀`** (DLMF 11.7.13): for `Re a > 0`, with principal square
root and logarithm,
`∫₀^∞ e^{−at} 𝐇₀(t) dt = (2/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`, and the integral
converges absolutely. -/
theorem hasLaplace_struveH_zero {a : ℂ} (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ => struveH 0 t) a
      (2 / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have h := hasLaplace_poisson_zero (b := I) (d := -I) (a := a) (by simpa using ha)
    (k := fun t s : ℝ => sin ((t : ℂ) * s)) (by simp) (fun t s => by
      rw [show I * s * t = (t : ℂ) * s * I by ring, sinh_mul_I]
      linear_combination sin ((t : ℂ) * s) * I_sq)
  simp only [I_sq, sub_neg_eq_add, neg_one_mul, ← sub_eq_add_neg,
    ofReal_pow, integral_inv_sq_add_one_sub_sq ha] at h
  simp only [struveH_zero_eq_integral]
  convert h using 1
  ring

/-- **The Laplace transform of `𝐇₁`** (DLMF 11.7.14): for `Re a > 0`, with principal square
root and logarithm,
`∫₀^∞ e^{−at} 𝐇₁(t) dt = 2/(πa) − (2a/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`, and the
integral converges absolutely. -/
theorem hasLaplace_struveH_one {a : ℂ} (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ => struveH 1 t) a
      (2 / (π * a) - 2 * a / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have hH1 : Continuous fun t : ℝ => struveH 1 t := by
    have h := (continuous_struveH_natCast_sub_one 2).comp continuous_ofReal
    rw [Nat.cast_ofNat, show (2 : ℂ) - 1 = 1 by norm_num] at h
    exact h
  obtain ⟨σ, hσ, hσa⟩ := exists_between ha
  obtain ⟨C, hC⟩ := exists_norm_poisson_one_le hσ
  have hint : Integrable (fun t : ℝ => exp (-a * t) • struveH 1 t) (volume.restrict (Ioi 0)) := by
    refine integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (M := C) hH1.aestronglyMeasurable
      ?_ hσa
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    rw [struveH_eq_integral (by norm_num)]
    exact hC ht.le fun s _ => by simpa using norm_sin_le_exp_abs_im ((t : ℂ) * s)
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => struveH 0 t) (2 / π + -1 * struveH 1 t) t := by
    refine (hasDerivAt_struveH 0 (ofReal_mem_slitPlane.2 ht)).comp_ofReal.congr_deriv ?_
    simp only [zero_div, zero_mul, zero_sub, zero_add, cpow_zero]
    rw [Gamma_three_halves, ← mul_div_assoc, mul_self_ofReal_sqrt Real.pi_pos.le]
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => struveH 0 t) (Ici 0) 0 := by
    simpa [Function.comp_def] using
      ((continuous_struveH_natCast_sub_one 1).comp continuous_ofReal).continuousWithinAt
  convert hasLaplace_poisson_one (σ := -1) ha (by norm_num) hcont
    (by rw [ofReal_zero, struveH_zero_right (by norm_num)]) hderiv
    (hasLaplace_struveH_zero ha) hint using 1
  ring

/-- **The Laplace transform of `𝐋₀`** (DLMF 11.7.15): for `Re a > 1`, with principal square
root and arctangent,
`∫₀^∞ e^{−at} 𝐋₀(t) dt = (2/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2})`, and the integral
converges absolutely. -/
theorem hasLaplace_struveL_zero {a : ℂ} (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ => struveL 0 t) a
      (2 / (π * sqrt (a ^ 2 - 1)) * arctan (sqrt (a ^ 2 - 1))⁻¹) := by
  have h := hasLaplace_poisson_zero (b := 1) (d := 1) (a := a) (by simpa using ha)
    (k := fun t s : ℝ => sinh ((t : ℂ) * s)) (by simp) (fun t s => by simp [mul_comm])
  have hc := (sqrt_re_pos_iff _).2 (sq_sub_one_mem_slitPlane_of_one_lt_re ha)
  have hv := integral_inv_sq_add_sq_of_re_ne_zero hc.ne' 0 1
  have hzero : arctan 0 = 0 := by simp [arctan]
  simp only [sq_sqrt, ofReal_one, one_div, ofReal_zero, zero_div, hzero, sub_zero] at hv
  simp only [one_pow, one_mul, ofReal_pow, hv] at h
  simp only [struveL_zero_eq_integral]
  convert h using 1
  ring

/-- **The Laplace transform of `𝐋₁`** (DLMF 11.7.16): for `Re a > 1`, with principal square
root and arctangent,
`∫₀^∞ e^{−at} 𝐋₁(t) dt = (2a/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2}) − 2/(πa)`, and the
integral converges absolutely. -/
theorem hasLaplace_struveL_one {a : ℂ} (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ => struveL 1 t) a
      (2 * a / (π * sqrt (a ^ 2 - 1)) * arctan (sqrt (a ^ 2 - 1))⁻¹ - 2 / (π * a)) := by
  have ha' : 0 < a.re := by linarith
  have hL1 : Continuous fun t : ℝ => struveL 1 t := by
    have h := (continuous_struveL_natCast_sub_one 2).comp continuous_ofReal
    rw [Nat.cast_ofNat, show (2 : ℂ) - 1 = 1 by norm_num] at h
    exact h
  obtain ⟨σ, hσ, hσa⟩ := exists_between ha
  obtain ⟨C, hC⟩ := exists_norm_poisson_one_le hσ
  have hint : Integrable (fun t : ℝ => exp (-a * t) • struveL 1 t) (volume.restrict (Ioi 0)) := by
    refine integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (M := C) hL1.aestronglyMeasurable
      ?_ hσa
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    rw [struveL_eq_integral (by norm_num)]
    refine hC ht.le fun s hs => (norm_sinh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr ?_)
    simpa [abs_of_nonneg (mul_nonneg ht.le hs.1)] using mul_le_of_le_one_right ht.le hs.2
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => struveL 0 t) (2 / π + 1 * struveL 1 t) t := by
    refine (hasDerivAt_struveL 0 (ofReal_mem_slitPlane.2 ht)).comp_ofReal.congr_deriv ?_
    simp only [zero_div, zero_mul, zero_add, cpow_zero]
    rw [Gamma_three_halves, ← mul_div_assoc, mul_self_ofReal_sqrt Real.pi_pos.le]
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => struveL 0 t) (Ici 0) 0 := by
    simpa [Function.comp_def] using
      ((continuous_struveL_natCast_sub_one 1).comp continuous_ofReal).continuousWithinAt
  convert hasLaplace_poisson_one (σ := 1) ha' (by norm_num) hcont
    (by rw [ofReal_zero, struveL_zero_right (by norm_num)]) hderiv
    (hasLaplace_struveL_zero ha) hint using 1
  ring

end Complex
