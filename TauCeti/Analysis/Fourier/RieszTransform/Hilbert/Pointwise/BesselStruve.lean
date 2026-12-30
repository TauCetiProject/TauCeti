/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.FourierInv
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.Poisson

/-!
# The Hilbert transform between Bessel and Struve functions

For `a > 0` the principal-value Hilbert transform has the pairs

* `|t|^{-ν} J_ν(a|t|) ↦ sign x |x|^{-ν} 𝐇_ν(a|x|)`, for `Re ν > -1/2`,
* `𝐇₀(at) ↦ -J₀(ax)`,

at every real `x`, where `J_ν` is the Bessel function and `𝐇_ν` the Struve function. The powers are
principal powers, and `ν` may be complex.

Both follow from Poisson's integrals: up to a common constant and the factor `(z/2)^ν`, `J_ν(z)` and
`𝐇_ν(z)` are the integrals of `cos (zs)` and `sin (zs)` against the weight `(1 - s²)^{ν-1/2}` on
`(0, 1)`. The weight is in `L¹ ∩ Lʳ` for some `r > 1`, so the Hilbert transform may be taken under
the integral (`TauCeti.hasHilbertTransformAt_integral_Ioi_cos` and
`TauCeti.hasHilbertTransformAt_integral_Ioi_sin`).

## Main results

* `TauCeti.hasHilbertTransformAt_rpow_neg_besselJ`: the transform of `|t|^{-ν} J_ν(a|t|)`.
* `TauCeti.hasHilbertTransformAt_struveH_zero`: the transform of `𝐇₀(at)`.

The two results are stated, without proof, in `SFIT/Hilbert/Pairs.lean` of B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>); the proofs here are written for the Tau Ceti API, with AI
assistance (Claude).

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (9.78), p. 454,
  and (9.108) and (9.112), p. 461.
* *NIST Digital Library of Mathematical Functions*, (10.9.4) and (11.5.1),
  <https://dlmf.nist.gov/>.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal Nat Real

namespace TauCeti

/-- Poisson's integral of `J_ν` for complex order: for `Re ν > -1/2` and every `z`, with the
principal power, `J_ν(z) = 2(z/2)^ν/(√π Γ(ν + ½)) ∫₀¹ (1 - t²)^{ν-1/2} cos(zt) dt`. -/
private theorem besselJ_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselJ ν z = 2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cos (z * t) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hS := hasSum_integral_one_sub_sq_cpow_mul hs
    (c := fun k => (-1) ^ k * z ^ (2 * k) / (2 * k)!)
    (fun k => 2 * k) fun t _ => (hasSum_cos (z * t)).congr_fun fun k => by rw [mul_pow]; ring
  simp_rw [integral_one_sub_sq_cpow_mul_pow hs] at hS
  refine (hasSum_besselJ ν z).unique ((hS.mul_left _).congr_fun fun k => ?_)
  have : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma (ν + 1 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hG2 : Gamma (k + ν + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by
      simp only [add_re, one_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)])
  have : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (2 * k).factorial_ne_zero
  -- At `z = 0` this uses `Re ν > -1/2`: then `2k + ν = 0` only for `k = 0` and `ν = 0`.
  have hpow : (z / 2) ^ (2 * k + ν : ℂ) = (z / 2) ^ (2 * k) * (z / 2) ^ ν := by
    rcases eq_or_ne z 0 with rfl | hz
    · rcases eq_or_ne ν 0 with rfl | hν0
      · simpa using cpow_natCast (0 : ℂ) (2 * k)
      · have hne : (2 * k + ν : ℂ) ≠ 0 := fun h ↦ by
          have hre := congrArg re h
          simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
            sub_zero, zero_re] at hre
          have hk : k = 0 := by
            have : (k : ℝ) < 1 := by linarith
            exact Nat.lt_one_iff.1 (by exact_mod_cast this)
          exact hν0 (by simpa [hk] using h)
        rw [zero_div, zero_cpow hne, zero_cpow hν0, mul_zero]
    · rw [cpow_add _ _ (div_ne_zero hz two_ne_zero)]
      exact_mod_cast congrArg (· * (z / 2) ^ ν) (cpow_natCast (z / 2) (2 * k))
  -- `Γ(k + ½) = (2k)! √π / (4ᵏ k!)`
  rw [show (((2 * k : ℕ) : ℂ) + 1) / 2 = k + 1 / 2 by push_cast; ring,
    show (k : ℂ) + 1 / 2 + (ν - 1 / 2 + 1) = k + ν + 1 by ring,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, Gamma_natCast_add_half_eq_factorial,
    show (4 : ℂ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, hpow]
  -- Hide the Gamma values and the power from `field_simp`, which would rewrite their arguments.
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  generalize Gamma (k + ν + 1) = G2 at hG2 ⊢
  generalize (z / 2) ^ ν = P
  simp only [div_pow]
  field_simp

/-- The weight `(1 - s²)^{ν-1/2}` on `(0, 1)`, extended by zero. -/
private def poissonWeight (ν : ℂ) : ℝ → ℂ :=
  (Ioc 0 1).indicator fun s ↦ (1 - (s : ℂ) ^ 2) ^ (ν - 1 / 2)

/-- An integral against `poissonWeight ν` is an integral over `[0, 1]`. -/
private theorem integral_mul_poissonWeight (ν : ℂ) (f : ℝ → ℂ) :
    ∫ s in Ioi 0, f s * poissonWeight ν s =
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (ν - 1 / 2) * f s := by
  simp_rw [poissonWeight, ← indicator_mul_right]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_comm]

/-- The weight `(1 - s²)^{ν-1/2}` is in `L¹ ∩ Lʳ` for some `r > 1`, if `Re ν > -1/2`. -/
private theorem exists_memLp_poissonWeight {ν : ℂ} (hν : -1 / 2 < ν.re) :
    IntegrableOn (poissonWeight ν) (Ioi 0) ∧ ∃ r : ℝ≥0∞, 1 < r ∧
      MemLp (poissonWeight ν) r (volume.restrict (Ioi 0)) := by
  have hσ : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hint {σ : ℂ} (h : -1 < σ.re) :
      IntegrableOn (fun s : ℝ ↦ (1 - (s : ℂ) ^ 2) ^ σ) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_one_sub_sq_cpow h)
  have hres : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 1) = volume.restrict (Ioc 0 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
  constructor
  · rw [IntegrableOn, poissonWeight, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, hres]
    exact hint hσ
  set σ := (ν - 1 / 2).re
  obtain ⟨r, hr1, hrσ⟩ : ∃ r : ℝ, 1 < r ∧ -1 < r * σ := by
    rcases le_total 0 σ with h | h
    · exact ⟨2, one_lt_two, by linarith [h]⟩
    · exact ⟨(3 + σ) / 2, by linarith [hσ], by nlinarith [h, hσ]⟩
  have hr0 : 0 < r := zero_lt_one.trans hr1
  refine ⟨ENNReal.ofReal r, ENNReal.one_lt_ofReal.2 hr1, ?_⟩
  rw [poissonWeight, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet, hres,
    ← integrable_norm_rpow_iff (hint hσ).aestronglyMeasurable (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
  have hr' : -1 < ((r * σ : ℝ) : ℂ).re := by rwa [ofReal_re]
  refine (hint hr').norm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, (Measure.ae_ne volume 1).filter_mono
    (ae_mono Measure.restrict_le_self)] with s hs hs1
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, lt_of_le_of_ne hs.2 hs1]
  rw [show (1 - (s : ℂ) ^ 2) = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hpos, norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_mul hpos.le,
    ofReal_re, mul_comm]

/-- The constant factor `2(a/2)^ν/(√π Γ(ν + ½))` splits off from Poisson's integrals at `a|t|`. -/
private theorem abs_cpow_neg_mul_poissonFactor (ν a : ℂ) {t : ℝ} (ht : t ≠ 0) (G I : ℂ) :
    ((|t| : ℝ) : ℂ) ^ (-ν) * (2 * ((a * (|t| : ℝ) : ℂ) / 2) ^ ν * G * I) =
      2 * (a / 2) ^ ν * G * I := by
  have h : (a * (|t| : ℝ) : ℂ) / 2 = ((|t| : ℝ) : ℂ) * (a / 2) := by ring
  have ht' : ((|t| : ℝ) : ℂ) ^ ν ≠ 0 := by
    simp [cpow_eq_zero_iff, ht]
  rw [h, ofReal_mul_cpow (abs_nonneg t), cpow_neg]
  field_simp

/-- **Bessel to Struve.** For `Re ν > -1/2`, `a > 0` and every real `x`, the Hilbert transform of
`t ↦ |t|^{-ν} J_ν(a|t|)` at `x` is `sign x |x|^{-ν} 𝐇_ν(a|x|)`, with principal powers. At `x = 0`
both sides vanish. -/
theorem hasHilbertTransformAt_rpow_neg_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re) {a : ℝ} (ha : 0 < a)
    (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ ((|t| : ℝ) : ℂ) ^ (-ν) * besselJ ν (a * |t|))
      (Real.sign x * ((|x| : ℝ) : ℂ) ^ (-ν) * struveH ν (a * |x|)) x := by
  obtain ⟨hw, r, hr1, hwr⟩ := exists_memLp_poissonWeight hν
  have key := (hasHilbertTransformAt_integral_Ioi_cos hw hr1 hwr ha x).const_smul
    (2 * ((a : ℂ) / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹)
  simp only [integral_mul_poissonWeight] at key
  convert (hasHilbertTransformAt_congr_ae ?_).2 key using 1
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [struveH_eq_integral hν, mul_assoc, abs_cpow_neg_mul_poissonFactor ν a hx, smul_eq_mul,
      mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rcases hx.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, show (a * (-x : ℝ) * s : ℂ) = -(a * s * x) by
        push_cast; ring, sin_neg]
      push_cast
      ring
    · rw [Real.sign_of_pos h, abs_of_pos h, mul_right_comm (a : ℂ)]
      push_cast
      ring
  · filter_upwards [Measure.ae_ne volume 0] with t ht
    rw [besselJ_eq_integral hν, abs_cpow_neg_mul_poissonFactor ν a ht, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rcases abs_choice t with h | h
    · rw [h, mul_right_comm (a : ℂ)]
    · rw [h, show (a * (-t : ℝ) * s : ℂ) = -(a * s * t) by push_cast; ring, cos_neg]

/-- **Struve to Bessel.** For `a > 0` and every real `x`, the Hilbert transform of `t ↦ 𝐇₀(at)` at
`x` is `-J₀(ax)`. -/
theorem hasHilbertTransformAt_struveH_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ ↦ struveH 0 (a * t)) (-besselJ 0 (a * x)) x := by
  have hν : -1 / 2 < (0 : ℂ).re := by norm_num
  obtain ⟨hw, r, hr1, hwr⟩ := exists_memLp_poissonWeight hν
  have key := (hasHilbertTransformAt_integral_Ioi_sin hw hr1 hwr ha x).const_smul
    (2 * ((√π : ℂ) * Gamma (0 + 1 / 2))⁻¹)
  simp only [integral_mul_poissonWeight] at key
  convert key using 1
  · ext t
    simp only [struveH_eq_integral hν, cpow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
      mul_right_comm (a : ℂ)]
  · simp only [besselJ_eq_integral hν, cpow_zero, mul_one, smul_eq_mul, mul_neg,
      mul_right_comm (a : ℂ)]

end TauCeti
