/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.RCLike.AtInfinity
import TauCeti.Analysis.SpecialFunctions.Erf.Inequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Leading behaviour of the complementary error function and of Dawson's integral

As `t → +∞` along the real axis, `erfc t ∼ e^{−t²}/(t√π)` and `F(t) ∼ 1/(2t)` for Dawson's
integral `F`. The first is the leading term of the expansion DLMF 7.12.1.

The equivalence for `erfc` follows from the rational bounds DLMF 7.8.5 for Mills' ratio. For `F`,
l'Hôpital's rule compares `∫₀ᵗ e^{u²} du` with `e^{t²}/(2t)`.

## Main results

* `TauCeti.Real.isEquivalent_erfc_atTop`: `erfc t ∼ e^{−t²}/(t√π)`.
* `TauCeti.Real.isEquivalent_integral_exp_sq_atTop`: `∫₀ᵗ e^{u²} du ∼ e^{t²}/(2t)`.
* `TauCeti.isEquivalent_dawson_atTop`: `F(t) ∼ 1/(2t)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.8](https://dlmf.nist.gov/7.8) and
  [§7.12](https://dlmf.nist.gov/7.12).
-/

public section

open Asymptotics Complex Filter Topology

open scoped Real

namespace TauCeti

/-- `erfc t ∼ e^{−t²}/(t√π)` as `t → +∞`. -/
theorem Real.isEquivalent_erfc_atTop :
    Real.erfc ~[atTop] fun t : ℝ => Real.exp (-t ^ 2) / (t * √π) := by
  have hinv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    RCLike.tendsto_inv_ofReal_pow_atTop_zero (K := ℝ) two_ne_zero
  have hlo : Tendsto (fun t : ℝ => 2 / (2 + (t ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).div (hinv.const_add 2) (by norm_num)
  have hhi : Tendsto (fun t : ℝ => 2 * (1 + (t ^ 2)⁻¹) / (2 + 3 * (t ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using
      ((hinv.const_add 1).const_mul 2).div ((hinv.const_mul 3).const_add 2) (by norm_num)
  refine isEquivalent_iff_exists_eq_mul.2
    ⟨fun t => 2 * (t * (√π / 2 * Real.exp (t ^ 2) * Real.erfc t)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := Real.mul_millsRatio_bounds ht.le
    calc 2 / (2 + (t ^ 2)⁻¹) = 2 * (t ^ 2 / (2 * t ^ 2 + 1)) := by field_simp
      _ ≤ _ := by linarith [h.1, h.2.1]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := Real.mul_millsRatio_bounds ht.le
    calc _ ≤ 2 * ((t ^ 2 + 1) / (2 * t ^ 2 + 3)) := by linarith [h.2.2.1, h.2.2.2]
      _ = _ := by field_simp
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h : Real.exp (t ^ 2) * Real.exp (-t ^ 2) = 1 := by rw [← Real.exp_add]; simp
    rw [Pi.mul_apply]
    field_simp
    linear_combination -Real.erfc t * h

/-- `∫₀ᵗ e^{u²} du ∼ e^{t²}/(2t)` as `t → +∞`, by comparing derivatives. -/
theorem Real.isEquivalent_integral_exp_sq_atTop :
    (fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2)) ~[atTop]
      fun t : ℝ => Real.exp (t ^ 2) / (2 * t) := by
  -- write the right side in the form of the general lemmas on `t ^ s * exp (b * t ^ 2)`
  suffices h : (fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2)) ~[atTop]
      fun t : ℝ => 1 / 2 * (t ^ (-1 : ℝ) * Real.exp (1 * t ^ 2)) by
    refine h.congr_right (.of_forall fun t => ?_)
    simp only [Real.rpow_neg_one, one_mul]
    ring
  have hinv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    RCLike.tendsto_inv_ofReal_pow_atTop_zero (K := ℝ) two_ne_zero
  have hg : ∀ᶠ t : ℝ in atTop, HasDerivAt
      (fun t : ℝ => 1 / 2 * (t ^ (-1 : ℝ) * Real.exp (1 * t ^ 2)))
      ((1 - 1 / 2 * (t ^ 2)⁻¹) * Real.exp (t ^ 2)) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine ((Real.hasDerivAt_rpow_mul_exp_mul_sq (-1) 1 ht.ne').const_mul (1 / 2)).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne', Real.rpow_neg_one, one_mul]
    field_simp
    ring
  have hf : ∀ᶠ t : ℝ in atTop, HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2))
      (Real.exp (t ^ 2)) t :=
    .of_forall fun t => (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => 1 - 1 / 2 * (t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (hinv.const_mul (1 / 2)).const_sub 1
  -- the derivatives of the two sides are equivalent
  have hequiv : (fun t : ℝ => (1 - 1 / 2 * (t ^ 2)⁻¹) * Real.exp (t ^ 2)) ~[atTop]
      fun t => Real.exp (t ^ 2) :=
    isEquivalent_iff_exists_eq_mul.2 ⟨_, hlim, .rfl⟩
  exact isLittleO_atTop_of_hasDerivAt (hf.mp (hg.mono fun _ h h' => h'.sub h)) hg
    ((hlim.eventually_const_le one_pos).mono fun t h => mul_nonneg h (Real.exp_pos _).le)
    ((Real.tendsto_rpow_mul_exp_mul_sq_atTop (-1) one_pos).const_mul_atTop one_half_pos)
    hequiv.symm.isLittleO

/-- `F(t) ∼ 1/(2t)` as `t → +∞` along the real axis, for Dawson's integral `F`. -/
theorem isEquivalent_dawson_atTop :
    (fun t : ℝ => dawson t) ~[atTop] fun t : ℝ => 1 / (2 * (t : ℂ)) := by
  have h : (fun t : ℝ => Real.exp (-t ^ 2) * ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2)) ~[atTop]
      fun t : ℝ => 1 / (2 * t) := by
    refine (IsEquivalent.refl.mul Real.isEquivalent_integral_exp_sq_atTop).congr_right
      (.of_forall fun t => ?_)
    have he : Real.exp (-t ^ 2) * Real.exp (t ^ 2) = 1 := by rw [← Real.exp_add]; simp
    rw [Pi.mul_apply, ← mul_div_assoc, he]
  refine ((isEquivalent_ofReal.2 h).congr_left (.of_forall fun t => ?_)).congr_right
    (.of_forall fun t => ?_)
  · simp [dawson_ofReal]
  · push_cast
    rfl

end TauCeti
