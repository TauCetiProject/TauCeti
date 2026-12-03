/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.MeasureTheory.Integral.Circle.Reciprocal
public import TauCeti.MeasureTheory.Integral.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Pompeiu.Radial
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Cauchy integral of a disc indicator

For the indicator of the disc of radius `r ≥ 0` centered at `c`, the actual normalized Cauchy
integral `π⁻¹ ∫ (w - z)⁻¹` equals `conj (w - c)` on the closed disc and `r² / (w - c)` outside.
The two formulas agree on the boundary circle, and total division handles the center and radius
zero. The normalized mass `π⁻¹ ∫ 1_disc = r²` is exactly the coefficient of the reciprocal tail.

These formulas supply explicit examples for the one-derivative regularity and sharp global
integrability assertions in `Disc.Regularity` and `Disc.Lp`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix B.2, for the Cauchy–Beurling framework used
  here and in the regularity and endpoint calculations of `Disc.Regularity` and `Disc.Lp`.
-/

public noncomputable section

open Complex MeasureTheory Metric Set
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-- The unnormalized reciprocal integral on a disc, computed by its circular averages.
Total division includes a pole at the center and a zero radius. This is Newton's theorem
`TauCeti.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball` for the indicator of the disc. -/
theorem integral_sub_inv_ball_zero {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    (∫ z in ball (0 : ℂ) r, (w - z)⁻¹) =
      (π : ℂ) * (min r ‖w‖ : ℝ)^2 / w := by
  have hrad : ((ball (0 : ℂ) r).indicator fun _ ↦ (1 : ℂ)).IsRadial :=
    (Function.isRadial_def _).2 fun {z z'} h ↦ by simp [Set.indicator, h]
  have hsmul : (fun z ↦ (w - z)⁻¹ • (ball (0 : ℂ) r).indicator (fun _ ↦ (1 : ℂ)) z) =
      (ball (0 : ℂ) r).indicator fun z ↦ (w - z)⁻¹ := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) r <;> simp [hz]
  have hint : Integrable ((ball (0 : ℂ) r).indicator fun z ↦ (w - z)⁻¹) :=
    (integrable_indicator_iff measurableSet_ball).2 <|
      ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hb : ball (0 : ℂ) ‖w‖ ∩ ball 0 r = ball 0 (min r ‖w‖) := by
    ext z
    simp [lt_min_iff, and_comm]
  have h := integral_sub_inv_smul_eq_inv_smul_setIntegral_ball hrad (hsmul ▸ hint)
  rw [hsmul, integral_indicator measurableSet_ball, setIntegral_indicator measurableSet_ball, hb,
    setIntegral_const, Complex.volume_real_ball 0 (le_min hr (norm_nonneg w))] at h
  rw [h, Complex.real_smul, mul_one, smul_eq_mul]
  push_cast
  ring

/-- The normalized Cauchy integral of a centered disc indicator, including the boundary.
The exterior expression agrees with conjugation on the circle. -/
theorem pi_inv_mul_integral_sub_inv_ball_zero {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    (π : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) r, (w - z)⁻¹) =
      if ‖w‖ ≤ r then conj w else (r : ℂ)^2 / w := by
  rw [integral_sub_inv_ball_zero hr]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  split_ifs with hw
  · rw [min_eq_right hw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · apply (div_eq_iff hw0).mpr
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      exact Complex.normSq_eq_conj_mul_self
  · rw [min_eq_left (not_le.mp hw).le]

/-- The centered exterior formula includes the boundary circle and the degenerate radius. -/
theorem pi_inv_mul_integral_sub_inv_ball_zero_of_le {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : r ≤ ‖w‖) :
    (π : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) r, (w-z)⁻¹) = (r : ℂ)^2/w := by
  rw [integral_sub_inv_ball_zero hr, min_eq_left hw]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- Translation of the exact normalized disc indicator Cauchy formula. The radius may be zero. -/
theorem pi_inv_mul_integral_sub_inv_ball {r : ℝ} (hr : 0 ≤ r) (c w : ℂ) :
    (π : ℂ)⁻¹ * (∫ z in ball c r, (w - z)⁻¹) =
      if ‖w - c‖ ≤ r then conj (w - c) else (r : ℂ)^2 / (w - c) := by
  have hpres := measurePreserving_add_left (volume : Measure ℂ) c
  have hpre : (fun z : ℂ => c + z) ⁻¹' ball c r = ball 0 r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  calc
    _ = (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) r, ((w - c) - z)⁻¹ := by
      congr 1
      rw [← hpres.setIntegral_preimage_emb (MeasurableEquiv.addLeft c).measurableEmbedding,
        hpre]
      congr 1
      funext z
      congr 1
      ring
    _ = _ := pi_inv_mul_integral_sub_inv_ball_zero hr (w - c)

/-- The same formula for the actual whole-plane Cauchy integral of the disc indicator. -/
theorem pi_inv_mul_integral_sub_inv_mul_indicator_ball {r : ℝ} (hr : 0 ≤ r) (c w : ℂ) :
    (π : ℂ)⁻¹ * (∫ z : ℂ, (w-z)⁻¹ * (ball c r).indicator (fun _ => (1 : ℂ)) z) =
      if ‖w-c‖ ≤ r then conj (w-c) else (r : ℂ)^2/(w-c) := by
  simp_rw [← Set.indicator_mul_right (ball c r) (fun z : ℂ ↦ (w-z)⁻¹)
    (fun _ ↦ (1 : ℂ)), mul_one]
  rw [integral_indicator measurableSet_ball]
  exact pi_inv_mul_integral_sub_inv_ball hr c w

/-- The defining unit disc normalization check for the actual Cauchy integral. -/
theorem _root_.Complex.pi_inv_mul_integral_sub_inv_unit_ball (w : ℂ) :
    (π : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) 1, (w - z)⁻¹) =
      if ‖w‖ ≤ 1 then conj w else w⁻¹ := by
  simpa using pi_inv_mul_integral_sub_inv_ball_zero zero_le_one w

/-- The normalized mass of a disc indicator is the coefficient of its exact reciprocal tail. -/
theorem pi_inv_mul_integral_indicator_ball {r : ℝ} (hr : 0 ≤ r) (c : ℂ) :
    (π : ℂ)⁻¹ * ∫ z : ℂ, (ball c r).indicator (fun _ => (1 : ℂ)) z = (r : ℂ)^2 := by
  rw [integral_indicator_const _ measurableSet_ball, Complex.volume_real_ball c hr, real_smul,
    mul_one]
  push_cast
  field_simp


end TauCeti
