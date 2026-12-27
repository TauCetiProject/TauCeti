/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EuclideanAbelTransform.Basic
public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.Quadratic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Euclidean Abel transform as a quadratic Weyl integral

At order one half the quadratic Weyl integral is the Abel transform divided by `√π`
(`TauCeti.euclideanAbelTransform_eq_weylIntegralSq`). The radial weight in the convergence
criterion cancels at this order. Hence integrability on each positive tail suffices for
absolute convergence almost everywhere (`TauCeti.ae_integrableOn_euclideanAbelIntegrand`),
even for profiles with a nonintegrable singularity at zero.

See B. Rubin, *Introduction to Radon Transforms*, 2nd ed., Lemmas 2.41 and 4.17, and
S. R. Deans, *Radon and Abel transforms*, (8.118c). The Weyl form also appears in B. Braams,
lean-SFIT, revision `33d8c89`, `SFIT/FractionalIntegral/AbelTransform.lean` (statement
reference). The convergence proof applies the complex Weyl estimate to the norm profile.
-/

public section

open MeasureTheory Set Complex
open scoped Real

namespace TauCeti

private theorem abel_weight {x r : ℝ} (hx : 0 ≤ x) (hr : x < r) :
    ((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (r : ℂ) =
      ((r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ hr hx (two_ne_zero : (2 : ℕ) ≠ 0))
  rw [ofReal_mul, ofReal_cpow hp.le, mul_comm]
  norm_num

/-- On nonnegative radii the Abel transform is `√π` times the quadratic Weyl integral
of order one half. This identity also holds for divergent integrals. -/
theorem euclideanAbelTransform_eq_weylIntegralSq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → E) {x : ℝ} (hx : 0 ≤ x) :
    euclideanAbelTransform f x = (Real.sqrt π : ℂ) • weylIntegralSq (1 / 2) f x := by
  have hn : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [euclideanAbelTransform_def, weylIntegralSq_def, Gamma_one_half_eq_sqrt,
    smul_smul, mul_div_cancel₀ _ hn]
  have hi :
      (∫ r in Ioi x, (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (r : ℂ)) • f r) =
        ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [abel_weight hx hr, coe_smul]
  simp only [hi, two_smul]

/-- If the profile is integrable on every positive tail, the Abel integral converges
absolutely at almost every positive radius. -/
theorem ae_integrableOn_euclideanAbelIntegrand {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : ∀ a : ℝ, 0 < a → IntegrableOn f (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun r ↦ (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r) (Ioi x) := by
  refine ae_restrict_of_ae_restrict_inter_Ioo fun a b ha _ _ ↦ ?_
  have ha' : 0 < a := ha
  have hw : IntegrableOn (fun r : ℝ ↦
      (r * (r ^ 2) ^ ((1 / 2 : ℂ).re - 1)) • (‖f r‖ : ℂ)) (Ioi a) := by
    refine (hf a ha).norm.ofReal.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' := ha'.trans hr
    have he : (1 / 2 : ℂ).re - 1 = -1 / 2 := by norm_num
    simp only [he, ← Real.inv_sqrt_eq_rpow, Real.sqrt_sq hr'.le, mul_inv_cancel₀ hr'.ne', one_smul,
      RCLike.ofReal_eq_complex_ofReal]
  have h := ae_integrableOn_weylIntegrandSq (α := 1 / 2) (f := fun r ↦ (‖f r‖ : ℂ))
    (by norm_num) ha'.le hw
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (inter_subset_right.trans Ioo_subset_Ioi_self) h, ae_restrict_mem
      (measurableSet_Ioi.inter measurableSet_Ioo)] with x hx hx'
  have hx0 : 0 < x := hx'.1
  have hm := (hf x hx0).aestronglyMeasurable
  have hwgt : Measurable (fun r : ℝ ↦ r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) := by fun_prop
  refine Integrable.mono hx (hwgt.aestronglyMeasurable.smul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [abel_weight hx0.le hr, norm_smul, norm_real, Real.norm_eq_abs, abs_norm, le_refl]

end TauCeti
