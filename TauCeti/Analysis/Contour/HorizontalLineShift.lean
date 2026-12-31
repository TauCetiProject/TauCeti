/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import TauCeti.Analysis.Contour.ConnectorLimit
import TauCeti.Analysis.Contour.VerticalLineShift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Horizontal contour shifts without poles

The integrals on the two edges of a horizontal strip agree when the integrand is holomorphic
inside, continuous on the closed strip, and decays uniformly along the vertical connectors.
Rotation by `i` reduces this to the vertical line shift for holomorphic functions.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Contour

private theorem I_mul_line (r s : ℝ) : I * ((r : ℂ) + s * I) = (-s : ℝ) + r * I := by
  rw [mul_add, mul_left_comm I, I_mul_I, mul_neg_one, ofReal_neg, add_comm, mul_comm I]

/-- Integrable horizontal line integrals agree across a holomorphic strip when the values on both
vertical connectors go uniformly to zero. -/
theorem integral_horizontal_eq_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {a b : ℝ} (hab : a ≤ b)
    (hFc : ContinuousOn F {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hFd : DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b})
    (ha : Integrable fun x : ℝ ↦ F (x + a * I)) (hb : Integrable fun x : ℝ ↦ F (x + b * I))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc a b,
      ‖F ((T : ℂ) + y * I)‖ ≤ B T ∧ ‖F ((-T : ℝ) + y * I)‖ ≤ B T) :
    (∫ x : ℝ, F (x + b * I)) = ∫ x : ℝ, F (x + a * I) := by
  let G : ℂ → E := fun w ↦ F (I * w)
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hinteg (r : ℝ) (hr : Integrable fun x : ℝ ↦ F (x + r * I)) :
      Integrable fun y : ℝ ↦ G (r + y * I) := by
    simpa only [G, I_mul_line, Function.comp_def] using hneg.integrable_comp_of_integrable hr
  have hInt (r : ℝ) : (∫ y : ℝ, G (r + y * I)) = ∫ x : ℝ, F (x + r * I) := by
    simpa only [G, I_mul_line, Function.comp_def] using
      hneg.integral_comp measurableEmbedding_neg (fun x : ℝ ↦ F (x + r * I))
  rw [← hInt, ← hInt a]
  refine integral_vertical_eq_of_differentiableOn hab ?_ ?_ (hinteg b hb) (hinteg a ha)
    (tendsto_intervalIntegral_horizontal ?_)
  · exact hFc.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ by
      simpa only [I_mul_im, mem_ofPred_eq] using hw
  · exact hFd.comp (differentiable_id.const_mul I).differentiableOn fun w hw ↦ by
      simpa only [I_mul_im, mem_ofPred_eq] using hw
  · have ht := tendsto_norm_cocompact_atTop (E := ℝ)
    refine squeeze_zero_norm' (mem_prod_principal.mpr ?_) ((hB.comp ht).comp tendsto_fst)
    filter_upwards [ht.eventually hbound] with T hT
    intro y hy
    rw [uIcc_of_le hab] at hy
    simp only [G, I_mul_line, Function.comp_apply, Real.norm_eq_abs]
    rcases le_total 0 T with h | h
    · simpa only [Real.norm_eq_abs, abs_of_nonneg h] using (hT y hy).2
    · simpa only [Real.norm_eq_abs, abs_of_nonpos h] using (hT y hy).1

/-- An entire integrand with quadratic horizontal decay and exponential decay down the lower
half-plane has zero real-axis integral. -/
theorem integral_eq_zero_of_horizontal_exp_decay {G : ℂ → ℂ} {C k : ℝ}
    (hG : Differentiable ℂ G) (hk : 0 < k)
    (hn : ∀ x y : ℝ, y ≤ 0 →
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, G (x + (0 : ℝ) * I)) = 0 := by
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (by simpa using hn 0 0 le_rfl)
  have hi (y : ℝ) (hy : y ≤ 0) : Integrable (fun x : ℝ ↦ G (x + y * I)) :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hG.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ hn x y hy)
  have hshift (y : ℝ) (hy : y ≤ 0) :
      (∫ x : ℝ, G (x + (0 : ℝ) * I)) = ∫ x : ℝ, G (x + y * I) := by
    apply integral_horizontal_eq_of_norm_le hy hG.continuous.continuousOn
      hG.differentiableOn (hi y hy) (hi 0 le_rfl) (B := fun T ↦ C * (1 + T ^ 2)⁻¹)
    · have hp : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
      simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hp).const_mul C
    · filter_upwards with T s hs
      have he : Real.exp (k * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le hs.2)
      have hle (x : ℝ) := (hn x s hs.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC he) (by positivity))
      exact ⟨hle T, by simpa only [neg_sq] using hle (-T)⟩
  have hnorm (y : ℝ) (hy : y ≤ 0) :
      ‖∫ x : ℝ, G (x + (0 : ℝ) * I)‖ ≤
        (C * Real.exp (k * y)) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
    rw [hshift y hy, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ fun x ↦ hn x y hy)
  have ht : Tendsto (fun y : ℝ ↦ Real.exp (k * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
  have hlim : Tendsto (fun y : ℝ ↦ (C * Real.exp (k * y)) *
      ∫ x : ℝ, (1 + x ^ 2)⁻¹) atBot (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (ht.const_mul C).mul_const (∫ x : ℝ, (1 + x ^ 2)⁻¹)
  apply norm_eq_zero.mp
  exact le_antisymm (ge_of_tendsto hlim ((eventually_le_atBot 0).mono hnorm)) (norm_nonneg _)

end TauCeti.Contour
