/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine approximation of harmonic functions

The value and first derivative at the centre and the affine remainder on the closed half-ball
are controlled by the outer L¹ norm. The remainder is bounded quadratically and its squared
integral over a concentric subball of radius `r` is bounded by a constant times `r^(dim + 4)`.
These estimates control the error of affine approximation of harmonic blow-ups in excess
decay arguments.

The same constant controls all three estimates in
`exists_norm_add_norm_fderiv_and_norm_sub_sub_fderiv_and_lintegral_sq_le_of_harmonicOnNhd`.
-/

public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal

namespace InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {c : E} {R : ℝ} {u : E → F}

private def secondDerivativeConstant (μ : Measure E) (R : ℝ) : ℝ :=
  2 ^ finrank ℝ E * (2 ^ (finrank ℝ E + 2) * finrank ℝ E * 2) ^ (2 : ℕ) /
    (μ.real (ball (0 : E) 1) * (R / 2) ^ (finrank ℝ E + 2))

private theorem norm_fderiv_fderiv_le_on_halfBall (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R)) (hi : IntegrableOn u (ball c R) μ)
    {x : E} (hx : x ∈ closedBall c (R / 2)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ secondDerivativeConstant μ R * ∫ y in ball c R, ‖u y‖ ∂μ := by
  have hb : ball x (R / 2) ⊆ ball c R := by
    intro y hy
    rw [mem_ball]
    linarith [mem_ball.mp hy, mem_closedBall.mp hx, dist_triangle y x c]
  rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
  have hlocal : ‖iteratedFDeriv ℝ 2 u x‖ ≤
      secondDerivativeConstant μ R * ∫ y in ball x (R / 2), ‖u y‖ ∂μ := by
    simpa only [secondDerivativeConstant, Nat.cast_ofNat] using
      (hu.mono hb).norm_iteratedFDeriv_le_integral_norm (hi.mono_set hb) (half_pos hR) 2
  exact hlocal.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hb)) (by unfold secondDerivativeConstant; positivity))

/-- Integrating the linear modulus for the derivative bounds the affine remainder on the
closed half-ball. -/
private theorem norm_sub_sub_fderiv_le_on_halfBall (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R)) (hi : IntegrableOn u (ball c R) μ)
    {x : E} (hx : x ∈ closedBall c (R / 2)) :
    ‖u x - u c - fderiv ℝ u c (x - c)‖ ≤
      secondDerivativeConstant μ R * (∫ y in ball c R, ‖u y‖ ∂μ) * ‖x - c‖ ^ 2 := by
  let M := secondDerivativeConstant μ R * ∫ y in ball c R, ‖u y‖ ∂μ
  have hM : 0 ≤ M := mul_nonneg (by unfold secondDerivativeConstant; positivity)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hc : c ∈ closedBall c (R / 2) := mem_closedBall_self (half_pos hR).le
  have hsub : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (half_lt_self hR)
  have hdu (y : E) (hy : y ∈ closedBall c (R / 2)) :
      DifferentiableAt ℝ (fderiv ℝ u) y :=
    ((hu y (hsub hy)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (y : E) (hy : y ∈ closedBall c (R / 2)) :
      ‖fderiv ℝ u y - fderiv ℝ u c‖ ≤ M * ‖y - c‖ :=
    (convex_closedBall c (R / 2)).norm_image_sub_le_of_norm_fderiv_le hdu
      (fun _ hz ↦ norm_fderiv_fderiv_le_on_halfBall hR hu hi hz) hc hy
  have hball (w : E) (hw : ‖w‖ ≤ ‖x - c‖) : c + w ∈ closedBall c (R / 2) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  have h := TauCeti.norm_add_sub_sub_fderiv_le_integral c (x - c) (φ := fun t ↦ M * t)
    (fun w hw ↦ (hu _ (hsub (hball w hw))).1.differentiableAt (by norm_num))
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hM)
    (fun w hw ↦ by simpa only [add_sub_cancel_left] using hD _ (hball w hw))
  rw [add_sub_cancel, intervalIntegral.integral_const_mul, integral_id] at h
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (by norm_num)) hM)

/-- The outer L¹ norm of a harmonic function on a ball of positive radius bounds the sum of
the norms of its value and derivative at the centre. It also bounds the affine remainder on
the closed half-ball after multiplication by the squared distance to the centre. The integral
of the squared remainder on each concentric closed subball of radius `r ≤ R / 2` is at most
the squared L¹ bound times `r ^ (finrank ℝ E + 4)` and the measure of the unit ball.
The same constant works for every harmonic function on the ball. -/
theorem exists_norm_add_norm_fderiv_and_norm_sub_sub_fderiv_and_lintegral_sq_le_of_harmonicOnNhd
    (c : E) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → F}, HarmonicOnNhd u (ball c R) →
      IntegrableOn u (ball c R) μ →
      ‖u c‖ + ‖fderiv ℝ u c‖ ≤ C * (∫ y in ball c R, ‖u y‖ ∂μ) ∧
      (∀ x ∈ closedBall c (R / 2),
        ‖u x - u c - fderiv ℝ u c (x - c)‖ ≤ C * (∫ y in ball c R, ‖u y‖ ∂μ) * ‖x - c‖ ^ 2) ∧
      ∀ r : ℝ, r ≤ R / 2 →
        (∫⁻ x in closedBall c r, ENNReal.ofReal (‖u x - u c - fderiv ℝ u c (x - c)‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal ((C * (∫ y in ball c R, ‖u y‖ ∂μ)) ^ 2 * r ^ (finrank ℝ E + 4)) *
            μ (ball 0 1) := by
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
    (F := F) (μ := μ) c (half_lt_self hR)
  let K := secondDerivativeConstant μ R
  have hK : 0 ≤ K := by unfold K secondDerivativeConstant; positivity
  refine ⟨2 * (A : ℝ) + K, by positivity, ?_⟩
  intro u hu hi
  let I := ∫ y in ball c R, ‖u y‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hc : c ∈ closedBall c (R / 2) := mem_closedBall_self (half_pos hR).le
  obtain ⟨hval, hderiv⟩ := hA hu hi c hc
  have hcoeff : ‖u c‖ + ‖fderiv ℝ u c‖ ≤ (2 * (A : ℝ) + K) * I := by
    calc
      _ ≤ (A : ℝ) * I + (A : ℝ) * I := add_le_add hval hderiv
      _ = 2 * (A : ℝ) * I := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) hI
  have hle : K * I ≤ (2 * (A : ℝ) + K) * I :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hI
  have hrem (x : E) (hx : x ∈ closedBall c (R / 2)) :
      ‖u x - u c - fderiv ℝ u c (x - c)‖ ≤ (2 * (A : ℝ) + K) * I * ‖x - c‖ ^ 2 :=
    (norm_sub_sub_fderiv_le_on_halfBall hR hu hi hx).trans
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  exact ⟨hcoeff, hrem, fun r hsmall ↦ μ.lintegral_sq_norm_le_of_norm_le_mul_norm_sub_sq
    (fun x hx ↦ hrem x (closedBall_subset_closedBall hsmall hx))⟩

end InnerProductSpace
