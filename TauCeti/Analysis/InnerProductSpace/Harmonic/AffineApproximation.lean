/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine approximation of harmonic functions

The value and first derivative at the centre, and the quadratic remainder on
the concentric half-ball, are bounded by the same L¹ norm on the original ball.
-/

public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal

namespace InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_sub_affine_le_of_fderiv_sub_le {u : E → F} {R M : ℝ}
    (hd : ∀ x ∈ closedBall (0 : E) R, DifferentiableAt ℝ u x)
    (hD : ∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ M * ‖x‖)
    {x : E} (hx : x ∈ closedBall (0 : E) R) :
    ‖u x - u 0 - fderiv ℝ u 0 x‖ ≤ M * ‖x‖ ^ 2 := by
  by_cases hx₀ : x = 0
  · simp [hx₀]
  have hM := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD x hx))
    (norm_pos_iff.mpr hx₀)
  let D := fderiv ℝ u 0
  let g (y : E) := u y - D y
  have hxnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hB : closedBall (0 : E) ‖x‖ ⊆ closedBall 0 R := closedBall_subset_closedBall hxnorm
  have hg (y : E) (hy : y ∈ closedBall (0 : E) ‖x‖) : DifferentiableAt ℝ g y :=
    (hd y (hB hy)).sub D.differentiableAt
  have hbound (y : E) (hy : y ∈ closedBall (0 : E) ‖x‖) :
      ‖fderiv ℝ g y‖ ≤ M * ‖x‖ := by
    change ‖fderiv ℝ (u - (D : E → F)) y‖ ≤ _
    rw [fderiv_sub (hd y (hB hy)) D.differentiableAt, D.fderiv]
    exact (hD y (hB hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hM)
  have hgx := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le hg hbound
    (mem_closedBall_self (norm_nonneg _)) (show x ∈ closedBall 0 ‖x‖ by simp)
  have heq : g x - g 0 = u x - u 0 - D x := by simp only [g, map_zero, sub_zero]; abel
  rw [heq, sub_zero] at hgx
  exact hgx.trans_eq (by ring)

omit [NormedSpace ℝ F] in
private theorem lintegral_sq_norm_le_of_quadratic_bound [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → F}
    {r M : ℝ}
    (hg : ∀ x ∈ closedBall (0 : E) r, ‖g x‖ ≤ M * ‖x‖ ^ 2) :
    (∫⁻ x in closedBall (0 : E) r, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (M ^ 2 * r ^ (finrank ℝ E + 4)) * μ (ball 0 1) := by
  rcases lt_or_ge r 0 with hneg | hr
  · simp [closedBall_eq_empty.mpr hneg]
  calc
    _ ≤ ∫⁻ _ in closedBall (0 : E) r, ENNReal.ofReal ((|M| * r ^ 2) ^ 2) ∂μ := by
      apply setLIntegral_mono' isClosed_closedBall.measurableSet
      intro x hx
      have hxr := mem_closedBall_zero_iff.mp hx
      have h := (hg x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg ‖x‖))
      have hr' := pow_le_pow_left₀ (norm_nonneg _) hxr 2
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (h.trans (mul_le_mul_of_nonneg_left hr' (abs_nonneg _))) 2)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, μ.addHaar_closedBall 0 hr, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      rw [pow_add, mul_pow, sq_abs]
      ring

private noncomputable def interiorJetConstant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (R : ℝ) (k : ℕ) : ℝ :=
  2 ^ finrank ℝ E * (2 ^ (finrank ℝ E + 2) * finrank ℝ E * k) ^ k /
    (μ.real (ball (0 : E) 1) * (R / 2) ^ (finrank ℝ E + k))

private theorem norm_iteratedFDeriv_le_on_halfBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu : HarmonicOnNhd u (ball 0 R)) (hi : IntegrableOn u (ball 0 R) μ)
    (k : ℕ) {x : E} (hx : x ∈ closedBall (0 : E) (R / 2)) :
    ‖iteratedFDeriv ℝ k u x‖ ≤ interiorJetConstant μ R k * ∫ y in ball 0 R, ‖u y‖ ∂μ := by
  have hb : ball x (R / 2) ⊆ ball 0 R := by
    intro y hy
    rw [mem_ball]
    linarith [mem_ball.mp hy, mem_closedBall.mp hx, dist_triangle y x (0 : E)]
  have h := (hu.mono hb).norm_iteratedFDeriv_le_integral_norm
    (hi.mono_set hb) (half_pos hR) k
  exact h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hb)) (by positivity))

/-- On a ball of positive radius, the affine Taylor coefficients of a harmonic function and its
quadratic approximation error on the half-ball are bounded by its L¹ integral on the original
ball. The constant is independent of the function. -/
theorem exists_harmonic_affineApproximation_constant_on_ball (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, HarmonicOnNhd u (ball 0 R) →
      IntegrableOn u (ball 0 R) μ →
      ‖u 0‖ + ‖fderiv ℝ u 0‖ ≤ C * (∫ y in ball 0 R, ‖u y‖ ∂μ) ∧
      (∀ x ∈ closedBall (0 : E) (R / 2),
        ‖u x - u 0 - fderiv ℝ u 0 x‖ ≤ C * (∫ y in ball 0 R, ‖u y‖ ∂μ) * ‖x‖ ^ 2) ∧
      ∀ r : ℝ, r ≤ R / 2 →
        (∫⁻ x in closedBall (0 : E) r, ENNReal.ofReal (‖u x - u 0 - fderiv ℝ u 0 x‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal ((C * (∫ y in ball 0 R, ‖u y‖ ∂μ)) ^ 2 * r ^ (finrank ℝ E + 4)) *
            μ (ball 0 1) := by
  let K := interiorJetConstant μ R
  have hK (k : ℕ) : 0 ≤ K k := by unfold K interiorJetConstant; positivity
  have hC := add_nonneg (add_nonneg (hK 0) (hK 1)) (hK 2)
  refine ⟨K 0 + K 1 + K 2, hC, ?_⟩
  intro u hu hi
  let I := ∫ y in ball 0 R, ‖u y‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have horigin : (0 : E) ∈ closedBall (0 : E) (R / 2) := mem_closedBall_self (half_pos hR).le
  have hsub : closedBall (0 : E) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hjet (k : ℕ) (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      ‖iteratedFDeriv ℝ k u x‖ ≤ K k * I :=
    norm_iteratedFDeriv_le_on_halfBall μ hR hu hi k hx
  have h2 (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K 2 * I := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
    exact hjet 2 x hx
  have hdu (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu x (hsub hx)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      DifferentiableAt ℝ u x := (hu x (hsub hx)).1.differentiableAt (by norm_num)
  have hD (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ K 2 * I * ‖x‖ := by
    simpa only [sub_zero] using
      (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_fderiv_le hdu h2 horigin hx
  have hcoeff : ‖u 0‖ + ‖fderiv ℝ u 0‖ ≤ (K 0 + K 1 + K 2) * I := by
    have h₀ : ‖u 0‖ ≤ K 0 * I := by simpa only [norm_iteratedFDeriv_zero] using hjet 0 0 horigin
    have h₁ : ‖fderiv ℝ u 0‖ ≤ K 1 * I := by
      simpa only [norm_iteratedFDeriv_one] using hjet 1 0 horigin
    calc
      _ ≤ K 0 * I + K 1 * I := add_le_add h₀ h₁
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hK 2)) hI
  have hle : K 2 * I ≤ (K 0 + K 1 + K 2) * I :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg (hK 0) (hK 1))) hI
  have hrem (x : E) (hx : x ∈ closedBall (0 : E) (R / 2)) :
      ‖u x - u 0 - fderiv ℝ u 0 x‖ ≤ (K 0 + K 1 + K 2) * I * ‖x‖ ^ 2 :=
    (norm_sub_affine_le_of_fderiv_sub_le hd hD hx).trans
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  exact ⟨hcoeff, hrem, fun r hsmall ↦ lintegral_sq_norm_le_of_quadratic_bound
    (fun x hx ↦ hrem x (closedBall_subset_closedBall hsmall hx))⟩

end InnerProductSpace
