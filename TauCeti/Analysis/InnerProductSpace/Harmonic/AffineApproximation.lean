/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine approximation of harmonic functions

For a harmonic function that is integrable on a ball of radius `R`, a uniform constant times
the outer L¹ norm bounds the value and first derivative at the centre and the affine remainder
on the closed half-ball. The remainder is bounded quadratically and its squared integral over a
concentric closed subball of radius `r ≤ R / 2` is bounded by a constant times `r^(dim + 4)`.
These estimates control the error of affine approximation of harmonic blow-ups in excess
decay arguments.

The centre estimate is `TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd`.
The remainder combines the interior estimate
`HarmonicOnNhd.norm_iteratedFDeriv_le_integral_norm` for the second derivative with the
quadratic mean value bound `Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le`.

The same constant controls all three estimates in
`TauCeti.exists_norm_add_norm_fderiv_and_norm_sub_sub_fderiv_and_setLIntegral_sq_le_of_harmonicOnNhd`.
The estimates hold for functions valued in any real normed space.
-/

public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {c : E} {R : ℝ}

private theorem norm_fderiv_fderiv_le_on_halfBall {u : E → ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R)) (hi : IntegrableOn u (ball c R) μ)
    {x : E} (hx : x ∈ closedBall c (R / 2)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      μ.harmonicIteratedFDerivConstant 2 (R / 2) * ∫ y in ball c R, ‖u y‖ ∂μ := by
  have hb : ball x (R / 2) ⊆ ball c R :=
    ball_subset_ball' (by linarith [mem_closedBall.mp hx])
  rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
  have hlocal :=
    (hu.mono hb).norm_iteratedFDeriv_le_integral_norm (hi.mono_set hb) (half_pos hR) 2
  exact hlocal.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hb)) (μ.harmonicIteratedFDerivConstant_nonneg 2 (half_pos hR).le))

/-- The scalar affine remainder on the half-ball satisfies the quadratic mean value bound. -/
private theorem norm_sub_sub_fderiv_le_on_halfBall {u : E → ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R)) (hi : IntegrableOn u (ball c R) μ)
    {x : E} (hx : x ∈ closedBall c (R / 2)) :
    ‖u x - u c - fderiv ℝ u c (x - c)‖ ≤
      μ.harmonicIteratedFDerivConstant 2 (R / 2) * (∫ y in ball c R, ‖u y‖ ∂μ) * ‖x - c‖ ^ 2 := by
  let M := μ.harmonicIteratedFDerivConstant 2 (R / 2) * ∫ y in ball c R, ‖u y‖ ∂μ
  have hM : 0 ≤ M := mul_nonneg (μ.harmonicIteratedFDerivConstant_nonneg 2 (half_pos hR).le)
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
  have h := (convex_closedBall c (R / 2)).norm_image_sub_sub_le_of_norm_fderiv_sub_le
    (fun y hy ↦ (hu y (hsub hy)).1.differentiableAt (by norm_num)) hD hc hx
  simp only [sub_self, norm_zero, zero_add] at h
  refine h.trans ?_
  calc
    M / 2 * ‖x - c‖ * ‖x - c‖ = M * ‖x - c‖ ^ 2 / 2 := by ring
    _ ≤ M * ‖x - c‖ ^ 2 := div_le_self (mul_nonneg hM (sq_nonneg _)) (by norm_num)

private theorem functional_affine_bounds {u : E → F} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R)) (hi : IntegrableOn u (ball c R) μ)
    (A : ℝ≥0) (hA : ∀ {w : E → ℝ}, HarmonicOnNhd w (ball c R) →
      IntegrableOn w (ball c R) μ → ‖w c‖ ≤ A * (∫ y in ball c R, ‖w y‖ ∂μ) ∧
        ‖fderiv ℝ w c‖ ≤ A * (∫ y in ball c R, ‖w y‖ ∂μ))
    (ℓ : F →L[ℝ] ℝ) :
    let I := ∫ y in ball c R, ‖u y‖ ∂μ
    let K := μ.harmonicIteratedFDerivConstant 2 (R / 2)
    ‖ℓ (u c)‖ ≤ (A * I) * ‖ℓ‖ ∧ ‖ℓ.comp (fderiv ℝ u c)‖ ≤ (A * I) * ‖ℓ‖ ∧
      ∀ x ∈ closedBall c (R / 2),
        ‖ℓ (u x - u c - fderiv ℝ u c (x - c))‖ ≤ (K * I * ‖x - c‖ ^ 2) * ‖ℓ‖ := by
  dsimp only
  have hiℓ : IntegrableOn (ℓ ∘ u) (ball c R) μ := ℓ.integrable_comp hi
  have hIℓ : (∫ y in ball c R, ‖(ℓ ∘ u) y‖ ∂μ) ≤ ‖ℓ‖ * ∫ y in ball c R, ‖u y‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hiℓ.norm (hi.norm.const_mul _) fun y ↦ ℓ.le_opNorm (u y)
  have hdiff := (hu c (mem_ball_self hR)).1.differentiableAt (by norm_num)
  have hDℓ : fderiv ℝ (ℓ ∘ u) c = ℓ.comp (fderiv ℝ u c) := ℓ.fderiv_comp_left hdiff
  obtain ⟨hvalue, hderiv⟩ := hA (hu.comp_CLM ℓ) hiℓ
  have hle : (A : ℝ) * (∫ y in ball c R, ‖(ℓ ∘ u) y‖ ∂μ) ≤
      ((A : ℝ) * (∫ y in ball c R, ‖u y‖ ∂μ)) * ‖ℓ‖ := by
    refine (mul_le_mul_of_nonneg_left hIℓ A.coe_nonneg).trans_eq ?_
    ring
  refine ⟨hvalue.trans hle, hDℓ ▸ hderiv.trans hle, fun x hx ↦ ?_⟩
  have h := norm_sub_sub_fderiv_le_on_halfBall hR (hu.comp_CLM ℓ) hiℓ hx
  simp only [hDℓ, Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub] at h
  simp only [map_sub]
  refine h.trans ?_
  calc
    _ ≤ μ.harmonicIteratedFDerivConstant 2 (R / 2) *
        (‖ℓ‖ * ∫ y in ball c R, ‖u y‖ ∂μ) * ‖x - c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIℓ
        (μ.harmonicIteratedFDerivConstant_nonneg 2 (half_pos hR).le)) (sq_nonneg _)
    _ = _ := by ring

/-- For a ball of positive radius there is a constant `C` such that, for every harmonic function
on the ball that is integrable there, `C` times its outer L¹ norm bounds the sum of the norms of
its value and derivative at the centre. The same quantity times the squared distance to the
centre bounds the affine remainder on the closed half-ball. The integral of the squared
remainder on each concentric closed subball of radius `r ≤ R / 2` is at most the square of
that quantity times `r ^ (finrank ℝ E + 4)` and the measure of the unit ball. -/
theorem exists_norm_add_norm_fderiv_and_norm_sub_sub_fderiv_and_setLIntegral_sq_le_of_harmonicOnNhd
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
    (F := ℝ) (μ := μ) c (half_lt_self hR)
  let K := μ.harmonicIteratedFDerivConstant 2 (R / 2)
  have hK : 0 ≤ K := μ.harmonicIteratedFDerivConstant_nonneg 2 (half_pos hR).le
  refine ⟨2 * (A : ℝ) + K, by positivity, ?_⟩
  intro u hu hi
  let I := ∫ y in ball c R, ‖u y‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hc : c ∈ closedBall c (R / 2) := mem_closedBall_self (half_pos hR).le
  have hℓ := functional_affine_bounds hR hu hi A fun hw hiw ↦ hA hw hiw c hc
  have hval : ‖u c‖ ≤ (A : ℝ) * I :=
    NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun ℓ ↦ (hℓ ℓ).1
  have hderiv : ‖fderiv ℝ u c‖ ≤ (A : ℝ) * I := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun ℓ ↦ ?_
    calc
      ‖ℓ (fderiv ℝ u c v)‖ ≤ ‖ℓ.comp (fderiv ℝ u c)‖ * ‖v‖ :=
        (ℓ.comp (fderiv ℝ u c)).le_opNorm v
      _ ≤ ((A : ℝ) * I * ‖ℓ‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hℓ ℓ).2.1 (norm_nonneg _)
      _ = _ := by ring
  have hcoeff : ‖u c‖ + ‖fderiv ℝ u c‖ ≤ (2 * (A : ℝ) + K) * I := by
    calc
      _ ≤ (A : ℝ) * I + (A : ℝ) * I := add_le_add hval hderiv
      _ = 2 * (A : ℝ) * I := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) hI
  have hle : K * I ≤ (2 * (A : ℝ) + K) * I :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hI
  have hrem (x : E) (hx : x ∈ closedBall c (R / 2)) :
      ‖u x - u c - fderiv ℝ u c (x - c)‖ ≤ (2 * (A : ℝ) + K) * I * ‖x - c‖ ^ 2 := by
    have hKI : 0 ≤ K * I * ‖x - c‖ ^ 2 := by positivity
    exact (NormedSpace.norm_le_dual_bound ℝ _ hKI fun ℓ ↦ (hℓ ℓ).2.2 x hx).trans
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  exact ⟨hcoeff, hrem, fun r hsmall ↦ μ.setLIntegral_norm_sq_le_of_norm_le_mul_norm_sub_sq
    (fun x hx ↦ hrem x (closedBall_subset_closedBall hsmall hx))⟩

end TauCeti
