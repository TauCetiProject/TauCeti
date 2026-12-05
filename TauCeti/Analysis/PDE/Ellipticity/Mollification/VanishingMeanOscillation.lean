/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Mollification
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason

/-!
# Mean oscillation of mollified coefficient fields

Let `a` be a measurable coefficient field on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`,
whose VMO modulus at a scale `r₀` is at most `δ`. A mollification
`TauCeti.PDE.mollifiedCoeff φ a` at a scale at most `r₀` then deviates in mean from an elliptic
constant matrix by at most a dimensional multiple of `δ` on every ball of radius at most `r₀`
(`TauCeti.PDE.exists_setAverage_norm_mollifiedCoeff_sub_le`). The BMO distance from `a` to its
mollification is controlled by Sarason's estimate `TauCeti.bmoSeminorm_sub_normed_convolution_le`.

So the mollifications of a coefficient field of vanishing mean oscillation have small mean
oscillation below one common radius. This is what lets the interior and global `W^{1,p}` regularity
theorems for such coefficients apply an estimate uniform in the coefficients to the mollified
problems.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Matrix ContinuousLinearMap
open scoped ENNReal NNReal Convolution

namespace TauCeti

namespace PDE

variable {n : ℕ} {lam Lam : ℝ}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- **Mollified coefficients keep a small mean oscillation.** If the VMO modulus of `a` at the
scale `r₀` is at most `δ`, then on every ball of radius at most `r₀` a mollification of `a` at a
scale at most `r₀` deviates in mean from an elliptic constant matrix by at most a dimensional
multiple of `δ`: the BMO distance from `a` to its mollification is controlled by Sarason's
estimate `TauCeti.bmoSeminorm_sub_normed_convolution_le`. -/
theorem exists_setAverage_norm_mollifiedCoeff_sub_le (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {r₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hη : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))) (hφ : φ.rOut ≤ 2 * φ.rIn)
    (hφr : φ.rOut ≤ r₀) (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (hrr : r ≤ r₀) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r, ‖matrixBilinearForm (mollifiedCoeff φ a x) - matrixBilinearForm A‖ ≤
          (4 + 4 ^ (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) + 1) *
            2 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) * δ := by
  set e := toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 1))
  set d := finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  set β : EuclideanSpace ℝ (Fin (n + 1)) → _ := fun x => e (a x)
  set βφ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] β
  have hβ := hell.locallyIntegrable_toEuclideanCLM ha
  have hβφc : Continuous βφ := (φ.contDiff_normed_convolution hβ (n := 0)).continuous
  -- The VMO modulus of the mollification at the scale `r₀`.
  have hbmo : bmoSeminorm (β - βφ) volume ≤ (3 + 4 ^ (d + 1) * 2 ^ d) * ENNReal.ofReal δ :=
    (bmoSeminorm_sub_normed_convolution_le φ hφ hβ).trans
      (by gcongr; exact (monotone_vmoModulus β volume hφr).trans hη)
  have hvmo : vmoModulus βφ volume r₀ ≤ (4 + 4 ^ (d + 1) * 2 ^ d) * ENNReal.ofReal δ := by
    have h := vmoModulus_sub_le hβ.aestronglyMeasurable
      (hβ.aestronglyMeasurable.sub hβφc.aestronglyMeasurable) r₀ (μ := volume)
    rw [sub_sub_cancel] at h
    refine h.trans ((add_le_add hη ((vmoModulus_le_bmoSeminorm _ _ _).trans hbmo)).trans_eq ?_)
    ring
  -- Freeze at the average of the mollification over the ball, which is elliptic.
  have hD : (4 + 4 ^ (d + 1) * 2 ^ d : ℝ≥0∞) * ENNReal.ofReal δ =
      ENNReal.ofReal ((4 + 4 ^ (d + 1) * 2 ^ d) * δ) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    norm_cast
  refine ((uniformlyEllipticOn_mollifiedCoeff ha hell φ).mono_set (subset_univ _)
    |>.exists_uniformlyEllipticOn_const_and_setAverage_le measurableSet_ball
      (aestronglyMeasurable_mollifiedCoeff ha hell φ).restrict (measure_ball_pos volume c hr).ne'
      measure_ball_lt_top.ne (by positivity) ?_)
  simpa only [toEuclideanCLM_mollifiedCoeff, hD] using
    (setLAverage_enorm_sub_setAverage_le_vmoModulus βφ volume c hrr).trans hvmo

end PDE

end TauCeti
