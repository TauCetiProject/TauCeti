/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PositiveDefinite.Function.Autocorrelation

/-!
# Characteristic functions with small support

On a finite-dimensional real inner product space there are probability measures whose
characteristic function vanishes off an arbitrarily small ball around `0`: the normalized
autocorrelation of a bump function is continuous, positive definite and supported in such a ball,
and by Bochner's theorem it is a characteristic function.

## Main results

* `TauCeti.exists_isProbabilityMeasure_charFun_eq_zero`: such a probability measure exists for
  every radius `r > 0`.
-/

public section

open MeasureTheory
open scoped Convolution

namespace TauCeti

/-- There is a probability measure whose characteristic function vanishes off a given ball around
`0`: by Bochner's theorem, the normalized autocorrelation of a bump function is a characteristic
function. -/
theorem exists_isProbabilityMeasure_charFun_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hr : 0 < r) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧ ∀ t, r ≤ ‖t‖ → charFun P t = 0 := by
  let f : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hL : MemLp f 2 (volume : Measure E) := f.continuous.memLp_of_hasCompactSupport
    f.hasCompactSupport
  let F (x : E) : ℝ := (⇑f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t ↦ f (-t)) x
  have hF (x : E) : F x = ∫ s, f (s + x) * f s := by
    simpa using convolution_comp_neg_sub_eq_integral (μ := (volume : Measure E)) f x 0
  have hFc : Continuous F := f.hasCompactSupport.continuous_convolution_left _ f.continuous
    (f.continuous.comp continuous_neg).locallyIntegrable
  have hF0 : 0 < F 0 := by
    rw [hF]
    have h1 : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    refine (f.continuous.comp (by fun_prop) |>.mul
      f.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      f.hasCompactSupport.mul_left (fun s ↦ mul_nonneg f.nonneg f.nonneg) (x := 0) ?_
    simp [h1]
  have hpd := hL.isPositiveDefiniteSub_convolution_neg.real_smul (inv_nonneg.mpr hF0.le)
  obtain ⟨P, ⟨hP, hPF⟩, -⟩ := (bochner_charFun_probabilityMeasure
    (fun x ↦ (F 0)⁻¹ • (F x : ℂ))).mp ⟨by fun_prop, hpd, by simp [hF0.ne']⟩
  refine ⟨P, hP, fun t ht ↦ ?_⟩
  have h0 : F t = 0 := by
    have hneg : (fun t ↦ f (-t)) = f := funext f.neg
    have hs := support_convolution_subset_ball (μ := (volume : Measure E))
      (ContinuousLinearMap.lsmul ℝ ℝ) f.support_eq.subset (hneg ▸ f.support_eq).subset
    by_contra h
    have h1 := mem_ball_zero_iff.mp (hs (Function.mem_support.mpr h))
    have h2 : f.rOut = r / 2 := rfl
    linarith
  simp [hPF, h0]

end TauCeti
