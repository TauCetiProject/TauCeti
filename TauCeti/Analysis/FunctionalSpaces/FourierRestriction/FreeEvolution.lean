/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Unimodular

/-!
# Free evolution on spatial Fourier data

For a measurable dispersion relation `h`, the phases `e^{2πith(ξ)}` give a one-parameter
group of isometries on `Lᵖ(m; E)` for `1 ≤ p` by `MeasureTheory.Lp.mulUnimodularₗᵢ`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti

variable {Ξ : Type*} [MeasurableSpace Ξ] {m : Measure Ξ} {h : Ξ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Free evolution `U_h(t)` on spatial Fourier data for a measurable dispersion relation `h`.
The measure can incorporate the spatial Sobolev weight. -/
def freeEvolution (hh : Measurable h) (t : ℝ) : Lp E p m ≃ₗᵢ[ℂ] Lp E p m :=
  Lp.mulUnimodularₗᵢ E p (fun ξ ↦ (𝐞 (t * h ξ) : ℂ))
    ((continuous_subtypeVal.comp Real.continuous_fourierChar).measurable.comp
      (measurable_const.mul hh)).aestronglyMeasurable (.of_forall fun _ ↦ by simp)

/-- Free evolution multiplies spatial Fourier data by the phase `e^{2πith(ξ)}`. -/
theorem coeFn_freeEvolution (hh : Measurable h) (t : ℝ) (f : Lp E p m) :
    freeEvolution hh t f =ᵐ[m] fun ξ ↦ (𝐞 (t * h ξ) : ℂ) • f ξ := by
  unfold freeEvolution
  exact Lp.coeFn_mulUnimodularₗᵢ _ _ f

/-- At time zero free evolution fixes every datum. -/
@[simp]
theorem freeEvolution_zero_apply (hh : Measurable h) (f : Lp E p m) :
    freeEvolution hh 0 f = f := by
  apply Lp.ext
  simpa using coeFn_freeEvolution hh 0 f

/-- The group law for free evolution. -/
theorem freeEvolution_add_apply (hh : Measurable h) (s t : ℝ) (f : Lp E p m) :
    freeEvolution hh (s + t) f = freeEvolution hh s (freeEvolution hh t f) := by
  apply Lp.ext
  filter_upwards [coeFn_freeEvolution hh (s + t) f, coeFn_freeEvolution hh t f,
    coeFn_freeEvolution hh s (freeEvolution hh t f)] with ξ hst ht hs
  rw [hst, hs, ht, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]

/-- Evolution backwards in time is the inverse of free evolution. -/
@[simp]
theorem freeEvolution_symm (hh : Measurable h) (t : ℝ) :
    (freeEvolution hh t : Lp E p m ≃ₗᵢ[ℂ] Lp E p m).symm = freeEvolution hh (-t) := by
  ext f : 1
  rw [LinearIsometryEquiv.symm_apply_eq, ← freeEvolution_add_apply, add_neg_cancel,
    freeEvolution_zero_apply]

/-- Evolving backwards undoes evolution forwards. -/
@[simp]
theorem freeEvolution_neg_apply_freeEvolution_apply (hh : Measurable h) (t : ℝ) (f : Lp E p m) :
    freeEvolution hh (-t) (freeEvolution hh t f) = f := by
  rw [← freeEvolution_add_apply, neg_add_cancel, freeEvolution_zero_apply]

/-- Evolving forwards undoes evolution backwards. -/
@[simp]
theorem freeEvolution_apply_freeEvolution_neg_apply (hh : Measurable h) (t : ℝ) (f : Lp E p m) :
    freeEvolution hh t (freeEvolution hh (-t) f) = f := by
  rw [← freeEvolution_add_apply, add_neg_cancel, freeEvolution_zero_apply]

end TauCeti
