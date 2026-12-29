/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.StochasticIntegral.SqNorm.Integral

/-!
# Expectations of the integral of a squared norm against an increasing process

Let `A` be a real process whose paths have Stieltjes measures `dA(ω)` depending measurably on `ω`,
for example a process with measurable values and nondecreasing right-continuous paths
(`TauCeti.measurable_stieltjesMeasureOfMono`). Let `μ` be the Doléans measure of `A`. For a process
`V` which is almost everywhere strongly measurable for `μ`, and an event `S`, this file proves:

* the integral of `‖V‖²` over the rectangle `(s, t] × S` for `μ` is the expectation on `S` of
  `∫_{(s, t]} ‖V‖² dA`, with values in `[0, ∞]`. Both sides may be infinite;
* if `∫_{(⊥, t] × Ω} ‖V‖² dμ < ∞` and `s ≤ t`, then the expectation on `S` of the increment over
  `(s, t]` of the real process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` (`TauCeti.sqNormIntegral`) is
  `∫_{(s, t] × S} ‖V‖² dμ`.

No filtration is involved.

## Main statements

* `MeasureTheory.AEStronglyMeasurable.setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod`: the
  integral of `‖V‖²` over a rectangle for `μ` is an iterated integral, without a finiteness
  condition.
* `MeasureTheory.AEStronglyMeasurable.ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top`,
  `MeasureTheory.AEStronglyMeasurable.integrable_sqNormIntegral`: if `‖V‖²` has a finite integral
  over `(⊥, t] × Ω` for `μ`, then `∫_{(⊥, t]} ‖V‖² dA` is almost surely finite and is integrable.
* `MeasureTheory.AEStronglyMeasurable.setLIntegral_ofReal_sqNormIntegral_sub`,
  `MeasureTheory.AEStronglyMeasurable.setIntegral_sqNormIntegral_sub`: under the same finiteness
  condition, the expectations of the increments, as a Lebesgue integral and as a Bochner integral.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open Function Set TauCeti
open scoped ENNReal

namespace MeasureTheory.AEStronglyMeasurable

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {P : Measure Ω} [SFinite P] [SeminormedAddCommGroup E] {A : ι → Ω → ℝ} {V : ι → Ω → E}
  (hV : AEStronglyMeasurable (uncurry V) (P.doleansMeasureOfMono A))
  (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))

include hV hA

/-- The integral `∫_{(s, t]} ‖V‖² dA`, with values in `[0, ∞]`, is an almost everywhere measurable
function of `ω`. -/
theorem aemeasurable_setLIntegral_eNorm_sq_stieltjesMeasureOfMono (s t : ι) :
    AEMeasurable (fun ω ↦ ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω)) P := by
  convert ((hV.eNorm.pow_const 2).indicator
    (measurableSet_Ioc (a := s) (b := t) |>.prod .univ)).lintegral_stieltjesMeasureOfMono hA
    using 2 with ω
  rw [← lintegral_indicator measurableSet_Ioc]
  simp [indicator]

/-- The integral of `‖V‖²` over a rectangle `(s, t] × S` for the Doléans measure of `A` is the
expectation of `∫_{(s, t]} ‖V‖² dA` on `S`. -/
theorem setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod (s t : ι) {S : Set Ω}
    (hS : MeasurableSet S) :
    ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A
      = ∫⁻ ω in S, ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  have hm : MeasurableSet (Ioc s t ×ˢ S) := measurableSet_Ioc.prod hS
  rw [← lintegral_indicator hm, ← lintegral_indicator hS]
  refine (Measure.lintegral_doleansMeasureOfMono hA
    ((hV.eNorm.pow_const 2).indicator hm)).trans (lintegral_congr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · rw [indicator_of_mem hω, ← lintegral_indicator measurableSet_Ioc]
    simp [indicator, hω]
  · simp [hω]

variable [OrderBot ι] {s t : ι}
  (hfin : ∫⁻ p in Ioc ⊥ t ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞)

include hfin

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then almost
surely `∫_{(⊥, t]} ‖V‖² dA` is finite. -/
theorem ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top :
    ∀ᵐ ω ∂P, ∫⁻ u in Ioc ⊥ t, ‖V u ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ≠ ∞ := by
  rw [hV.setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod hA _ _ .univ, setLIntegral_univ]
    at hfin
  exact (ae_lt_top' (hV.aemeasurable_setLIntegral_eNorm_sq_stieltjesMeasureOfMono hA ⊥ t)
    hfin).mono fun ω h ↦ h.ne

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then for
`s ≤ t` the expectation of the increment over `(s, t]` of `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, on an event `S`,
is the integral of `‖V‖²` over `(s, t] × S` for the Doléans measure of `A`. -/
theorem setLIntegral_ofReal_sqNormIntegral_sub (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet S) :
    ∫⁻ ω in S, ENNReal.ofReal (sqNormIntegral A V t ω - sqNormIntegral A V s ω) ∂P
      = ∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A := by
  rw [hV.setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod hA _ _ hS]
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [hV.ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top hA hfin]
    with ω hω _ using ofReal_sqNormIntegral_sub hω hst

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then the
random variable `∫_{(⊥, t]} ‖V‖² dA` is integrable. -/
theorem integrable_sqNormIntegral : Integrable (sqNormIntegral A V t) P := by
  rw [funext (sqNormIntegral_def A V t)]
  refine integrable_toReal_of_lintegral_ne_top
    (hV.aemeasurable_setLIntegral_eNorm_sq_stieltjesMeasureOfMono hA ⊥ t) ?_
  rwa [← setLIntegral_univ, ← hV.setLIntegral_eNorm_sq_doleansMeasureOfMono_Ioc_prod hA _ _ .univ]

/-- If `‖V‖²` has a finite integral over `(⊥, t] × Ω` for the Doléans measure of `A`, then for
`s ≤ t` the expectation of the increment over `(s, t]` of `t ↦ ∫_{(⊥, t]} ‖V‖² dA`, on an event `S`,
is the integral of `‖V‖²` over `(s, t] × S` for the Doléans measure of `A`. Here the expectation is
a Bochner integral. -/
theorem setIntegral_sqNormIntegral_sub (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet S) :
    ∫ ω in S, (sqNormIntegral A V t ω - sqNormIntegral A V s ω) ∂P
      = (∫⁻ p in Ioc s t ×ˢ S, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A).toReal := by
  have hfin_s : ∫⁻ p in Ioc ⊥ s ×ˢ univ, ‖V p.1 p.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set (prod_mono_left (Ioc_subset_Ioc_right hst)))
  have hsub : Integrable (fun ω ↦ sqNormIntegral A V t ω - sqNormIntegral A V s ω) P :=
    (hV.integrable_sqNormIntegral hA hfin).sub (hV.integrable_sqNormIntegral hA hfin_s)
  rw [← hV.setLIntegral_ofReal_sqNormIntegral_sub hA hfin hst hS,
    integral_eq_lintegral_of_nonneg_ae ?_ hsub.aestronglyMeasurable.restrict]
  filter_upwards [ae_restrict_of_ae
    (hV.ae_setLIntegral_eNorm_sq_stieltjesMeasureOfMono_ne_top hA hfin)] with ω hω
  rw [Pi.zero_apply, sub_nonneg, sqNormIntegral_def, sqNormIntegral_def]
  exact ENNReal.toReal_mono hω (lintegral_mono_set (Ioc_subset_Ioc_right hst))

end MeasureTheory.AEStronglyMeasurable
