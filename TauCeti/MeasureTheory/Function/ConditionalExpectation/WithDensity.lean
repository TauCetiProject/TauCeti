/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Bochner

/-!
# Bayes' formula for integrable random variables

For a finite measure `Q = μ.withDensity w`, conditional expectation under `Q` is
conditional expectation of the density-weighted variable under `μ`, divided by the
conditional density. The multiplication identity holds `μ`-almost everywhere, even
where the density vanishes, and for every `m`-measurable version (a.e. under `μ`) of the
conditional expectation under `Q`
(`MeasureTheory.condExp_toReal_smul_of_ae_eq_condExp_withDensity`), although such a version is
determined only up to `Q`-null sets. The division identity holds `Q`-almost everywhere; no
strict positivity or equivalence assumption is needed.

The observable may take values in any real Banach space and need only be integrable
under `Q`, not under `μ`. These identities allow conditional prices and martingale
identities to be transported across a change of measure. We use native conditional
expectation, its integral characterization and its unbounded-multiplier pull-out rule.
For equivalent finite measures, the conditional mean of the reciprocal terminal density
is the reciprocal conditional density (`AEMeasurable.condExp_inv_toReal_withDensity`).

For an observable known in `m`, the conditional density replaces the density itself: integrability
and integrals over events of `m` under `Q` are those of the product with the conditional density
under `μ` (`AEStronglyMeasurable.integrable_withDensity_iff_integrable_condExp_toReal_smul`,
`AEStronglyMeasurable.setIntegral_condExp_toReal_smul`). This holds in every real normed space and
is a case of the results for densities on a sub-σ-algebra.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : Ω → ℝ≥0∞} {f : Ω → E}

/-- **Bayes' formula, multiplication form, for a version.** The conditional density times any
`m`-measurable version `F` of the new-measure conditional expectation is the old-measure
conditional expectation of the weighted variable. The version `F` is only determined up to
null sets of the new measure, but the identity holds almost everywhere for the old one. The
observable need not be integrable under the old measure. -/
theorem condExp_toReal_smul_of_ae_eq_condExp_withDensity (hw : AEMeasurable w μ)
    [IsFiniteMeasure (μ.withDensity w)] (hf : Integrable f (μ.withDensity w)) {F : Ω → E}
    (hF : AEStronglyMeasurable[m] F μ) (hFf : F =ᵐ[μ.withDensity w] (μ.withDensity w)[f | m]) :
    (fun x ↦ μ[fun y ↦ (w y).toReal | m] x • F x) =ᵐ[μ]
      μ[fun x ↦ (w x).toReal • f x | m] := by
  by_cases hm : m ≤ mΩ
  swap
  · filter_upwards with x
    simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · filter_upwards with x
    simp [condExp_of_not_sigmaFinite hm hσ]
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (μ.withDensity w))
  have htop := ae_lt_top' hw hmass
  have hwint := integrable_toReal_of_lintegral_ne_top hw hmass
  have hweighted := (integrable_withDensity_iff_integrable_smul₀' hw htop).mp hf
  have hweightedF := (integrable_withDensity_iff_integrable_smul₀' hw htop).mp
    (integrable_condExp.congr hFf.symm)
  have hpull := condExp_smul_of_aestronglyMeasurable_right hwint hweightedF hF
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hweighted
    (fun _ _ _ ↦ integrable_condExp.congr hpull |>.integrableOn) ?_
    (stronglyMeasurable_condExp.aestronglyMeasurable.smul hF)
  intro s hs _
  calc
    ∫ x in s, μ[fun y ↦ (w y).toReal | m] x • F x ∂μ =
        ∫ x in s, μ[fun y ↦ (w y).toReal • F y | m] x ∂μ :=
      setIntegral_congr_ae (hm s hs) (hpull.symm.mono fun _ hx _ ↦ hx)
    _ = ∫ x in s, (w x).toReal • F x ∂μ :=
      setIntegral_condExp hm hweightedF hs
    _ = ∫ x in s, F x ∂μ.withDensity w :=
      (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw.restrict
        (ae_restrict_of_ae htop) _ (hm s hs)).symm
    _ = ∫ x in s, (μ.withDensity w)[f | m] x ∂μ.withDensity w :=
      setIntegral_congr_ae (hm s hs) (hFf.mono fun _ hx _ ↦ hx)
    _ = ∫ x in s, f x ∂μ.withDensity w := setIntegral_condExp hm hf hs
    _ = ∫ x in s, (w x).toReal • f x ∂μ :=
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw.restrict
        (ae_restrict_of_ae htop) _ (hm s hs)

/-- **Bayes' formula, multiplication form.** The conditional density times the
new-measure conditional expectation is the old-measure conditional expectation of
the weighted variable. The observable need not be integrable under the old measure. -/
theorem condExp_toReal_smul_condExp_withDensity (hw : AEMeasurable w μ)
    [IsFiniteMeasure (μ.withDensity w)] (hf : Integrable f (μ.withDensity w)) :
    (fun x ↦ μ[fun y ↦ (w y).toReal | m] x • (μ.withDensity w)[f | m] x) =ᵐ[μ]
      μ[fun x ↦ (w x).toReal • f x | m] :=
  condExp_toReal_smul_of_ae_eq_condExp_withDensity hw hf
    stronglyMeasurable_condExp.aestronglyMeasurable .rfl

/-- The conditional density is strictly positive almost everywhere under the new
measure, even when the original density vanishes on a set of positive old measure. -/
theorem condExp_toReal_pos_withDensity (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)] :
    ∀ᵐ x ∂μ.withDensity w, 0 < μ[fun y ↦ (w y).toReal | m] x := by
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (μ.withDensity w))
  have htop := ae_lt_top' hw hmass
  have hwint := integrable_toReal_of_lintegral_ne_top hw hmass
  apply (ae_withDensity_iff' hw).mpr
  filter_upwards [htop, hwint.ae_pos_imp_condExp_pos hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)] with x hxt hpos hx
  exact hpos (ENNReal.toReal_pos hx hxt.ne)

/-- **Bayes' formula** for a Banach-valued integrable observable. Division is expressed
as scalar multiplication by the inverse conditional density. Equality is under the
new measure, so the formula also permits densities which vanish. -/
theorem condExp_withDensity (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)]
    (hf : Integrable f (μ.withDensity w)) :
    (μ.withDensity w)[f | m] =ᵐ[μ.withDensity w]
      fun x ↦ (μ[fun y ↦ (w y).toReal | m] x)⁻¹ •
        μ[fun y ↦ (w y).toReal • f y | m] x := by
  have hmul := (withDensity_absolutelyContinuous μ w).ae_le
    (condExp_toReal_smul_condExp_withDensity (m := m) hw hf)
  filter_upwards [hmul, condExp_toReal_pos_withDensity hm hw] with x hx hpos
  rw [← hx, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- **Bayes' formula** for a real integrable observable, in quotient notation.
The new-measure conditional mean is the density-weighted conditional mean divided
by the conditional density. -/
theorem condExp_withDensity_eq_div {f : Ω → ℝ} (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hw : AEMeasurable w μ)
    [IsFiniteMeasure (μ.withDensity w)] (hf : Integrable f (μ.withDensity w)) :
    (μ.withDensity w)[f | m] =ᵐ[μ.withDensity w]
      fun x ↦ μ[fun y ↦ (w y).toReal * f y | m] x /
        μ[fun y ↦ (w y).toReal | m] x := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using condExp_withDensity hm hw hf

/-- On events in `m`, a finite measure `μ.withDensity w` is given by any version `g` of the
conditional density. -/
theorem withDensity_apply_eq_setLIntegral_of_ae_eq_condExp (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)]
    {g : Ω → ℝ} (hg : g =ᵐ[μ] μ[fun y ↦ (w y).toReal | m]) {s : Set Ω} (hs : MeasurableSet[m] s) :
    μ.withDensity w s = ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ := by
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (μ.withDensity w))
  rw [withDensity_apply _ (hm s hs), ← setLIntegral_condLExp hm μ w hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hg, toReal_condLExp m hw hmass, condLExp_lt_top hmass] with x h1 h2 h3
  rw [h1, ← h2, ENNReal.ofReal_toReal h3.ne]

omit [CompleteSpace E] in
/-- For a finite measure `μ.withDensity w`, a function known in `m` up to `μ`-almost-everywhere
equality is integrable under this measure if and only if its product with the conditional density
is integrable under the original measure. -/
theorem AEStronglyMeasurable.integrable_withDensity_iff_integrable_condExp_toReal_smul
    (hf : AEStronglyMeasurable[m] f μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hw : AEMeasurable w μ)
    [IsFiniteMeasure (μ.withDensity w)] :
    Integrable f (μ.withDensity w) ↔
      Integrable (fun x ↦ μ[fun y ↦ (w y).toReal | m] x • f x) μ := by
  rw [integrable_congr ((withDensity_absolutelyContinuous μ w).ae_le hf.ae_eq_mk),
    integrable_iff_integrable_smul_of_forall_setLIntegral_eq hm
      (stronglyMeasurable_condExp.mono hm).measurable.aemeasurable
      (condExp_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg))
      (fun _ ↦ withDensity_apply_eq_setLIntegral_of_ae_eq_condExp hm hw .rfl)
      hf.stronglyMeasurable_mk]
  exact integrable_congr (hf.ae_eq_mk.mono fun x hx ↦ by simp only [hx])

omit [CompleteSpace E] in
/-- On events in `m`, integration against the conditional density is integration
under the finite measure `μ.withDensity w`, for an observable which is `m`-strongly measurable
up to `μ`-almost-everywhere equality. No integrability is assumed. -/
theorem AEStronglyMeasurable.setIntegral_condExp_toReal_smul
    (hf : AEStronglyMeasurable[m] f μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hw : AEMeasurable w μ)
    [IsFiniteMeasure (μ.withDensity w)] {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ x in s, μ[fun y ↦ (w y).toReal | m] x • f x ∂μ = ∫ x in s, f x ∂μ.withDensity w := by
  have hmk : f =ᵐ[μ.withDensity w] hf.mk f :=
    (withDensity_absolutelyContinuous μ w).ae_le hf.ae_eq_mk
  rw [setIntegral_congr_ae (hm s hs) (hmk.mono fun _ h _ ↦ h),
    setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq hm
      (stronglyMeasurable_condExp.mono hm).measurable.aemeasurable
      (condExp_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg))
      (fun _ ↦ withDensity_apply_eq_setLIntegral_of_ae_eq_condExp hm hw .rfl)
      hf.stronglyMeasurable_mk hs]
  exact setIntegral_congr_ae (hm s hs) (hf.ae_eq_mk.mono fun x hx _ ↦ by simp only [hx])

/-- For an equivalent finite density change, the conditional expectation of the reciprocal
terminal density is the reciprocal conditional density. This is the reverse density process;
the reciprocal need not be integrable under the original measure. -/
theorem _root_.AEMeasurable.condExp_inv_toReal_withDensity [IsFiniteMeasure μ]
    (hw : AEMeasurable w μ) [IsFiniteMeasure (μ.withDensity w)]
    (hpos : ∀ᵐ x ∂μ, w x ≠ 0) :
    (μ.withDensity w)[fun x ↦ ((w x).toReal)⁻¹ | m] =ᵐ[μ.withDensity w]
      fun x ↦ (μ[fun y ↦ (w y).toReal | m] x)⁻¹ := by
  by_cases hm : m ≤ mΩ
  swap
  · simp only [condExp_of_not_le hm, Pi.zero_apply, inv_zero]
    exact Filter.EventuallyEq.rfl
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (μ.withDensity w))
  have hcancel : (fun x ↦ (w x).toReal * ((w x).toReal)⁻¹) =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hpos, ae_lt_top' hw hmass] with x hx hxt
    exact mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hx, hxt.ne⟩)
  have hce : μ[fun x ↦ (w x).toReal * ((w x).toReal)⁻¹ | m] =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    simpa only [condExp_const hm] using condExp_congr_ae (m := m) hcancel
  filter_upwards [condExp_withDensity_eq_div hm hw hw.integrable_inv_toReal_withDensity,
    (withDensity_absolutelyContinuous μ w).ae_le hce] with x hx hcx
  simpa only [hcx, one_div] using hx

end MeasureTheory
