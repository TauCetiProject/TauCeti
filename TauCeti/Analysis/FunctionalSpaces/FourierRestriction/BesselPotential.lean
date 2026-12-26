/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.TimeTrace
public import TauCeti.Analysis.Sobolev.BesselPotential.WeightedL2
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Unimodular
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Free evolution and the time Sobolev norm

For `H = L²(w² m; E)`, undoing the free evolution `U_h(t)` identifies the Fourier restriction
space `X^{w,b}_h` isometrically with `H^b(ℝ; H)`. The Fourier transform in time of the resulting
function is the family of sections `σ ↦ F(σ + h(·), ·)` indexed by modulation. This is the
change of variables in Ginibre, *Le problème de Cauchy pour des EDP semi-linéaires périodiques
en variables d'espace*, Séminaire Bourbaki 796, (3.7)–(3.9).

We use the shear isometry, `MeasureTheory.Lp.curryEquiv` and
`BesselPotentialSpace.fourierFunₗᵢ`. The change of variables separates the time and space
factors of a time-localized free solution, giving the exact norm needed for the linear term
of the integral equation.
-/

public section

noncomputable section

open MeasureTheory BesselPotentialSpace
open scoped FourierTransform ENNReal Real RealInnerProductSpace

namespace TauCeti

variable {Ξ : Type*} [MeasurableSpace Ξ] {m : Measure Ξ} {h w : Ξ → ℝ} {b : ℝ}

/-- At zero dispersion the restriction measure is the product of the Sobolev measure in
time frequency with `w² m` in space frequency. -/
theorem fourierRestrictionMeasure_zero [SFinite m] (hw : Measurable w) (b : ℝ) :
    fourierRestrictionMeasure m 0 w b =
      (volume.withDensity fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)).prod
        (m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)) := by
  rw [fourierRestrictionMeasure_def, prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨σ, ξ⟩
  simp [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

section FreeEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Free evolution `U_h(t)` on spatial Fourier data for a measurable dispersion relation `h`.
The measure can incorporate the spatial Sobolev weight. -/
def freeEvolution (hh : Measurable h) (t : ℝ) : Lp E 2 m ≃ₗᵢ[ℂ] Lp E 2 m :=
  Lp.mulUnimodularₗᵢ E 2 (fun ξ ↦ (𝐞 (t * h ξ) : ℂ))
    ((continuous_subtypeVal.comp Real.continuous_fourierChar).measurable.comp
      (measurable_const.mul hh)).aestronglyMeasurable (.of_forall fun _ ↦ by simp)

/-- Free evolution multiplies spatial Fourier data by the phase `e^{2πith(ξ)}`. -/
theorem coeFn_freeEvolution (hh : Measurable h) (t : ℝ) (f : Lp E 2 m) :
    freeEvolution hh t f =ᵐ[m] fun ξ ↦ (𝐞 (t * h ξ) : ℂ) • f ξ := by
  unfold freeEvolution
  exact Lp.coeFn_mulUnimodularₗᵢ _ _ f

/-- At time zero free evolution fixes every datum. -/
@[simp]
theorem freeEvolution_zero_apply (hh : Measurable h) (f : Lp E 2 m) :
    freeEvolution hh 0 f = f := by
  apply Lp.ext
  simpa using coeFn_freeEvolution hh 0 f

/-- The group law for free evolution. -/
theorem freeEvolution_add_apply (hh : Measurable h) (s t : ℝ) (f : Lp E 2 m) :
    freeEvolution hh (s + t) f = freeEvolution hh s (freeEvolution hh t f) := by
  apply Lp.ext
  filter_upwards [coeFn_freeEvolution hh (s + t) f, coeFn_freeEvolution hh t f,
    coeFn_freeEvolution hh s (freeEvolution hh t f)] with ξ hst ht hs
  rw [hst, hs, ht, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]

/-- Evolution backwards in time is the inverse of free evolution. -/
@[simp]
theorem freeEvolution_symm (hh : Measurable h) (t : ℝ) :
    (freeEvolution hh t : Lp E 2 m ≃ₗᵢ[ℂ] Lp E 2 m).symm = freeEvolution hh (-t) := by
  ext f : 1
  rw [LinearIsometryEquiv.symm_apply_eq, ← freeEvolution_add_apply, add_neg_cancel,
    freeEvolution_zero_apply]

end FreeEvolution

namespace FourierRestrictionSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SigmaFinite m]

local notation "H" => Lp E 2 (m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2))

/-- Undo the free evolution, identifying `X^{w,b}_h` with the Sobolev space of order `b`
in time with values in `L²(w² m; E)`. -/
def besselPotentialEquiv (hh : Measurable h) (hw : Measurable w) :
    FourierRestrictionSpace E m h w b ≃ₗᵢ[ℂ] H^{b}(ℝ, H) :=
  (shearEquiv ℂ measurable_zero hh hw).trans <|
    (castLpₗᵢ (fourierRestrictionMeasure_zero hw b)).trans <|
      (Lp.curryEquiv (p := 2) ℂ E _ _ ENNReal.ofNat_ne_top).trans (fourierFunₗᵢ ℝ H b).symm

/-- The transform in time after undoing the evolution is the family of sections at
constant modulation. -/
theorem fourierFun_besselPotentialEquiv (hh : Measurable h) (hw : Measurable w)
    (F : FourierRestrictionSpace E m h w b) :
    ∀ᵐ σ : ℝ, ((besselPotentialEquiv hh hw F).fourierFun σ : H) =ᵐ[
      m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)] fun ξ ↦ F (σ + h ξ, ξ) := by
  let G := shearEquiv ℂ measurable_zero hh hw F
  let ν := volume.withDensity fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)
  let μ := m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)
  let g : Lp E 2 (ν.prod μ) := castLpₗᵢ (𝕜 := ℂ) (fourierRestrictionMeasure_zero hw b) G
  have hac : volume ≪ ν := absolutelyContinuous_withDensity_ofReal (by fun_prop)
    (.of_forall fun _ ↦ by positivity)
  have hG : G =ᵐ[ν.prod μ] fun p ↦ F (p.1 + h p.2, p.2) := by
    simpa only [fourierRestrictionMeasure_zero hw b, Pi.zero_apply, sub_zero] using
      (coeFn_shearEquiv (𝕜 := ℂ) measurable_zero hh hw F)
  rw [besselPotentialEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, Lp.curryEquiv_apply]
  filter_upwards [fourierFun_fourierFunₗᵢ_symm (Lp.curryₗᵢ (p := 2) ℂ E ν μ ENNReal.ofNat_ne_top g),
    hac.ae_le (Lp.ae_ae_curryₗᵢ_apply ℂ ENNReal.ofNat_ne_top g),
    hac.ae_le (Measure.ae_ae_of_ae_prod hG)] with σ hσ h₁ h₂
  rw [hσ]
  filter_upwards [h₁, h₂] with ξ hξ hξ'
  exact hξ.trans ((coeFn_castLpₗᵢ (𝕜 := ℂ) _ G _).trans hξ')

/-- The time-localized free solution as a continuous bilinear map in the time factor
and the initial data. In the modulation variable it is the elementary tensor
`σ ↦ η̂(σ) • f`, so the construction makes sense for every real order `b`. -/
def cutoffFreeSolution (hh : Measurable h) (hw : Measurable w) :
    H^{b}(ℝ, ℂ) →L[ℂ] H →L[ℂ] FourierRestrictionSpace E m h w b :=
  let ν := volume.withDensity fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)
  let T := (fourierFunₗᵢ ℝ H b).symm.trans (besselPotentialEquiv hh hw).symm
  (ContinuousLinearMap.compL ℂ H _ _ T.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((ContinuousLinearMap.lsmul (E := H) ℂ ℂ).flip.compLpL₂ 2 ν).flip.comp
      (fourierFunₗᵢ ℝ ℂ b).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Undoing the evolution leaves just the time factor times the initial data. -/
@[simp]
theorem besselPotentialEquiv_cutoffFreeSolution (hh : Measurable h) (hw : Measurable w)
    (η : H^{b}(ℝ, ℂ)) (f : H) :
    besselPotentialEquiv hh hw (cutoffFreeSolution hh hw η f) =
      (fourierFunₗᵢ ℝ H b).symm
        ((ContinuousLinearMap.toSpanSingleton ℂ f).compLp (fourierFunₗᵢ ℝ ℂ b η)) := by
  simp [cutoffFreeSolution]

/-- **Exact free solution estimate**. The restriction norm of `η(t) U_h(t) f` is the product
of the time Sobolev norm of `η` and the spatial norm of `f`. -/
@[simp]
theorem norm_cutoffFreeSolution (hh : Measurable h) (hw : Measurable w)
    (η : H^{b}(ℝ, ℂ)) (f : H) : ‖cutoffFreeSolution hh hw η f‖ = ‖η‖ * ‖f‖ := by
  rw [← (besselPotentialEquiv hh hw).norm_map, besselPotentialEquiv_cutoffFreeSolution,
    LinearIsometryEquiv.norm_map, Lp.norm_toSpanSingleton_compLp, LinearIsometryEquiv.norm_map]

private theorem fourierFun_besselPotentialEquiv_cutoffFreeSolution
    (hh : Measurable h) (hw : Measurable w) (η : H^{b}(ℝ, ℂ)) (f : H) :
    (besselPotentialEquiv hh hw (cutoffFreeSolution hh hw η f)).fourierFun =ᵐ[volume]
      fun σ ↦ η.fourierFun σ • f := by
  rw [besselPotentialEquiv_cutoffFreeSolution]
  have hac : volume ≪ volume.withDensity (fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)) :=
    absolutelyContinuous_withDensity_ofReal (by fun_prop) (.of_forall fun _ ↦ by positivity)
  let L := ContinuousLinearMap.toSpanSingleton ℂ f
  refine (fourierFun_fourierFunₗᵢ_symm _).trans ?_
  filter_upwards [hac.ae_le (L.coeFn_compLp (fourierFunₗᵢ ℝ ℂ b η)),
    coeFn_fourierFunₗᵢ η] with σ hL hη
  exact hL.trans (congrArg L hη)

/-- The space-time Fourier transform of a localized free solution is the translate of
the time Fourier transform by the dispersion relation, times the initial data. -/
theorem coeFn_cutoffFreeSolution (hh : Measurable h) (hw : Measurable w)
    (η : H^{b}(ℝ, ℂ)) (f : H) :
    cutoffFreeSolution hh hw η f =ᵐ[fourierRestrictionMeasure m h w b]
      fun p ↦ η.fourierFun (p.1 - h p.2) • f p.2 := by
  let F := cutoffFreeSolution hh hw η f
  let ν := volume.withDensity fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)
  let μ := m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hprod : (fun p : ℝ × Ξ ↦ F (p.1 + h p.2, p.2)) =ᵐ[ν.prod μ]
      fun p ↦ η.fourierFun p.1 • f p.2 := by
    have hη := η.aestronglyMeasurable_fourierFun.mono_ac hac
    have hshift : Measurable (fun p : ℝ × Ξ ↦ (p.1 + h p.2, p.2)) := by fun_prop
    have hF := (Lp.stronglyMeasurable F).comp_measurable hshift
    refine (Measure.ae_prod_iff_ae_ae₀ (hF.aestronglyMeasurable.nullMeasurableSet_eq_fun
      (hη.comp_fst.smul (Lp.aestronglyMeasurable f).comp_snd))).mpr ?_
    filter_upwards [hac.ae_le (fourierFun_besselPotentialEquiv hh hw F),
      hac.ae_le (fourierFun_besselPotentialEquiv_cutoffFreeSolution hh hw η f)] with σ hσ he
    dsimp only [F] at hσ
    rw [he] at hσ
    exact hσ.symm.trans (Lp.coeFn_smul _ _)
  have hshear := measurePreserving_fourierRestrictionMeasure_shear (m := m) hh measurable_zero hw b
  rw [fourierRestrictionMeasure_zero hw b] at hshear
  simpa only [Filter.EventuallyEq, Pi.zero_apply, zero_sub, ← sub_eq_add_neg, sub_add_cancel] using
    hshear.quasiMeasurePreserving.ae hprod

/-- Above the trace threshold, free evolution takes the continuous Sobolev representative
back to the original time trace, at every time. -/
theorem timeTrace_eq_freeEvolution (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (t : ℝ) (F : FourierRestrictionSpace E m h w b) :
    timeTrace hh hw hb t F = freeEvolution hh t
      (toZeroAtInfty (by simp; linarith) (besselPotentialEquiv hh hw F) t) := by
  let v := besselPotentialEquiv hh hw F
  have hd : (Module.finrank ℝ ℝ : ℝ) < 2 * b := by simp; linarith
  have hcoe : (𝓕⁻ v.fourierFun t : H) =ᵐ[m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)]
      fun ξ ↦ 𝓕⁻ (fun σ ↦ F (σ + h ξ, ξ)) t := by
    simp_rw [Real.fourierInv_eq, Circle.smul_def]
    have hc : Continuous (fun σ : ℝ ↦ (𝐞 ⟪σ, t⟫ : ℂ)) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
    have hi := integrable_fourierFun hd v
    have hint : Integrable (fun σ : ℝ ↦ (𝐞 ⟪σ, t⟫ : ℂ) • v.fourierFun σ) := by
      rw [← integrable_norm_iff (hc.aestronglyMeasurable.fun_smul hi.1)]
      simpa [norm_smul] using hi.norm
    refine hint.coeFn_integral_Lp
      (X := fun σ ξ ↦ (𝐞 ⟪σ, t⟫ : ℂ) • F (σ + h ξ, ξ)) ?_ ?_
    · have hshift : Measurable (fun p : ℝ × Ξ ↦ (p.1 + h p.2, p.2)) := by fun_prop
      exact hc.aestronglyMeasurable.comp_fst.fun_smul
        ((Lp.stronglyMeasurable F).comp_measurable hshift).aestronglyMeasurable
    · filter_upwards [fourierFun_besselPotentialEquiv hh hw F] with σ hσ
      exact (Lp.coeFn_smul _ _).trans (hσ.mono fun ξ hξ ↦ congrArg ((𝐞 ⟪σ, t⟫ : ℂ) • ·) hξ)
  rw [toZeroAtInfty_eq_fourierInv_fourierFun]
  apply Lp.ext
  filter_upwards [coeFn_timeTrace hh hw hb t F,
    coeFn_freeEvolution hh t (𝓕⁻ v.fourierFun t), hcoe] with ξ hξ he hσ
  rw [hξ, he, hσ]
  simpa only [sub_add_cancel, Real.inner_apply, mul_comm (h ξ), Circle.smul_def] using
    fourierInv_comp_sub_const (fun σ ↦ F (σ + h ξ, ξ)) (h ξ) t

/-- In the time domain the localized solution at `t` is exactly `η(t) U_h(t) f`. -/
@[simp]
theorem timeTrace_cutoffFreeSolution (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (t : ℝ) (η : H^{b}(ℝ, ℂ)) (f : H) :
    timeTrace hh hw hb t (cutoffFreeSolution hh hw η f) =
      toZeroAtInfty (by simp; linarith) η t • freeEvolution hh t f := by
  rw [timeTrace_eq_freeEvolution, toZeroAtInfty_eq_fourierInv_fourierFun,
    toZeroAtInfty_eq_fourierInv_fourierFun,
    Real.fourierInv_congr_ae (fourierFun_besselPotentialEquiv_cutoffFreeSolution hh hw η f),
    fourierInv_smul_const, map_smul]

end FourierRestrictionSpace

end TauCeti
