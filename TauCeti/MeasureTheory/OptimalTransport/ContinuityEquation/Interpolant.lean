/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Mixture
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Deriv.CountableLevels

/-!
# Interpolants and their marginal velocities

A pair of schedules weights the source and target coordinates of a transport plan. The
interpolant velocity is the marginal velocity of the resulting moving Dirac masses.
Its laws solve the continuity equation. The velocity–denoiser identity reconstructs
the velocity from the conditional mean of the target coordinate, including at times
when the target coefficient vanishes.

## References

* M. S. Albergo and E. Vanden-Eijnden, *Building normalizing flows with stochastic
  interpolants*, ICLR 2023, arXiv:2209.15571, Proposition 4 and Appendix F.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

section Interpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α β : ℝ → ℝ}

/-- The interpolation of a source–target pair using the target schedule `α` and source
schedule `β`. -/
def interpolant (α β : ℝ → ℝ) (t : ℝ) (z : E × E) : E :=
  α t • z.2 + β t • z.1

/-- The evaluation formula for the scheduled interpolant. -/
theorem interpolant_apply (α β : ℝ → ℝ) (t : ℝ) (z : E × E) :
    interpolant α β t z = α t • z.2 + β t • z.1 := (rfl)

/-- The instantaneous velocity of an interpolating source–target pair. -/
noncomputable def interpolantVelocity (α β : ℝ → ℝ) (t : ℝ) (z : E × E) : E :=
  deriv α t • z.2 + deriv β t • z.1

/-- The evaluation formula for the velocity of the interpolating pair. -/
theorem interpolantVelocity_apply (α β : ℝ → ℝ) (t : ℝ) (z : E × E) :
    interpolantVelocity α β t z = deriv α t • z.2 + deriv β t • z.1 := (rfl)

end Interpolant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α β : ℝ → ℝ} {a b : ℝ}

/-- The time derivative of a scheduled interpolant at a time where both schedules are
differentiable. -/
theorem hasDerivAt_interpolant {t : ℝ} (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (z : E × E) :
    HasDerivAt (fun s ↦ interpolant α β s z) (interpolantVelocity α β t z) t := by
  simpa only [interpolant_apply, interpolantVelocity_apply] using
    (hα.hasDerivAt.smul_const z.2).fun_add (hβ.hasDerivAt.smul_const z.1)

variable [MeasurableSpace E] {π : Measure (E × E)} {w : ℝ → E → E}

/-- A measurable field is an interpolant velocity if its flux is the average flux of the
moving Dirac masses along the interpolating pairs. -/
def IsInterpolantVelocity (π : Measure (E × E)) (α β : ℝ → ℝ) (w : ℝ → E → E)
    (a b : ℝ) : Prop :=
  IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
    (fun z t _ ↦ interpolantVelocity α β t z) w a b

/-- An interpolant velocity is the marginal velocity of the scheduled moving Dirac masses. -/
theorem isInterpolantVelocity_iff_isMarginalVelocity :
    IsInterpolantVelocity π α β w a b ↔
      IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
        (fun z t _ ↦ interpolantVelocity α β t z) w a b := (Iff.rfl)

variable [BorelSpace E]

section Measurable

variable [SecondCountableTopology E]

/-- At a fixed time the interpolant is measurable in the source–target pair. -/
@[fun_prop]
theorem measurable_interpolant (α β : ℝ → ℝ) (t : ℝ) :
    Measurable (interpolant α β t : E × E → E) := by
  exact ((continuous_snd.const_smul (α t)).add (continuous_fst.const_smul (β t))).measurable

/-- The mixture of moving Dirac masses is the pushforward of the plan by the interpolant. -/
@[simp]
theorem mixture_dirac_interpolant (π : Measure (E × E)) (α β : ℝ → ℝ) (t : ℝ) :
    mixture π (fun z s ↦ Measure.dirac (interpolant α β s z)) t =
      π.map (interpolant α β t) := by
  rw [mixture_def, Measure.bind_dirac_eq_map _ (measurable_interpolant α β t)]

/-- For moving Dirac masses along an interpolant, the flux through a set averages the
conditional velocities of the pairs whose current position belongs to that set. -/
theorem isMarginalVelocity_dirac_interpolant_iff {v : E × E → ℝ → E} :
    IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
        (fun z t _ ↦ v z t) w a b ↔
      Measurable (uncurry w) ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ s : Set E, MeasurableSet s →
          ∫ x in s, w t x ∂π.map (interpolant α β t) =
            ∫ z in (interpolant α β t) ⁻¹' s, v z t ∂π := by
  classical
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, implies_true, Filter.eventually_true, and_true]
    exact ⟨IsMarginalVelocity.measurable, fun hw ↦
      ⟨hw, by simp only [integral_of_not_completeSpace hE, implies_true, Filter.eventually_true]⟩⟩
  have hflux (t : ℝ) (s : Set E) (hs : MeasurableSet s) :
      (∫ z, ∫ _ in s, v z t ∂Measure.dirac (interpolant α β t z) ∂π) =
        ∫ z in (interpolant α β t) ⁻¹' s, v z t ∂π := by
    rw [← integral_indicator (measurable_interpolant α β t hs)]
    congr with z
    rw [setIntegral_dirac, indicator_apply, mem_preimage]
  constructor
  · intro hw
    exact ⟨hw.measurable, hw.setIntegral_eq.mono fun t ht s hs ↦ by
      simpa only [mixture_dirac_interpolant, hflux t s hs] using ht s hs⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, h.mono fun t ht s hs ↦ by
      simpa only [mixture_dirac_interpolant, hflux t s hs] using ht s hs⟩

private theorem measurable_dirac_interpolant (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun q : (E × E) × ℝ ↦ Measure.dirac (interpolant α β q.2 q.1)) := by
  refine Measure.measurable_dirac.comp ?_
  simp only [interpolant_apply]
  fun_prop

end Measurable

omit [BorelSpace E] in
/-- A finite first moment of the plan bounds the expected length of the scheduled curves. -/
private theorem lintegral_interpolantVelocity_lt_top (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hπ : Integrable id π) :
    (∫⁻ z, (∫⁻ t in Ioo a b, ∫⁻ _ : E, ‖interpolantVelocity α β t z‖ₑ
      ∂Measure.dirac (interpolant α β t z)) ∂π) < ∞ := by
  have hα' := hα.continuous_deriv (by simp)
  have hβ' := hβ.continuous_deriv (by simp)
  obtain ⟨Cα, hCα⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα'.continuousOn (s := Icc a b))
  obtain ⟨Cβ, hCβ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ'.continuousOn (s := Icc a b))
  have hbound (z : E × E) (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖interpolantVelocity α β t z‖ ≤ Cα * ‖z.2‖ + Cβ * ‖z.1‖ := by
    rw [interpolantVelocity_apply]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    gcongr
    · exact hCα t (Ioo_subset_Icc_self ht)
    · exact hCβ t (Ioo_subset_Icc_self ht)
  simp only [lintegral_const, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  have hdom : Integrable (fun z : E × E ↦ Cα * ‖z.2‖ + Cβ * ‖z.1‖) π :=
    (hπ.snd.norm.const_mul _).add (hπ.fst.norm.const_mul _)
  refine lt_of_le_of_lt (b := ∫⁻ z, ENNReal.ofReal (Cα * ‖z.2‖ + Cβ * ‖z.1‖) *
    volume (Ioo a b) ∂π) (lintegral_mono fun z ↦ ?_) ?_
  · calc
      _ ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (Cα * ‖z.2‖ + Cβ * ‖z.1‖) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbound z t ht)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  · rw [lintegral_mul_const' _ _ (by simp)]
    exact ENNReal.mul_lt_top
      ((lintegral_mono fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
          (hasFiniteIntegral_iff_eNorm.1 hdom.hasFiniteIntegral))
      (measure_Ioo_lt_top (μ := volume))

variable [FiniteDimensional ℝ E]

/-- The interpolant laws of a finite plan with finite first moment solve the continuity
equation with any interpolant velocity, provided both schedules are continuously differentiable. -/
theorem IsInterpolantVelocity.isContinuityEquation [IsFiniteMeasure π]
    (hw : IsInterpolantVelocity π α β w a b) (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hπ : Integrable id π) :
    IsContinuityEquation (fun t ↦ π.map (interpolant α β t)) w a b := by
  have hmass : (∫⁻ z, (∫⁻ t in Ioo a b, Measure.dirac (interpolant α β t z) univ) ∂π) < ∞ := by
    simpa using ENNReal.mul_lt_top (measure_Ioo_lt_top (μ := volume) (a := a) (b := b))
      (measure_lt_top π univ)
  have hdirac (z : E × E) :
      IsContinuityEquation (fun t ↦ Measure.dirac (interpolant α β t z))
        (fun t _ ↦ interpolantVelocity α β t z) a b := by
    have hcurve : ContDiff ℝ 1 (fun t ↦ interpolant α β t z) := by
      simp only [interpolant_apply]
      fun_prop
    refine isContinuityEquation_dirac hcurve.continuous.measurable
      hcurve.contDiffOn.absolutelyContinuousOnInterval ?_ (.of_forall fun t _ ↦ ?_)
    · simp only [interpolantVelocity_apply]
      fun_prop
    · exact hasDerivAt_interpolant (hα.differentiable (by simp) t)
        (hβ.differentiable (by simp) t) z
  have hvel : Measurable fun q : (E × E) × ℝ × E ↦ interpolantVelocity α β q.2.1 q.1 := by
    simp only [interpolantVelocity_apply]
    fun_prop
  rw [← funext (mixture_dirac_interpolant π α β)]
  exact
    (isInterpolantVelocity_iff_isMarginalVelocity.mp hw).isContinuityEquation_mixture
      (measurable_dirac_interpolant hα.continuous.measurable hβ.continuous.measurable)
      hvel hmass (lintegral_interpolantVelocity_lt_top hα hβ hπ) (.of_forall hdirac)

/-- At a fixed time, the affine field built from the target-coordinate flux has the
interpolant velocity's set integrals. -/
private theorem setIntegral_interpolantVelocity_of_denoiser {t : ℝ} {D : E → E} {s : Set E}
    (ht : β t = 0 → deriv β t = 0) (hs : MeasurableSet s) (hD : Measurable D)
    (hDi : Integrable D (π.map (interpolant α β t))) (hπ : Integrable Prod.snd π)
    (hflux : ∫ x in s, D x ∂π.map (interpolant α β t) =
        ∫ z in (interpolant α β t) ⁻¹' s, z.2 ∂π) :
    ∫ x in s, (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • D x
        ∂π.map (interpolant α β t) =
      ∫ z in (interpolant α β t) ⁻¹' s, interpolantVelocity α β t z ∂π := by
  let c := deriv β t / β t
  let d := deriv α t - α t * deriv β t / β t
  have hformula (z : E × E) : interpolantVelocity α β t z = c • interpolant α β t z + d • z.2 := by
    rw [interpolantVelocity_apply, interpolant_apply, smul_add, smul_smul, smul_smul,
      add_right_comm, ← add_smul]
    have hc : c * α t + d = deriv α t := by
      dsimp [c, d]
      ring
    have hd : c * β t = deriv β t := by
      by_cases h : β t = 0
      · simp [h, ht h]
      · exact div_mul_cancel₀ _ h
    rw [hc, hd]
  have hmeas := measurable_interpolant (E := E) α β t
  rw [setIntegral_map hs (by fun_prop) hmeas.aemeasurable]
  rw [setIntegral_map hs hD.aestronglyMeasurable hmeas.aemeasurable] at hflux
  have hleft : IntegrableOn (fun z ↦ d • D (interpolant α β t z))
      ((interpolant α β t) ⁻¹' s) π :=
    (hDi.comp_aemeasurable hmeas.aemeasurable).integrableOn.fun_smul d
  have hright : IntegrableOn (fun z : E × E ↦ d • z.2) ((interpolant α β t) ⁻¹' s) π :=
    hπ.integrableOn.fun_smul d
  simp_rw [hformula]
  by_cases hpos : IntegrableOn (fun z ↦ c • interpolant α β t z) ((interpolant α β t) ⁻¹' s) π
  · rw [integral_add hpos hleft, integral_add hpos hright]
    simp only [integral_smul, hflux]
  · -- Adding an integrable target term preserves nonintegrability of the common position term.
    rw [integral_undef (mt (integrable_add_iff_integrable_left' hleft).mp hpos),
      integral_undef (mt (integrable_add_iff_integrable_left' hright).mp hpos)]

/-- The velocity–denoiser identity. If `D` represents the conditional mean of the integrable target
coordinate, the displayed field is an interpolant velocity. The formula uses totalized
division at zeros of the source coefficient, where its derivative vanishes almost everywhere. -/
theorem isInterpolantVelocity_of_denoiser [IsFiniteMeasure π] {D : ℝ → E → E}
    (hD : IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
      (fun z _ _ ↦ z.2) D a b)
    (hα : Measurable α) (hβ : Measurable β) (hπ : Integrable Prod.snd π) :
    IsInterpolantVelocity π α β
      (fun t x ↦ (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • D t x)
      a b := by
  apply isInterpolantVelocity_iff_isMarginalVelocity.mpr
  refine isMarginalVelocity_dirac_interpolant_iff.mpr ⟨?_, ?_⟩
  · have hDmeas : Measurable (fun q : ℝ × E ↦ D q.1 q.2) := hD.measurable
    rw [uncurry_def]
    fun_prop
  have hvol : volume (Ioo a b) < ∞ := measure_Ioo_lt_top
  have hDi := hD.ae_integrable (measurable_dirac_interpolant hα hβ) (by fun_prop)
    (by simpa using ENNReal.mul_lt_top hvol (measure_lt_top π univ))
    (by
      simp only [lintegral_const, Measure.dirac_apply_of_mem (mem_univ _), mul_one,
        Measure.restrict_apply_univ]
      rw [lintegral_mul_const' _ _ hvol.ne]
      exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.1 hπ.hasFiniteIntegral) hvol)
  have hzeros := (Set.countable_singleton (0 : ℝ)).ae_deriv_eq_zero_on_preimage β
    (volume.restrict (Ioo a b))
  filter_upwards [hzeros, (isMarginalVelocity_dirac_interpolant_iff.mp hD).2, hDi]
    with t ht hflux hi
  intro s hs
  rw [mixture_dirac_interpolant] at hi
  exact setIntegral_interpolantVelocity_of_denoiser (fun h ↦ ht (mem_singleton_iff.mpr h)) hs
    (hD.measurable.comp measurable_prodMk_left) hi hπ (hflux s hs)

end TauCeti
