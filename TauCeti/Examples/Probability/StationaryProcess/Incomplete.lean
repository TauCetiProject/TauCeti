/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.Lp.Deriv

/-!
# Stationary families in an incomplete space

For a finite measure `μ` on the line, the exponentials `e_t(ξ) = exp (2πitξ)` form a stationary
family with spectral measure `μ`, which we regard as a family in its own linear span
`MeasureTheory.Measure.expSpan μ`, a subspace of `L²(μ)` that need not be closed. Every element of
the span is almost everywhere a bounded continuous function. If `μ` charges every nonempty open set,
as a nondegenerate Gaussian law does, the span is therefore incomplete, and the family shows that
completeness cannot be dropped from the following statements.

* The spectral isometry (`TauCeti.IsInnerStationary.spectralIsometry`): no linear isometry from
  `L²(μ)` into the span sends `e_t` to `e_t`
  (`MeasureTheory.Measure.not_exists_linearIsometry_expLp_eq_expSpanFamily`).
* Weak convergence of the periodogram
  (`TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram`): it fails for every nonzero
  stationary family, continuous at `0`, in an incomplete space
  (`TauCeti.IsInnerStationary.not_forall_tendsto_integral_mul_periodogram`), because the
  integrals defining the periodogram are `0` by convention.
* Differentiability of a stationary family with a finite second spectral moment: the derivative
  of `e_t` in `L²(μ)` would be `2πiξ e_t(ξ)`, which is unbounded, so the family in its span is not
  differentiable at any time (`MeasureTheory.Measure.not_differentiableAt_expSpanFamily`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real TauCeti Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace MeasureTheory.Measure

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- The exponentials `ξ ↦ exp (2πitξ)` as a family in their linear span. -/
def expSpanFamily (t : ℝ) : expSpan μ :=
  ⟨μ.expLp (2 * π * t), μ.expLp_mem_expSpan _⟩

@[simp] theorem coe_expSpanFamily (t : ℝ) : (expSpanFamily μ t : Lp ℂ 2 μ) = μ.expLp (2 * π * t) :=
  (rfl)

/-- The exponentials in their span are stationary. -/
theorem isInnerStationary_expSpanFamily : IsInnerStationary ℂ (expSpanFamily μ) :=
  isInnerStationary_iff.mpr fun s t ↦ by
    simpa only [Submodule.coe_inner, coe_expSpanFamily] using
      isInnerStationary_iff.1 μ.isInnerStationary_expLp s t

/-- The exponentials in their span have spectral measure `μ`. -/
@[simp] theorem spectralMeasure_expSpanFamily : spectralMeasure (expSpanFamily μ) = μ := by
  have h : autocov (expSpanFamily μ) = autocov fun t : ℝ ↦ μ.expLp (2 * π * t) := by
    funext τ
    simp only [autocov_def, Submodule.coe_inner, coe_expSpanFamily]
  rw [spectralMeasure_def, h, ← spectralMeasure_def, μ.spectralMeasure_expLp]

/-- The exponentials in their span depend continuously on time. -/
theorem continuous_expSpanFamily : Continuous (expSpanFamily μ) := by
  refine (isInnerStationary_expSpanFamily μ).continuous_of_continuousAt_zero ?_
  rw [← (isInnerStationary_expSpanFamily μ).continuousAt_autocov_zero_iff]
  have h : autocov (expSpanFamily μ) = fun τ ↦ charFun μ (2 * π * τ) := by
    funext τ
    simp [autocov_def, Submodule.coe_inner]
  rw [h]
  exact (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_mul _)).continuousAt

/-- If `μ` charges every nonempty open set, the exponentials in their span have no spectral
isometry: `TauCeti.IsInnerStationary.spectralIsometry` needs completeness. -/
theorem not_exists_linearIsometry_expLp_eq_expSpanFamily [μ.IsOpenPosMeasure] :
    ¬∃ U : Lp ℂ 2 (spectralMeasure (expSpanFamily μ)) →ₗᵢ[ℂ] expSpan μ,
      ∀ t : ℝ, U ((spectralMeasure (expSpanFamily μ)).expLp (2 * π * t)) = expSpanFamily μ t := by
  suffices ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν = μ →
      ¬∃ U : Lp ℂ 2 ν →ₗᵢ[ℂ] expSpan μ, ∀ t : ℝ, U (ν.expLp (2 * π * t)) = expSpanFamily μ t from
    this _ (spectralMeasure_expSpanFamily μ)
  rintro ν _ rfl ⟨U, hU⟩
  -- Composed with the inclusion, `U` fixes the exponentials, whose span is dense.
  have hid : (expSpan ν).subtypeL ∘L U.toContinuousLinearMap = .id ℂ _ :=
    ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 ν.span_expLp_two_pi_mul_closure_eq_top)
      (by rintro _ ⟨t, rfl⟩; simp [hU])
  refine expSpan_ne_top ν (eq_top_iff.2 fun f _ ↦ ?_)
  have hf : (U f : Lp ℂ 2 ν) = f := congr($hid f)
  exact hf ▸ (U f).property

/-- If `μ` charges every nonempty open set, the exponentials in their span are not differentiable
at any time, whether or not `μ` has a finite second moment. -/
theorem not_differentiableAt_expSpanFamily [μ.IsOpenPosMeasure] (t : ℝ) :
    ¬DifferentiableAt ℝ (expSpanFamily μ) t := by
  intro h
  obtain ⟨g, hg⟩ := exists_boundedContinuousFunction_ae_eq_of_mem_expSpan
    (deriv (expSpanFamily μ) t).property
  have hD : HasDerivAt (fun s : ℝ ↦ μ.expLp (2 * π * s))
      ((deriv (expSpanFamily μ) t : expSpan μ) : Lp ℂ 2 μ) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      Submodule.subtypeL_apply, coe_expSpanFamily] using
      ((expSpan μ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  -- The derivative in `L²(μ)` is the pointwise derivative `2πiξ exp (2πitξ)`.
  have hd (ξ s : ℝ) : HasDerivAt (fun s : ℝ ↦ cexp ((⟪ξ, 2 * π * s⟫_ℝ : ℂ) * I))
      (cexp ((⟪ξ, 2 * π * s⟫_ℝ : ℂ) * I) * (((2 * π * ξ : ℝ) : ℂ) * I)) s := by
    simpa [Real.inner_apply, mul_comm, mul_left_comm] using
      (((hasDerivAt_id s).const_mul (2 * π * ξ)).ofReal_comp.mul_const I).cexp
  have heq := Measure.eq_of_ae_eq (hg.symm.trans <| ae_eq_of_hasDerivAt_Lp
    (f' := fun s ξ ↦ cexp ((⟪ξ, 2 * π * s⟫_ℝ : ℂ) * I) * (((2 * π * ξ : ℝ) : ℂ) * I)) hD
    (.of_forall fun s ↦ μ.coeFn_expLp (2 * π * s)) (.of_forall fun ξ ↦ hd ξ t))
    g.continuous (by fun_prop)
  have hnorm (ξ : ℝ) : ‖g ξ‖ = ‖2 * π * ξ‖ := by
    simp only [congr_fun heq ξ, norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_I, one_mul,
      mul_one]
  -- At `ξ = ‖g‖ + 1` this modulus is greater than `‖g‖`.
  have hle : 2 * π * (‖g‖ + 1) ≤ ‖g‖ :=
    (Real.le_norm_self _).trans ((hnorm _).symm.trans_le (g.norm_coe_le_norm _))
  nlinarith [norm_nonneg g, two_le_pi]

-- A Gaussian law has all these properties and a finite second moment.
example : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (X : ℝ → E),
    IsInnerStationary ℂ X ∧ Continuous X ∧ Integrable (fun ξ ↦ ξ ^ 2) (spectralMeasure X) ∧
      (¬∃ U : Lp ℂ 2 (spectralMeasure X) →ₗᵢ[ℂ] E,
        ∀ t : ℝ, U ((spectralMeasure X).expLp (2 * π * t)) = X t) ∧
      (¬∀ g : ℝ →ᵇ ℝ, Tendsto (fun T ↦ ∫ ξ, g ξ * periodogram X T ξ) atTop
        (𝓝 (∫ ξ, g ξ ∂spectralMeasure X))) ∧
      ∀ t, ¬DifferentiableAt ℝ X t := by
  let μ := gaussianReal 0 1
  have : μ.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hX := isInnerStationary_expSpanFamily μ
  have hc := continuous_expSpanFamily μ
  have h0 : expSpanFamily μ 0 ≠ 0 := fun h ↦ by
    simpa [h] using hX.spectralMeasure_real_univ hc.continuousAt
  refine ⟨expSpan μ, _, _, expSpanFamily μ, hX, hc, ?_,
    not_exists_linearIsometry_expLp_eq_expSpanFamily μ,
    hX.not_forall_tendsto_integral_mul_periodogram hc.continuousAt (not_completeSpace_expSpan μ) h0,
    not_differentiableAt_expSpanFamily μ⟩
  rw [spectralMeasure_expSpanFamily]
  exact (memLp_id_gaussianReal 2).integrable_sq

end MeasureTheory.Measure
