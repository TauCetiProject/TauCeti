/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Stationary families in an incomplete space

For a finite measure `μ` on the line, the exponentials `e_t(ξ) = exp (2πitξ)` form a stationary
family with spectral measure `μ`, which we regard as a family in its own linear span
`TauCeti.Examples.expSpan μ`, a subspace of `L²(μ)` that need not be closed. Every element of the
span is almost everywhere a bounded continuous function. If `μ` charges every nonempty open set, as
a nondegenerate Gaussian law does, the span is therefore incomplete, and the family shows that
completeness cannot be dropped from the following statements.

* The spectral isometry (`TauCeti.IsInnerStationary.spectralIsometry`): no linear isometry from
  `L²(μ)` into the span sends `e_t` to `e_t` (`TauCeti.Examples.not_exists_linearIsometry_expSpan`).
* Weak convergence of the periodogram
  (`TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram`): it fails for every nonzero
  stationary family, continuous at `0`, in an incomplete space
  (`TauCeti.Examples.not_forall_tendsto_integral_mul_periodogram`), because the integrals defining
  the periodogram are `0` by convention.
* Differentiability of a stationary family with a finite second spectral moment: the derivative
  of `e_t` in `L²(μ)` would be `2πiξ e_t(ξ)`, which is unbounded, so the family in its span is not
  differentiable at any time (`TauCeti.Examples.not_differentiableAt_expSpanFamily`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace TauCeti.Examples

/-! ### The periodogram in an incomplete space -/

/-- In an incomplete space the periodogram of a stationary family, continuous at `0` and not zero,
does not converge weakly to the spectral measure. -/
theorem not_forall_tendsto_integral_mul_periodogram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : ℝ → E} (hE : ¬CompleteSpace E) (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h0 : X 0 ≠ 0) :
    ¬∀ g : ℝ →ᵇ ℝ, Tendsto (fun T ↦ ∫ ξ, g ξ * periodogram X T ξ) atTop
      (𝓝 (∫ ξ, g ξ ∂spectralMeasure X)) := by
  intro h
  have h1 := h 1
  simp only [periodogram_eq_zero_of_not_completeSpace hE, mul_zero, integral_zero,
    tendsto_const_nhds_iff, FunLike.coe_one, Pi.one_apply, integral_const,
    smul_eq_mul, mul_one, hX.spectralMeasure_real_univ hc] at h1
  exact h0 (by simpa using h1.symm)

/-! ### The exponentials in their linear span -/

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- The linear span in `L²(μ)` of the exponentials `ξ ↦ exp (2πitξ)`. -/
def expSpan : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.span ℂ (Set.range fun t : ℝ ↦ μ.expLp (2 * π * t))

theorem expSpan_def :
    expSpan μ = Submodule.span ℂ (Set.range fun t : ℝ ↦ μ.expLp (2 * π * t)) :=
  (rfl)

/-- The exponentials `ξ ↦ exp (2πitξ)` as a family in their linear span. -/
def expSpanFamily (t : ℝ) : expSpan μ :=
  ⟨μ.expLp (2 * π * t), Submodule.subset_span ⟨t, rfl⟩⟩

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

variable {μ}

/-- Every element of the span of the exponentials is almost everywhere equal to a bounded
continuous function. -/
theorem exists_boundedContinuousFunction_ae_eq_of_mem_expSpan {f : Lp ℂ 2 μ}
    (hf : f ∈ expSpan μ) : ∃ g : ℝ →ᵇ ℂ, f =ᵐ[μ] g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    refine ⟨.ofNormedAddCommGroup (fun ξ ↦ cexp ((⟪ξ, 2 * π * t⟫_ℝ : ℂ) * I)) (by fun_prop) 1
      fun ξ ↦ (norm_exp_ofReal_mul_I _).le, μ.coeFn_expLp _⟩
  | zero => exact ⟨0, Lp.coeFn_zero ℂ 2 μ⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨g₁, hg₁⟩ := h₁
    obtain ⟨g₂, hg₂⟩ := h₂
    exact ⟨g₁ + g₂, (Lp.coeFn_add f₁ f₂).trans (hg₁.add hg₂)⟩
  | smul c f _ h =>
    obtain ⟨g, hg⟩ := h
    exact ⟨c • g, (Lp.coeFn_smul c f).trans (hg.const_smul c)⟩

variable (μ)

/-- If `μ` charges every nonempty open set, the exponentials do not span `L²(μ)`: the indicator of
a half-line is not almost everywhere continuous. -/
theorem expSpan_ne_top [μ.IsOpenPosMeasure] : expSpan μ ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := exists_boundedContinuousFunction_ae_eq_of_mem_expSpan
    (h ▸ Submodule.mem_top : indicatorConstLp 2 (measurableSet_Ioi (a := (0 : ℝ)))
      (measure_ne_top μ _) (1 : ℂ) ∈ expSpan μ)
  replace hg := indicatorConstLp_coeFn.symm.trans hg
  have hneg : Set.EqOn g (fun _ ↦ 0) (Set.Iio 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ isOpen_Iio g.continuous.continuousOn
      continuousOn_const
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem measurableSet_Iio] with ξ hξ hξ0
    rw [← hξ, Set.indicator_of_notMem (Set.notMem_Ioi.2 (Set.mem_Iio.1 hξ0).le)]
  have hpos : Set.EqOn g (fun _ ↦ 1) (Set.Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ isOpen_Ioi g.continuous.continuousOn
      continuousOn_const
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem measurableSet_Ioi] with ξ hξ hξ0
    rw [← hξ, Set.indicator_of_mem hξ0]
  have h0 := hneg.closure g.continuous continuous_const (closure_Iio (0 : ℝ) ▸ Set.self_mem_Iic)
  have h1 := hpos.closure g.continuous continuous_const (closure_Ioi (0 : ℝ) ▸ Set.self_mem_Ici)
  exact zero_ne_one (h0.symm.trans h1)

/-- If `μ` charges every nonempty open set, the span of the exponentials is incomplete. -/
theorem not_completeSpace_expSpan [μ.IsOpenPosMeasure] : ¬CompleteSpace (expSpan μ) := by
  intro h
  refine expSpan_ne_top μ ?_
  rw [← (completeSpace_coe_iff_isComplete.1 h).isClosed.submodule_topologicalClosure_eq]
  exact μ.span_expLp_two_pi_mul_closure_eq_top

/-- If `μ` charges every nonempty open set, the exponentials in their span have no spectral
isometry: `TauCeti.IsInnerStationary.spectralIsometry` needs completeness. -/
theorem not_exists_linearIsometry_expSpan [μ.IsOpenPosMeasure] :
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
  have hD := ((expSpan μ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have heq := Measure.eq_of_ae_eq (hg.symm.trans
    (Measure.ae_eq_of_hasDerivAt_expLp ((hasDerivAt_id t).const_mul (2 * π)) hD))
    g.continuous (by fun_prop)
  -- At `ξ = ‖g‖ + 1` the derivative `2πiξ exp (2πitξ)` has modulus greater than `‖g‖`.
  have hle := g.norm_coe_le_norm (‖g‖ + 1)
  rw [congr_fun heq, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_I, mul_one,
    norm_real, Real.inner_apply, mul_one, Real.norm_of_nonneg (by positivity)] at hle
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
  refine ⟨expSpan μ, _, _, expSpanFamily μ, hX, hc, ?_, not_exists_linearIsometry_expSpan μ,
    not_forall_tendsto_integral_mul_periodogram (not_completeSpace_expSpan μ) hX hc.continuousAt h0,
    not_differentiableAt_expSpanFamily μ⟩
  rw [spectralMeasure_expSpanFamily]
  exact (memLp_id_gaussianReal 2).integrable_sq

end TauCeti.Examples
