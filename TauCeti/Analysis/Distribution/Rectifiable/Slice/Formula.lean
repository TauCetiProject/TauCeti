/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.KernelFrame
public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialFDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Distribution.Mass.Slice.Level
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.CoareaIntegral
import TauCeti.Geometry.MeasureTheory.Rectifiable.WeakConvergence

/-!
# Slices of a current given by integration over a rectifiable set

Let `E` be a countably `(k + 1)`-rectifiable subset of finite measure of a Euclidean space `V`, with
approximate tangent planes spanned by a measurable orthonormal frame `τ`, and let `T` be a locally
normal `(k + 1)`-current which on the test forms supported in the support of a fixed test form `φ`
is integration of `θ(x) ψ_x(τ(x))` over `E`, for an integrable multiplicity `θ`. For a Lipschitz
function `w` on `V`, with tangential derivative `a` along `E`, this file computes the value at `φ`
of almost every slice of `T` (`Distribution.IsFrameIntegral.ae_slice_apply_eq`):

`⟨T, w, t⟩(φ) = ∫_{E ∩ w⁻¹{t}} ε(x) θ(x) φ_x(σ(x)) dμHE[k](x)`,

where `σ` is the kernel frame of `a` along `τ` (`TauCeti.kernelFrame`), an orthonormal frame of the
kernel of `a` in the tangent plane, and `ε = ±1` is its sign.

Both sides are tested against a smooth compactly supported function `g` of the level. For smooth
functions `vⱼ` converging to `w` with the same Lipschitz constant,
`∫ g(t) ⟨T, vⱼ, t⟩(φ) dt = T(g(vⱼ) dvⱼ ∧ φ)`, which is an integral of the tangential derivative of
`vⱼ` over `E`. The tangential derivatives converge weakly, so this passes to the limit. The
pointwise identity `(a ∧ φ)(τ) = ε ‖a‖ φ(σ)` and the coarea formula, whose Jacobian is `‖a‖`,
give the integral over the fibres of `w`.

## Main declarations

* `Distribution.IsFrameIntegral`: the hypotheses on `T`, `φ`, `E`, `θ` and `τ`.
* `Distribution.IsFrameIntegral.ae_slice_apply_eq`: the formula for almost every slice.

## References

* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (slicing).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TauCeti TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Opens V} {k : ℕ}

/-! ### The vector field of a contraction -/

/-- The vector `∑ᵢ (-1)ⁱ η(τ without τᵢ) τᵢ`, on which a functional `a` takes the value
`(a ∧ η)(τ₀, …, τₖ)`. -/
private def contraction (η : V [⋀^Fin k]→L[ℝ] ℝ) (τ : Fin (k + 1) → V) : V :=
  ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ) * η (i.removeNth τ)) • τ i

private theorem alternatizeUncurryFin_smulRight_eq_contraction (a : V →L[ℝ] ℝ)
    (η : V [⋀^Fin k]→L[ℝ] ℝ) (τ : Fin (k + 1) → V) :
    ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight η) τ = a (contraction η τ) := by
  simp only [contraction, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp
  ring

private theorem contraction_mem_span (η : V [⋀^Fin k]→L[ℝ] ℝ) (τ : Fin (k + 1) → V) :
    contraction η τ ∈ Submodule.span ℝ (range τ) :=
  sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

private theorem norm_contraction_le (η : V [⋀^Fin k]→L[ℝ] ℝ) {τ : Fin (k + 1) → V}
    (hτ : Orthonormal ℝ τ) : ‖contraction η τ‖ ≤ (k + 1) * ‖η‖ := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ ‖η‖ fun i _ ↦ ?_).trans_eq (by simp))
  rw [norm_smul, hτ.norm_eq_one, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (η.le_opNorm _).trans_eq (by simp [Fin.removeNth, hτ.norm_eq_one])

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Evaluating a test form on a measurable family of vectors gives a measurable function. -/
private theorem measurable_testForm_apply (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) {σ : V → Fin k → V}
    (hσ : Measurable σ) : Measurable fun x ↦ φ x (σ x) := by
  have hc : Continuous fun p : V × (Fin k → V) ↦ φ p.1 p.2 :=
    (φ.continuous.comp continuous_fst).eval continuous_snd
  exact hc.measurable.comp (measurable_id.prodMk hσ)

private theorem measurable_contraction (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) {τ : V → Fin (k + 1) → V}
    (hτ : Measurable τ) : Measurable fun x ↦ contraction (φ x) (τ x) := by
  have h (i) : Measurable fun x ↦ τ x i := (measurable_pi_apply i).comp hτ
  simp only [contraction]
  exact Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_testForm_apply φ
    (.of_eval fun j ↦ h (i.succAbove j))).const_mul _).smul (h i)

/-! ### Currents given by integration over a rectifiable set -/

/-- The current `T` is, on test forms supported in the support of `φ`, the integral of
`θ(x) ψ_x(τ(x))` over the countably `(k + 1)`-rectifiable set `E` of finite measure, with an
integrable multiplicity `θ` and a measurable frame `τ`, orthonormal on `E`, of the approximate
tangent planes of `E`. -/
structure IsFrameIntegral (T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) (E : Set V) (θ : V → ℝ) (τ : V → Fin (k + 1) → V) : Prop where
  /-- `E` is countably `(k + 1)`-rectifiable. -/
  countablyRectifiable : CountablyRectifiable (k + 1) E
  /-- `E` is null-measurable. -/
  nullMeasurableSet : NullMeasurableSet E μHE[k + 1]
  /-- `E` has finite measure. -/
  measure_ne_top : μHE[k + 1] E ≠ ⊤
  /-- The multiplicity is integrable on `E`. -/
  integrableOn : IntegrableOn θ E μHE[k + 1]
  /-- The frame is measurable. -/
  measurable_frame : Measurable τ
  /-- The frame is orthonormal on `E`. -/
  orthonormal : ∀ x ∈ E, Orthonormal ℝ (τ x)
  /-- The frame spans the approximate tangent plane of `E` at almost every point. -/
  approximateTangentPlane_eq : ∀ᵐ x ∂μHE[k + 1], x ∈ E →
    approximateTangentPlane (k + 1) E x = Submodule.span ℝ (range (τ x))
  /-- `T` is the integral over `E` on test forms supported in the support of `φ`. -/
  apply_eq : ∀ ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ), tsupport ψ ⊆ tsupport φ →
    T ψ = ∫ x in E, θ x * ψ x (τ x) ∂μHE[k + 1]

namespace IsFrameIntegral

variable {T : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} {φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)} {E : Set V}
  {θ : V → ℝ} {τ : V → Fin (k + 1) → V} (h : IsFrameIntegral T φ E θ τ)
include h

private theorem isLocallyFiniteMeasure : IsLocallyFiniteMeasure (μHE[k + 1].restrict E) :=
  have : IsFiniteMeasure (μHE[k + 1].restrict E) :=
    isFiniteMeasure_restrict.2 h.measure_ne_top
  inferInstance

/-- The vector field `θ · contraction φ τ` is integrable on `E`. -/
private theorem integrableOn_smul_contraction :
    IntegrableOn (fun x ↦ θ x • contraction (φ x) (τ x)) E μHE[k + 1] := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  refine h.integrableOn.smul_bdd ((k + 1) * C)
    (measurable_contraction φ h.measurable_frame).aestronglyMeasurable
    ((ae_restrict_iff'₀ h.nullMeasurableSet).2 (.of_forall fun x hx ↦ ?_))
  exact (norm_contraction_le _ (h.orthonormal x hx)).trans (by gcongr; exact hC x)

/-- The value of `T` on `g(v) dv ∧ φ` for a smooth `v`, as an integral of a tangential
derivative. -/
private theorem apply_oneFormWedgeCLM {v : V → ℝ} (hv : ContDiff ℝ ∞ v) {g : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ fun x ↦ g (v x) • fderiv ℝ v x) :
    T (oneFormWedgeCLM (n := ⊤) hα φ) = ∫ x in E, g (v x) *
      tangentialFDeriv (k + 1) E v x (θ x • contraction (φ x) (τ x)) ∂μHE[k + 1] := by
  have := h.isLocallyFiniteMeasure
  rw [h.apply_eq _ ((tsupport_oneFormWedgeCLM_subset hα φ).trans inter_subset_right)]
  refine integral_congr_ae ((ae_restrict_iff'₀ h.nullMeasurableSet).2 ?_)
  filter_upwards [h.countablyRectifiable.ae_existsUnique_isApproximateTangentPlane
    h.nullMeasurableSet, h.approximateTangentPlane_eq] with x hu hP hxE
  have hd := ((hv.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (s := E)).tangentialFDeriv_apply_of_mem (hu hxE)
    (v := contraction (φ x) (τ x)) (by rw [hP hxE]; exact contraction_mem_span _ _)
  rw [oneFormWedgeCLM_apply, alternatizeUncurryFin_smulRight_eq_contraction, map_smul, hd]
  simp
  ring

/-- **The integrated slice by a Lipschitz function.** -/
private theorem integral_mul_slice_apply (hT : IsLocallyNormal T) {K : ℝ≥0} {w : V → ℝ}
    (hw : LipschitzWith K w) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ t, g t * slice T w t φ = ∫ x in E, g (w x) *
      tangentialFDeriv (k + 1) E w x (θ x • contraction (φ x) (τ x)) ∂μHE[k + 1] := by
  have := h.isLocallyFiniteMeasure
  obtain ⟨v, hv, -, hvK, -, hlim⟩ := hw.exists_seq_contDiff_lipschitzWith_tendsto
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hα (j) : ContDiff ℝ ∞ fun x ↦ g (v j x) • fderiv ℝ (v j) x :=
    (hg.comp (hv j)).smul (contDiff_infty_iff_fderiv.1 (hv j)).2
  have h1 := tendsto_integral_mul_slice_apply T (fun j ↦ (hv j).continuous.measurable)
    hw.continuous.measurable (fun x _ ↦ hlim x)
    (hg.continuous.integrable_of_hasCompactSupport hgc) φ
  refine tendsto_nhds_unique h1 ((LipschitzWith.tendsto_integral_mul_tangentialFDeriv_apply hvK hlim
    h.countablyRectifiable h.nullMeasurableSet h.integrableOn_smul_contraction hg.continuous
    hM).congr fun j ↦ ?_)
  rw [Distribution.integral_mul_slice_apply hT (hv j) hg hgc φ,
    h.apply_oneFormWedgeCLM (hv j) (hα j)]

/-- The integrand `θ (a ∧ φ)(τ)` is the product of the coarea Jacobian with the weight `ε θ φ(σ)`,
whose integrals over the fibres of `w` are the values of the slices. -/
private theorem ae_tangentialFDeriv_apply_eq {w : V → ℝ} {a : V → V →L[ℝ] ℝ}
    (haw : ∀ᵐ x ∂μHE[k + 1], x ∈ E → a x = tangentialFDeriv (k + 1) E w x) :
    ∀ᵐ x ∂μHE[k + 1].restrict E,
      tangentialFDeriv (k + 1) E w x (θ x • contraction (φ x) (τ x)) =
        tangentialCoareaJacobian (k + 1) E w x * (kernelFrameSign (τ x) (a x) * θ x *
          φ x (kernelFrame (τ x) (a x))) := by
  refine (ae_restrict_iff'₀ h.nullMeasurableSet).2 ?_
  filter_upwards [haw, h.approximateTangentPlane_eq] with x hax hP hxE
  have hproj : a x ∘L (Submodule.span ℝ (range (τ x))).starProjection = a x := by
    rw [← hP hxE, ← approximateTangentProjection_eq, hax hxE,
      tangentialFDeriv_comp_approximateTangentProjection]
  have hJ : tangentialCoareaJacobian (k + 1) E w x = ‖frameGradient (τ x) (a x)‖ := by
    rw [tangentialCoareaJacobian_def, ← hax hxE, ContinuousLinearMap.normDet_adjoint_eq_norm,
      (h.orthonormal x hxE).norm_frameGradient hproj]
  rw [← hax hxE, map_smul, ← alternatizeUncurryFin_smulRight_eq_contraction,
    (h.orthonormal x hxE).alternatizeUncurryFin_smulRight_apply, hJ, smul_eq_mul]
  ring

/-- The product of the weight with the coarea Jacobian, and with a bounded continuous function of
`w`, is integrable on `E`. -/
private theorem integrableOn_jacobian_mul_weight {K : ℝ≥0} {w : V → ℝ} (hw : LipschitzWith K w)
    {a : V → V →L[ℝ] ℝ}
    (haw : ∀ᵐ x ∂μHE[k + 1], x ∈ E → a x = tangentialFDeriv (k + 1) E w x)
    {c : ℝ → ℝ} (hc : Continuous c) {M : ℝ} (hM : ∀ s, ‖c s‖ ≤ M) :
    IntegrableOn (fun x ↦ tangentialCoareaJacobian (k + 1) E w x * (c (w x) *
      (kernelFrameSign (τ x) (a x) * θ x * φ x (kernelFrame (τ x) (a x))))) E μHE[k + 1] := by
  have := h.isLocallyFiniteMeasure
  have h1 := hw.lipschitzOnWith.integrableOn_tangentialFDeriv_apply h.countablyRectifiable
    h.nullMeasurableSet h.integrableOn_smul_contraction
  refine (h1.bdd_mul (c := M) (hc.comp hw.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ hM (w x))).congr ((h.ae_tangentialFDeriv_apply_eq haw).mono fun x hx ↦ ?_)
  simp only [Function.comp_apply, hx]
  ring

/-- **Slices of a current given by integration over a rectifiable set.** Let `w` be a Lipschitz
function whose tangential derivative along `E` is almost everywhere the field `a`. For
almost every `t`,
`⟨T, w, t⟩(φ) = ∫_{E ∩ w⁻¹{t}} ε(x) θ(x) φ_x(σ(x)) dμHE[k](x)`, where `σ` and `ε` are the kernel
frame of `a` along `τ` and its sign. -/
theorem ae_slice_apply_eq (hT : IsLocallyNormal T) {K : ℝ≥0} {w : V → ℝ} (hw : LipschitzWith K w)
    {a : V → V →L[ℝ] ℝ} (haw : ∀ᵐ x ∂μHE[k + 1], x ∈ E → a x = tangentialFDeriv (k + 1) E w x) :
    ∀ᵐ t : ℝ, slice T w t φ = ∫ x in E ∩ w ⁻¹' {t}, kernelFrameSign (τ x) (a x) * θ x *
      φ x (kernelFrame (τ x) (a x)) ∂μHE[k] := by
  have := h.isLocallyFiniteMeasure
  have hwE : LocallyLipschitzOn E w := hw.locallyLipschitz.locallyLipschitzOn
  have hdim : k + 1 - finrank ℝ ℝ = k := by simp
  have hae := h.ae_tangentialFDeriv_apply_eq haw
  have hint1 := h.integrableOn_jacobian_mul_weight hw haw (c := fun _ ↦ 1) continuous_const
    (M := 1) (by simp)
  simp only [one_mul] at hint1
  have hfib := hwE.integrable_setIntegral_inter_preimage h.countablyRectifiable
    h.nullMeasurableSet hint1
  rw [hdim] at hfib
  obtain ⟨C, hC⟩ := exists_norm_slice_apply_le T φ
  have hsm : Measurable fun t ↦ slice T w t φ :=
    (measurable_slice_apply (α := Unit) (T := fun _ ↦ T) (fun _ ↦ measurable_const) w φ).comp
      (measurable_const.prodMk measurable_id : Measurable fun t : ℝ ↦ ((), t))
  refine ae_eq_of_integral_contDiff_smul_eq ((locallyIntegrable_const C).mono
    hsm.aestronglyMeasurable (.of_forall fun t ↦ (hC w t).trans (le_abs_self C)))
    hfib.locallyIntegrable fun g hg hgc ↦ ?_
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  simp only [smul_eq_mul]
  have hco := hwE.integral_tangentialCoareaJacobian_smul_eq_integral_setIntegral_fiber
    h.countablyRectifiable h.nullMeasurableSet
    (h.integrableOn_jacobian_mul_weight hw haw hg.continuous hM)
  simp only [smul_eq_mul] at hco
  rw [hdim] at hco
  rw [h.integral_mul_slice_apply hT hw hg hgc]
  calc _ = ∫ x in E, tangentialCoareaJacobian (k + 1) E w x * (g (w x) *
        (kernelFrameSign (τ x) (a x) * θ x * φ x (kernelFrame (τ x) (a x)))) ∂μHE[k + 1] :=
        integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx]; ring)
    _ = _ := hco
    _ = _ := integral_congr_ae (.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [← integral_const_mul]
        have hms : MeasurableSet (w ⁻¹' {t}) := hw.continuous.measurable (measurableSet_singleton t)
        rw [inter_comm, ← Measure.restrict_restrict hms, ← integral_indicator hms,
          ← integral_indicator hms]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : w x = t <;> simp [hx])

end IsFrameIntegral

end Distribution
