/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Pullback
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ExtChartAt.Integral
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integrability of compactly supported continuous top forms

A finite open chart cover with compact coordinate bounds controls each local coefficient.
Unsigned Jacobian transport then gives integrability on every preferred chart, using only
the model's Borel measurable structure. No Hausdorff or orientation assumption on the
manifold is needed; a model basis records the actual top degree.

The resulting chart formula characterizes the oriented integral of such forms; on a
finite-dimensional normed space with a constant orientation it is the Haar integral of the
coefficient in a positively oriented basis. On `ℝ` with its standard orientation
`TauCeti.Manifold.Orientation.real` it is the Lebesgue integral of the value on `1`
(`TauCeti.integralTopForm_real_eq_integral`). On compactly supported forms the integral is
additive and respects subtraction, and on a compact manifold integration of smooth top forms is a
linear functional (`TauCeti.SmoothForm.integralTopFormₗ`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ} {n : WithTop ℕ∞} {φ : RoughForm I M ℝ k}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A compactly supported top form whose coordinate expressions are continuous on every preferred
chart target satisfies the canonical integrability predicate. The explicit basis records the
degree; the model's Borel structure is used only internally. -/
theorem RoughForm.integrableTopForm_of_continuousOn_inChartAt
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ))
    (hφ : ∀ α : M, ContinuousOn (φ.inChartAt α) (extChartAt I α).target)
    (b : Module.Basis (Fin k) ℝ E) : IntegrableTopForm φ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨c, hc'⟩ := exists_chartCover_integrableOn (I := I) hc (ν := b.addHaar)
    fun α ↦ φ.continuousOn_signedInChartAt b α (fun _ ↦ 1) continuous_const (hφ α)
  exact φ.integrableTopForm_of_open_cover hc b c.center c.domain c.isOpen_domain
    (fun i ↦ by simpa only [extChartAt_source] using c.domain_subset i) c.covers hc'

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A compactly supported C0 top form satisfies the canonical integrability predicate.
The explicit basis records the degree; the model's Borel structure is used only internally. -/
theorem IsSmoothForm.integrableTopForm (hφ : IsSmoothForm I n φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ))
    (b : Module.Basis (Fin k) ℝ E) : IntegrableTopForm φ :=
  φ.integrableTopForm_of_continuousOn_inChartAt hc hφ.continuousOn_inChartAt b

/-- **A smooth top form on a compact manifold restricted to a chart-measurable set is
integrable.** For a smooth top form `φ` on a compact manifold and a chart-measurable set `s`, such
as an open set, the restriction of `φ` to `s` is integrable. -/
theorem SmoothForm.integrableTopForm_indicator [CompactSpace M]
    (φ : SmoothForm I M ℝ (Module.finrank ℝ E)) {s : Set M} (hs : IsChartMeasurable I s) :
    IntegrableTopForm (RoughForm.indicator s φ.val) :=
  (φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact
    (Module.finBasisOfFinrankEq ℝ E rfl)).indicator hs

omit [FiniteDimensional ℝ E] in
/-- Every positive signed preferred-chart coefficient of a compactly supported C0 form is
integrable, including when the manifold is nonorientable or non-Hausdorff. -/
theorem IsSmoothForm.integrable_signedInChartAt_one (hφ : IsSmoothForm I n φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) (b : Module.Basis (Fin k) ℝ E)
    (α : M) :
    Integrable (φ.signedInChartAt b α (fun _ ↦ 1)) b.addHaar :=
  ((integrableTopForm_iff φ).mp (hφ.integrableTopForm hc b)).2.2 b α

/-- The characteristic equation for compactly supported C0 top forms in a preferred chart.
The coefficient uses the actual ordinary manifold pullback; its possible boundary difference
from the within-range chart expression is Haar-null. -/
theorem integralTopForm_of_tsupport_subset_chart
    (l : Manifold.OrientationLift I M (Fin k)) (hφ : IsSmoothForm I 0 φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) (α : M) (hs :
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ) ⊆ (chartAt H α).source)
    (b : Module.Basis (Fin k) ℝ E) (hb : b.orientation = l.modelOrientation) :
    integralTopForm (Manifold.Orientation.mk l) φ =
      ∫ y in (extChartAt I α).target,
        (l.signAt α ((extChartAt I α).symm y) : ℝ) *
          mpullback 𝓘(ℝ, E) I (extChartAt I α).symm φ y b ∂b.addHaar := by
  rw [integralTopForm_eq_chartIntegral l φ (hφ.integrableTopForm hc b) α
    (by simpa only [extChartAt_source] using hs),
    l.chartIntegral_eq_integral_mpullback φ b α, ← hb,
    _root_.Orientation.signBasis_orientation]
  simp

/-- On a finite-dimensional normed space with a constant orientation, the oriented integral of
an integrable top form is the integral of its coefficient in any positively oriented basis
against that basis's Haar measure. -/
theorem integralTopForm_model_eq_integral_of_integrableTopForm
    (o : _root_.Orientation ℝ E (Fin k)) (hk : Fintype.card (Fin k) = Module.finrank ℝ E)
    {φ : RoughForm 𝓘(ℝ, E) E ℝ k} (hi : IntegrableTopForm φ)
    (b : Module.Basis (Fin k) ℝ E) (hb : b.orientation = o) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hk) φ =
      ∫ x, φ x b ∂b.addHaar := by
  rw [Manifold.Orientation.model_eq_mk, integralTopForm_eq_chartIntegral _ φ hi 0 (by simp),
    Manifold.OrientationLift.chartIntegral_eq_integral_mpullback _ φ b 0,
    ← hb.trans (Manifold.OrientationLift.ofHasGroupoid_modelOrientation o hk).symm,
    _root_.Orientation.signBasis_orientation]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Measure.restrict_univ, Units.val_one, Int.cast_one, one_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, mpullback_id]
  rw [Manifold.OrientationLift.signAt_of_mem _ (by simp),
    Manifold.OrientationLift.ofHasGroupoid_sign]
  simp

/-- On a finite-dimensional normed space with a constant orientation, the oriented integral of
a compactly supported C0 top form is the integral of its coefficient in any positively oriented
basis against that basis's Haar measure. -/
theorem integralTopForm_model_eq_integral (o : _root_.Orientation ℝ E (Fin k))
    (hk : Fintype.card (Fin k) = Module.finrank ℝ E) {φ : RoughForm 𝓘(ℝ, E) E ℝ k}
    (hφ : IsSmoothForm 𝓘(ℝ, E) 0 φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ))
    (b : Module.Basis (Fin k) ℝ E) (hb : b.orientation = o) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hk) φ =
      ∫ x, φ x b ∂b.addHaar :=
  integralTopForm_model_eq_integral_of_integrableTopForm o hk (hφ.integrableTopForm hc b) b hb

/-- Against the standard orientation of `ℝ`, the oriented integral of a compactly supported
continuous `1`-form is the Lebesgue integral of its value on the unit vector. -/
theorem integralTopForm_real_eq_integral {φ : RoughForm 𝓘(ℝ, ℝ) ℝ ℝ 1}
    (hφ : IsSmoothForm 𝓘(ℝ, ℝ) 0 φ)
    (hc : IsCompact (_root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) φ)) :
    integralTopForm Manifold.Orientation.real φ = ∫ t, φ t fun _ ↦ 1 := by
  rw [Manifold.Orientation.real_eq_model,
    integralTopForm_model_eq_integral _ _ hφ hc (Module.Basis.singleton (Fin 1) ℝ) rfl,
    Module.Basis.addHaar_singleton,
    Module.Basis.coe_singleton]
  -- Mathlib's unit tangent vector `1 : TangentSpace 𝓘(ℝ) t` is defined to be `1 : ℝ`.
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The oriented integral is additive for compactly supported C0 top forms. -/
theorem integralTopForm_add (o : Manifold.Orientation I M (Fin k))
    {ψ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) (hcψ : IsCompact
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) ψ)) :
    integralTopForm o (φ + ψ) = integralTopForm o φ + integralTopForm o ψ := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  exact integralTopForm_add_of_integrable o
    (hφ.integrableTopForm hcφ b) (hψ.integrableTopForm hcψ b)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a compact manifold, the oriented integral is additive for C0 top forms. -/
theorem integralTopForm_add_of_compactSpace [CompactSpace M] (o : Manifold.Orientation I M (Fin k))
    {ψ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ) :
    integralTopForm o (φ + ψ) = integralTopForm o φ + integralTopForm o ψ :=
  integralTopForm_add o hφ hψ (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

omit [MeasurableSpace E] [BorelSpace E] in
/-- The oriented integral respects subtraction of compactly supported C0 top forms. -/
theorem integralTopForm_sub (o : Manifold.Orientation I M (Fin k))
    {ψ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) φ)) (hcψ : IsCompact
    (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) ψ)) :
    integralTopForm o (φ - ψ) = integralTopForm o φ - integralTopForm o ψ := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  exact integralTopForm_sub_of_integrable o
    (hφ.integrableTopForm hcφ b) (hψ.integrableTopForm hcψ b)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a compact manifold, the oriented integral respects subtraction of C0 top forms. -/
theorem integralTopForm_sub_of_compactSpace [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {ψ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hψ : IsSmoothForm I 0 ψ) :
    integralTopForm o (φ - ψ) = integralTopForm o φ - integralTopForm o ψ :=
  integralTopForm_sub o hφ hψ (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a compact manifold, integration of smooth top forms over an orientation, as a linear
functional. -/
def SmoothForm.integralTopFormₗ [CompactSpace M] (o : Manifold.Orientation I M (Fin k)) :
    SmoothForm I M ℝ k →ₗ[ℝ] ℝ where
  toFun φ := integralTopForm o φ.val
  map_add' φ ψ := integralTopForm_add_of_compactSpace o (φ.isSmoothForm.of_le (by simp))
    (ψ.isSmoothForm.of_le (by simp))
  map_smul' c φ := by
    rw [Submodule.coe_smul, integralTopForm_smul, smul_eq_mul, RingHom.id_apply]

omit [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem SmoothForm.integralTopFormₗ_apply [CompactSpace M] (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℝ k) : SmoothForm.integralTopFormₗ o φ = integralTopForm o φ.val :=
  (rfl)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a compact manifold, the oriented integral against a fixed `C^n` top form `φ` is additive in
continuous functions: `∫_M (f + g)·φ = ∫_M f·φ + ∫_M g·φ`. -/
theorem integralTopForm_add_smul_of_compactSpace [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (hφ : IsSmoothForm I n φ) {f g : M → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    integralTopForm o (fun x ↦ (f x + g x) • φ x) =
      integralTopForm o (fun x ↦ f x • φ x) + integralTopForm o (fun x ↦ g x • φ x) := by
  rw [← integralTopForm_add_of_compactSpace o (hφ.fun_smul_of_continuous hf)
    (hφ.fun_smul_of_continuous hg)]
  congr 1
  funext x
  rw [Pi.add_apply, add_smul]

end TauCeti
