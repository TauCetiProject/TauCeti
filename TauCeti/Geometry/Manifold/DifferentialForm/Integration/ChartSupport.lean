/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrals of top-degree forms supported in a chart

A top-degree form with compact support in the source of a preferred chart is integrable exactly when
its coefficient on a basis of the model space, extended by zero from the chart target, is
integrable.
On an oriented manifold the orientation has a locally constant sign in the chart. Hence, for forms
supported near a given point, the integral over the manifold is a fixed nonzero multiple of the
integral of the coefficient over the chart target.

## Main results

* `TauCeti.integrableTopForm_iff_integrable_indicator_inChartAt`: integrability in terms of the
  coefficient on a basis.
* `TauCeti.exists_integralTopForm_eq_mul_setIntegral`: the integral of a form supported near a
  point, up to a nonzero constant that depends only on the point, the chart, the basis and the
  orientation.
* `TauCeti.RoughForm.indicator_inChartAt_wedge_apply`: the coefficients of a wedge product, extended
  by zero, in terms of the extension by zero of the coordinate expression of the second factor.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The unsigned coefficient of a top-degree form is its coefficient on the basis, extended by zero
outside the chart target. -/
theorem RoughForm.signedInChartAt_one_eq_indicator {n : ℕ} (φ : RoughForm I N ℝ n)
    (b : Module.Basis (Fin n) ℝ E) (c : N) :
    φ.signedInChartAt b c (fun _ ↦ 1) =
      (extChartAt I c).target.indicator fun z ↦ φ.inChartAt c z b := by
  funext z
  rw [RoughForm.signedInChartAt_one]
  by_cases hz : z ∈ (extChartAt I c).target
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_apply]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The coefficients of a wedge product, extended by zero outside the chart target, are obtained by
extending the coordinate expression of the second factor by zero. -/
theorem RoughForm.indicator_inChartAt_wedge_apply {k l : ℕ} (θ : RoughForm I N ℝ k)
    (φ : RoughForm I N ℝ l) (c : N) (v : Fin (k + l) → E) :
    ((extChartAt I c).target.indicator fun z ↦ (θ.wedge φ).inChartAt c z v) = fun z ↦
      (θ.inChartAt c z).wedge ((extChartAt I c).target.indicator (φ.inChartAt c) z) v := by
  funext z
  by_cases hz : z ∈ (extChartAt I c).target
  · rw [indicator_of_mem hz, indicator_of_mem hz, RoughForm.wedge_def,
      RoughForm.inChartAt_wedgeWith, ← ContinuousAlternatingMap.wedge_def]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz,
      ContinuousAlternatingMap.wedge_zero_right, zero_apply]

variable [IsManifold I 1 N]

/-- A compactly supported top-degree form supported in a chart is integrable exactly when its
coefficient on a basis, extended by zero outside the chart target, is integrable. -/
theorem integrableTopForm_iff_integrable_indicator_inChartAt {n : ℕ} {φ : RoughForm I N ℝ n}
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ)) (b : Module.Basis (Fin n) ℝ E)
    {c : N} (hs : _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ ⊆ (chartAt H c).source) :
    IntegrableTopForm φ ↔
      Integrable ((extChartAt I c).target.indicator fun z ↦ φ.inChartAt c z b) := by
  rw [RoughForm.integrableTopForm_iff_of_tsupport_subset_chart b c hc hs,
    φ.signedInChartAt_one_eq_indicator, Measure.isAddLeftInvariant_eq_smul b.addHaar volume]
  exact integrable_smul_measure (ENNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne') ENNReal.coe_ne_top

/-- **Integrals of forms supported near a point.** Let `y` lie in the preferred chart at `c` of a
manifold with an orientation `o`, and let `b` be a basis of the model space. There are a nonzero
constant `κ` and an open neighbourhood `U` of `y` in the chart source such that the integral of
every compactly supported top-degree form `φ` with support in `U` is `κ` times the integral over the
chart target of the coefficient of `φ` on `b`. The form need not be integrable: otherwise both
integrals are zero. -/
theorem exists_integralTopForm_eq_mul_setIntegral {n : ℕ} (o : Manifold.Orientation I N (Fin n))
    (b : Module.Basis (Fin n) ℝ E) {c y : N} (hy : y ∈ (chartAt H c).source) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∃ U : Set N, IsOpen U ∧ y ∈ U ∧ U ⊆ (chartAt H c).source ∧
      ∀ φ : RoughForm I N ℝ n, IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ) →
        _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ ⊆ U →
          integralTopForm o φ = κ * ∫ z in (extChartAt I c).target, φ.inChartAt c z b := by
  obtain ⟨L, rfl⟩ := o.exists_lift
  let s : NNReal := Measure.addHaarScalarFactor b.addHaar (volume : Measure E)
  have hs0 : s ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hs : b.addHaar = s • (volume : Measure E) := Measure.isAddLeftInvariant_eq_smul _ _
  have hu (u : ℤˣ) : (u : ℝ) ≠ 0 := Int.cast_ne_zero.2 u.ne_zero
  refine ⟨(_root_.Orientation.signBasis L.modelOrientation b : ℝ) * (L.signAt c y : ℝ) * s,
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (NNReal.coe_ne_zero.2 hs0),
    (chartAt H c).source ∩ L.signAt c ⁻¹' {L.signAt c y},
    (L.continuousOn_signAt c).isOpen_inter_preimage (chartAt H c).open_source (isOpen_discrete _),
    ⟨hy, rfl⟩, inter_subset_left, fun φ hc hU ↦ ?_⟩
  have hsource := hU.trans inter_subset_left
  have hint : ∫ z, φ.signedInChartAt b c (fun _ ↦ 1) z ∂b.addHaar =
      s * ∫ z in (extChartAt I c).target, φ.inChartAt c z b := by
    rw [φ.signedInChartAt_one_eq_indicator, hs, integral_smul_nnreal_measure,
      integral_indicator (measurableSet_extChartAt_target c), NNReal.smul_def, smul_eq_mul]
  by_cases hi : IntegrableTopForm φ
  · rw [integralTopForm_eq_chartIntegral L φ hi c (by rwa [extChartAt_source]),
      L.chartIntegral_eq_const_mul_unsigned φ b c (L.signAt c y) fun x hx ↦ (hU hx).2, hint]
    ring
  · have h0 := integral_undef fun h ↦
      hi ((RoughForm.integrableTopForm_iff_of_tsupport_subset_chart b c hc hsource).2 h)
    rw [hint] at h0
    rw [integralTopForm_eq_zero_of_not_integrable _ _ hi, mul_assoc, h0, mul_zero]

end TauCeti
