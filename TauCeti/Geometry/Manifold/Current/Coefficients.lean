/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.FormCurrent
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Nondegenerate
import TauCeti.Geometry.Manifold.Current.ChartPullback
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The coefficients of a form as values of its current

Let `M` be a manifold without boundary, of dimension `j + l` and oriented by `o`. The current
`[F] ζ = ∫_M F ∧ ζ` of a continuous `j`-form `F` (`TauCeti.Manifold.Orientation.formCurrent`)
determines the coefficients of `F` in the preferred charts as distributions, through test forms
which do not depend on `F`: for a smooth function `φ` with compact support in the target of the
chart at `y`, and vectors `m₁, …, m_j` of the model, there is a test `l`-form `ζ` with

`[F] ζ = ∫ φ(v) F_y(v)(m₁, …, m_j) dν(v)`

for every continuous `F`, where `F_y` is the reading of `F` in the chart
(`TauCeti.Manifold.Orientation.exists_testForm_forall_formCurrent_apply_eq`). So if the currents of
a family of forms converge on every test form, then the coefficients of the forms converge as
distributions in every preferred chart
(`TauCeti.Manifold.Orientation.exists_tendsto_integral_mul_inChartAt`).

The form `ζ` is `± φ c` in the chart, where `c` is a constant `l`-form with
`(β ∧ c)(b) = β(m₁, …, m_j)` for all `β` and a fixed basis `b`
(`ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq`), and the sign, that of the chart for
the orientation, is locally constant.

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds, and
  the currents of forms).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Distributions Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {j l : ℕ}

/-- The product of a smooth function with compact support in a chart target and the sign of the
chart for an orientation is smooth, since the sign is locally constant there. -/
private theorem contDiff_signAt_mul {ι : Type*} [Fintype ι]
    (L : Manifold.OrientationLift I M ι) (y : M) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ (extChartAt I y).target) :
    ContDiff ℝ ∞ fun v ↦ ((L.signAt y ((extChartAt I y).symm v) : ℤ) : ℝ) * φ v := by
  refine contDiff_iff_contDiffAt.2 fun v ↦ ?_
  by_cases hv : v ∈ tsupport φ
  · have hc : ContinuousAt (fun v ↦ L.signAt y ((extChartAt I y).symm v)) v :=
      ((L.continuousOn_signAt y).comp (continuousOn_extChartAt_symm y) fun w hw ↦ by
        simpa only [extChartAt_source] using (extChartAt I y).map_target hw).continuousAt
          (extChartAt_target_mem_nhds' (hφs hv))
    refine (contDiffAt_const (c := ((L.signAt y ((extChartAt I y).symm v) : ℤ) : ℝ))
      |>.mul hφ.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.preimage_mem_nhds ((isOpen_discrete {_}).mem_nhds rfl)] with w hw
    rw [show L.signAt y ((extChartAt I y).symm w) = _ from hw]
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hv] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]

namespace Manifold.Orientation

variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E] [BorelSpace E]

/-- **The coefficients of a form are values of its current.** Let `M` be an oriented manifold
without boundary of dimension `j + l`, `φ` a smooth function with compact support in the target of
the preferred chart at `y`, and `m₁, …, m_j` vectors of the model. There is a test `l`-form `ζ` such
that `[F] ζ = ∫ φ(v) F_y(v)(m₁, …, m_j) dν(v)` for every continuous `j`-form `F`, with reading `F_y`
in the chart. -/
theorem exists_testForm_forall_formCurrent_apply_eq (o : Manifold.Orientation I M (Fin (j + l)))
    (y : M) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (extChartAt I y).target) (m : Fin j → E) (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    ∃ ζ : TestForm I M l, ∀ F : RoughForm I M ℝ j,
      (Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x)) →
        o.formCurrent F ζ = ∫ v, φ v * F.inChartAt y v m ∂ν := by
  induction o using Manifold.Orientation.inductionOn with | h L => ?_
  have hE : finrank ℝ E = j + l := by simpa using L.card_eq.symm
  let b : Basis (Fin (j + l)) ℝ E := finBasisOfFinrankEq ℝ E hE
  obtain ⟨c, hc⟩ := ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq b m
  -- The constant relating `ν` to the Haar measure of `b`, and the sign of `b`.
  set a : ℝ := (ν.addHaarScalarFactor b.addHaar : ℝ)
  set s : ℝ := ((_root_.Orientation.signBasis L.modelOrientation b : ℤ) : ℝ)
  have hs : s * s = 1 := by
    simp only [s, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  set g : E → ℝ := fun v ↦ ((L.signAt y ((extChartAt I y).symm v) : ℤ) : ℝ) * φ v
  have hξ : support (fun v ↦ (a * s * g v) • c) ⊆ tsupport φ := fun v hv ↦ by
    by_contra h
    exact hv (by simp [g, image_eq_zero_of_notMem_tsupport h])
  have hξ' : tsupport (fun v ↦ (a * s * g v) • c) ⊆ (extChartAt I y).target :=
    (closure_minimal hξ (isClosed_tsupport φ)).trans hφs
  let ξ : 𝓓(extChartTargetOpens I y, E [⋀^Fin l]→L[ℝ] ℝ) :=
    ⟨fun v ↦ (a * s * g v) • c,
      (contDiff_const.mul (contDiff_signAt_mul L y hφ hφs)).smul contDiff_const,
      hφc.mono' hξ, by simpa only [coe_extChartTargetOpens] using hξ'⟩
  refine ⟨TestForm.chartExtendCLM y ξ, fun F hF ↦ ?_⟩
  have hsupp : _root_.tsupport (α := E [⋀^Fin (j + l)]→L[ℝ] ℝ)
      (F.wedge ⇑(TestForm.formEquiv (TestForm.chartExtendCLM y ξ))) ⊆ (extChartAt I y).source := by
    rw [RoughForm.wedge_def]
    refine (RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans ?_
    refine ((TestForm.closure_support_formEquiv _).trans
      (TestForm.tsupport_chartExtendCLM y ξ)).subset.trans ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (extChartAt I y).map_target (hξ' hv)
  rw [formCurrent_apply _ hF, integralTopForm_eq_chartIntegral L _
    (integrableTopForm_wedge_formEquiv hE hF _) y hsupp, L.chartIntegral_eq_integral _ b y,
    Measure.isAddLeftInvariant_eq_smul ν b.addHaar, integral_smul_nnreal_measure,
    ← integral_const_mul, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  beta_reduce
  rw [RoughForm.signedInChartAt_apply]
  split_ifs with hv
  · rw [RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith,
      TestForm.inChartAt_formEquiv_chartExtendCLM_apply_of_mem y ξ hv]
    set σ : ℝ := ((L.signAt y ((extChartAt I y).symm v) : ℤ) : ℝ)
    have hσ : σ * σ = 1 := by simp only [σ, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have hξv : ξ v = (a * s * (σ * φ v)) • c := rfl
    rw [hξv, ← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_smul_right,
      smul_apply, smul_eq_mul, hc]
    linear_combination (a * φ v * F.inChartAt y v m * σ * σ) * hs +
      (a * φ v * F.inChartAt y v m) * hσ
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hv (hφs h)]
    simp

/-- **Weakly convergent form currents have convergent coefficients.** Let `F k` be continuous
`j`-forms on an oriented manifold without boundary, whose currents converge on every test form. Then
in every preferred chart the coefficients of `F k` converge as distributions on the chart target. -/
theorem exists_tendsto_integral_mul_inChartAt (o : Manifold.Orientation I M (Fin (j + l)))
    {ι : Type*} {f : Filter ι} {F : ι → RoughForm I M ℝ j}
    (hF : ∀ k, Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F k x))
    (h : ∀ ζ, ∃ L, Tendsto (fun k ↦ o.formCurrent (F k) ζ) f (𝓝 L)) (ν : Measure E)
    [ν.IsAddHaarMeasure] (y : M) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (extChartAt I y).target) (m : Fin j → E) :
    ∃ L, Tendsto (fun k ↦ ∫ v, φ v * (F k).inChartAt y v m ∂ν) f (𝓝 L) := by
  obtain ⟨ζ, hζ⟩ := o.exists_testForm_forall_formCurrent_apply_eq y hφ hφc hφs m ν
  simpa only [hζ _ (hF _)] using h ζ

end Manifold.Orientation

end TauCeti
