/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.FormCurrent
import Mathlib.Analysis.Normed.Ring.Int
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Nondegenerate
import TauCeti.Geometry.Manifold.Current.Chart.Pullback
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

The form `ζ` is `± a φ c` in the chart, where `c` is a constant `l`-form with
`(β ∧ c)(b) = β(m₁, …, m_j)` for all `β` and a fixed basis `b`
(`ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq`), the scalar `a` relates `ν` to the
Haar measure of `b`, and the sign, that of the chart for the orientation, is locally constant.

In the other direction, the value `[F] ζ` on a test form `ζ` supported in one chart is at most a
constant, independent of `F`, times the `L¹` norm of the reading of `F` over the coordinates of the
support of `ζ` (`TauCeti.Manifold.Orientation.exists_forall_enorm_formCurrent_apply_le`).

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds, and
  the currents of forms).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {j l : ℕ}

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
      (contDiff_const.mul (L.contDiff_signAt_mul y hφ hφs)).smul contDiff_const,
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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The density of `F ∧ ζ` in the preferred chart at `y` is bounded by the reading of `F`, if the
coordinates of the support of `ζ` are in `Ω` and the reading of `ζ` there is bounded by `B`. -/
private theorem enorm_signedInChartAt_wedge_le (L : OrientationLift I M (Fin (j + l)))
    (b : Basis (Fin (j + l)) ℝ E) (y : M) {Ω : Set E} {ζ : TestForm I M l} {B : ℝ}
    (hΩ : closure {x | ζ x ≠ 0} ⊆ extChartAt I y ⁻¹' Ω)
    (hB : ∀ v ∈ extChartAt I y '' closure {x | ζ x ≠ 0},
      ‖RoughForm.inChartAt (⇑(TestForm.formEquiv ζ)) y v‖ ≤ B) (F : RoughForm I M ℝ j) (v : E) :
    ‖(F.wedge ⇑(TestForm.formEquiv ζ)).signedInChartAt b y (fun x ↦ L.signAt y x) v‖ₑ ≤
      Ω.indicator (fun v ↦ ENNReal.ofReal ((j + l).choose j * ‖ContinuousLinearMap.mul ℝ ℝ‖ *
        max B 0 * ∏ i, ‖b i‖) * ‖F.inChartAt y v‖ₑ) v := by
  rw [RoughForm.signedInChartAt_apply]
  split_ifs with hv
  swap
  · simp
  set G := F.inChartAt y v
  set Z := RoughForm.inChartAt (⇑(TestForm.formEquiv ζ)) y v with hZ
  have hW : ‖((L.signAt y ((extChartAt I y).symm v) : ℤ) : ℝ) *
      (F.wedge ⇑(TestForm.formEquiv ζ)).inChartAt y v b‖ ≤
        (j + l).choose j * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖G‖ * ‖Z‖ * ∏ i, ‖b i‖ := by
    rw [norm_mul, Int.norm_cast_real, Int.norm_coe_units, one_mul,
      RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith]
    exact ContinuousAlternatingMap.le_of_opNorm_le
      (ContinuousAlternatingMap.norm_pairedWedge_le _ _ _) _
  by_cases hz : TestForm.formEquiv ζ ((extChartAt I y).symm v) = 0
  · have hZ0 : Z = 0 := by
      ext w
      rw [hZ, RoughForm.inChartAt_apply, hz, zero_apply, zero_apply]
    rw [hZ0, norm_zero, mul_zero, zero_mul] at hW
    rw [← ofReal_norm, ENNReal.ofReal_eq_zero.2 hW]
    exact zero_le
  have hx : (extChartAt I y).symm v ∈ closure {x | ζ x ≠ 0} :=
    subset_closure fun h ↦ hz (TestForm.formEquiv_apply_eq_zero_iff.2 h)
  have hev := (extChartAt I y).right_inv hv
  have hvΩ : v ∈ Ω := by simpa only [mem_preimage, hev] using hΩ hx
  have hZB : ‖Z‖ ≤ max B 0 := (hB v ⟨_, hx, hev⟩).trans (le_max_left _ _)
  rw [indicator_of_mem hvΩ, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hW.trans ?_)
  calc _ ≤ (j + l).choose j * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖G‖ * max B 0 * ∏ i, ‖b i‖ := by
        gcongr
    _ = _ := by ring

/-- **The value of the current of a form on a local test form.** Let `ζ` be a test form supported
in the part of the preferred chart at `y` with coordinates in `Ω`. Then `|[F] ζ|` is at most a
constant, independent of `F`, times the `L¹` norm over `Ω` of the reading of `F` in the chart. -/
theorem exists_forall_enorm_formCurrent_apply_le (o : Manifold.Orientation I M (Fin (j + l)))
    (y : M) {Ω : Set E} (hΩ : MeasurableSet Ω) (ζ : TestForm I M l)
    (hζ : closure {x | ζ x ≠ 0} ⊆ (extChartAt I y).source ∩ extChartAt I y ⁻¹' Ω)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : RoughForm I M ℝ j,
      (Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) x (F x)) →
        ‖o.formCurrent F ζ‖ₑ ≤ C * ∫⁻ v in Ω, ‖F.inChartAt y v‖ₑ ∂ν := by
  induction o using Manifold.Orientation.inductionOn with | h L => ?_
  have hE : finrank ℝ E = j + l := by simpa using L.card_eq.symm
  let b : Basis (Fin (j + l)) ℝ E := finBasisOfFinrankEq ℝ E hE
  have hKs : closure {x | ζ x ≠ 0} ⊆ (extChartAt I y).source := fun x hx ↦ (hζ hx).1
  -- The reading of `ζ` is bounded on its compact support.
  have hζc : ContinuousOn (RoughForm.inChartAt (⇑(TestForm.formEquiv ζ)) y)
      (extChartAt I y '' closure {x | ζ x ≠ 0}) :=
    (ζ.isSmoothForm_formEquiv.continuousOn_inChartAt y).mono
      (image_subset_iff.2 fun x hx ↦ (extChartAt I y).map_source (hKs hx))
  obtain ⟨B, hB⟩ := (ζ.isCompact_tsupport.image_of_continuousOn
    ((continuousOn_extChartAt y).mono hKs)).exists_bound_of_continuousOn hζc
  let D : ℝ := (j + l).choose j * ‖ContinuousLinearMap.mul ℝ ℝ‖ * max B 0 * ∏ i, ‖b i‖
  refine ⟨b.addHaar.addHaarScalarFactor ν * ENNReal.ofReal D,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, fun F hF ↦ ?_⟩
  have hsupp : _root_.tsupport (α := E [⋀^Fin (j + l)]→L[ℝ] ℝ)
      (F.wedge ⇑(TestForm.formEquiv ζ)) ⊆ (extChartAt I y).source := by
    rw [RoughForm.wedge_def]
    exact ((RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans
      (TestForm.closure_support_formEquiv ζ).subset).trans hKs
  rw [formCurrent_apply _ hF, integralTopForm_eq_chartIntegral L _
    (integrableTopForm_wedge_formEquiv hE hF ζ) y hsupp, L.chartIntegral_eq_integral _ b y]
  rw [eNorm_mul, ← ofReal_norm, Int.norm_cast_real, Int.norm_coe_units,
    ENNReal.ofReal_one, one_mul]
  calc _ ≤ ∫⁻ v, Ω.indicator (fun v ↦ ENNReal.ofReal D * ‖F.inChartAt y v‖ₑ) v ∂b.addHaar :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono
          (enorm_signedInChartAt_wedge_le L b y (fun x hx ↦ (hζ hx).2) hB F))
    _ = _ := by
        rw [lintegral_indicator hΩ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul b.addHaar ν, Measure.restrict_smul,
          lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        ring

end Manifold.Orientation

end TauCeti
