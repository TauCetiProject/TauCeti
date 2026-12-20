/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.CompactSupport
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.ExtChartAt.Integral

/-!
# Integrals of continuous families of top forms

Let `θ_p`, for `p` in an arbitrary topological space `P`, be top forms on an oriented manifold `M`,
all supported in one compact set `K`. This file shows that the integral `∫_M θ_p` depends
continuously on `p` as soon as the coordinate expressions of the forms are jointly continuous in
`p` and the point, on every preferred chart target
(`TauCeti.continuous_integralTopForm_of_continuousOn_inChartAt`). No smoothness in the parameter,
and no first countability of `P`, is needed.

Cover `K` by finitely many charts whose coordinate images lie in compact subsets `B_i` of the chart
targets (`TauCeti.exists_finite_precompact_chart_cover`). The integral is a finite sum of integrals
of signed coefficients over Borel pieces of the coordinate images
(`TauCeti.integralTopForm_eq_sum_disjointed_chart_integrals`). By compactness of `B_i`, joint
continuity makes the coefficients of `θ_p` uniformly close to those of `θ_(p₀)` on `B_i` for `p`
near `p₀`, and `B_i` has finite Haar measure, so each piece of the integral depends continuously on
`p`.

The main instance is the integral `∫_M β ∧ θ_p` of a fixed smooth `k`-form `β` against one-forms
`θ_p` whose sections `(p, x) ↦ θ_p x` of the cotangent bundle are jointly continuous
(`TauCeti.continuous_integralTopForm_wedge_of_continuous_degreeOneEquiv`): the coordinate expression
of a one-form is the fibre coordinate of its section in the preferred chart of the cotangent bundle,
so the coordinate expressions are jointly continuous
(`TauCeti.SmoothForm.continuousOn_inChartAt_of_continuous_degreeOneEquiv`), and the coordinate
expression of a wedge product is the wedge product of the coordinate expressions. The
compactly supported one-forms in a fixed support stage of the LF topology of bundle tests form
such a family, which makes the functionals `[ψ] ↦ ∫_M β ∧ ψ` of Poincaré duality continuous on
compactly supported de Rham cohomology.

## Main results

* `TauCeti.continuous_integralTopForm_of_continuousOn_inChartAt`: the integral of a family of top
  forms supported in one compact set, with jointly continuous coordinate expressions, is
  continuous in the parameter.
* `TauCeti.continuous_integralTopForm_wedge_of_continuous_degreeOneEquiv`: `p ↦ ∫_M β ∧ θ_p` is
  continuous for such one-forms supported in one compact set.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16 (integration of top forms through a finite chart cover).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {P : Type*} [TopologicalSpace P]

/-- The integral of the signed coefficient of `θ_p` over a set `A` with compact closure `B` in the
chart target depends continuously on `p`, when the coordinate expressions of the `θ_p` are jointly
continuous on the chart target: the coefficients are uniformly close on `B` for nearby parameters,
and the sign has absolute value one. -/
private theorem continuous_setIntegral_signedInChartAt [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν] {θ : P → RoughForm I M ℝ k} (b : Module.Basis (Fin k) ℝ E)
    (α : M) (σ : {x : M // x ∈ (extChartAt I α).source} → ℤˣ) {A B : Set E} (hB : IsCompact B)
    (hBt : B ⊆ (extChartAt I α).target) (hAB : A ⊆ B)
    (hθ : ContinuousOn (fun q : P × E ↦ (θ q.1).inChartAt α q.2)
      (univ ×ˢ (extChartAt I α).target))
    (hint : ∀ p, IntegrableOn ((θ p).signedInChartAt b α σ) A ν) :
    Continuous fun p ↦ ∫ y in A, (θ p).signedInChartAt b α σ y ∂ν := by
  set T := (extChartAt I α).target
  -- The coefficient of `θ p` in the chart, evaluated on the basis `b`.
  set c : P → E → ℝ := fun p y ↦ (θ p).inChartAt α y b
  have hc : ContinuousOn (fun q : P × E ↦ c q.1 q.2) (univ ×ˢ T) :=
    (continuous_eval_const (b : Fin k → E)).comp_continuousOn hθ
  refine continuous_iff_continuousAt.2 fun p₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hνB : ν B < ⊤ := hB.measure_lt_top
  set δ := ε / (ν.real B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  -- By compactness of `B`, the coefficients of `θ p` are uniformly `δ`-close to those of `θ p₀`
  -- on `B` for `p` near `p₀`.
  obtain ⟨v, hv, hnear⟩ := hB.mem_uniformity_of_prod (f := c) (s := univ)
    (hc.mono (prod_mono subset_rfl hBt)) (mem_univ p₀) (Metric.dist_mem_uniformity hδ)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with p hp
  have hνA : ν A < ⊤ := (measure_mono hAB).trans_lt hνB
  rw [dist_eq_norm, ← integral_sub (hint p) (hint p₀)]
  refine (norm_setIntegral_le_of_norm_le_const (C := δ) hνA fun y hy ↦ ?_).trans_lt ?_
  · -- On the chart target the signed coefficients are `±1` times the coefficients.
    have hyT := hBt (hAB hy)
    rw [RoughForm.signedInChartAt_apply, RoughForm.signedInChartAt_apply, dite_eq_left hyT,
      dite_eq_left hyT, ← mul_sub, norm_mul]
    have hs : ‖((σ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target hyT⟩ : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (σ ⟨(extChartAt I α).symm y, (extChartAt I α).map_target hyT⟩)
        with h | h <;> rw [h] <;> simp
    rw [hs, one_mul, ← dist_eq_norm]
    exact (hnear p hp y (hAB hy)).le
  · calc δ * ν.real A ≤ δ * ν.real B := by
          exact mul_le_mul_of_nonneg_left (measureReal_mono hAB hνB.ne) hδ.le
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [measureReal_nonneg (μ := ν) (s := B)]

variable [IsManifold I 1 M]

variable [FiniteDimensional ℝ E]

/-- **Integrals of continuous families of top forms are continuous.** Let `θ_p`, for `p` in a
topological space, be top forms on an oriented manifold, all supported in one compact set `K`,
whose coordinate expressions `(p, z) ↦ (θ_p).inChartAt α z` are jointly continuous on every
preferred chart target. Then `p ↦ ∫_M θ_p` is continuous. -/
theorem continuous_integralTopForm_of_continuousOn_inChartAt
    (o : Manifold.Orientation I M (Fin k)) {θ : P → RoughForm I M ℝ k} {K : Set M}
    (hK : IsCompact K) (hsupp : ∀ p, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (θ p) ⊆ K)
    (hθ : ∀ α : M, ContinuousOn (fun q : P × E ↦ (θ q.1).inChartAt α q.2)
      (univ ×ˢ (extChartAt I α).target)) :
    Continuous fun p ↦ integralTopForm o (θ p) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨l, rfl⟩ := o.exists_lift
  let b : Module.Basis (Fin k) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
  -- A finite chart cover of `K` whose coordinate images have compact closures in the targets.
  obtain ⟨n, α, u, B, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hK
  have hint (p : P) : IntegrableTopForm (θ p) := by
    refine (θ p).integrableTopForm_of_open_cover
      (hK.of_isClosed_subset (isClosed_tsupport _) (hsupp p)) b α u (fun i ↦ (hu i).1)
      (fun i ↦ by simpa only [extChartAt_source] using (hu i).2.1) ((hsupp p).trans hcover)
      fun i ↦ ?_
    have hcont : ContinuousOn ((θ p).signedInChartAt b (α i) fun _ ↦ 1)
        (extChartAt I (α i)).target :=
      (θ p).continuousOn_signedInChartAt b (α i) _ continuous_const
        ((hθ (α i)).comp (Continuous.prodMk_right p).continuousOn fun _ hz ↦ ⟨mem_univ _, hz⟩)
    exact ((hcont.mono (hu i).2.2.2.1).integrableOn_compact (hu i).2.2.1).mono_set
      (hu i).2.2.2.2
  have heq (p : P) := integralTopForm_eq_sum_disjointed_chart_integrals l (θ p) (hint p) b α u
    (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) ((hsupp p).trans hcover)
  simp only [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  exact continuous_setIntegral_signedInChartAt b (α i) _ (hu i).2.2.1 (hu i).2.2.2.1
    ((image_mono (disjointed_subset u i)).trans (hu i).2.2.2.2) (hθ (α i))
    fun p ↦ (signed_coefficient_integrable l (hint p) b (α i)).integrableOn

/-- **Pairing a fixed form with a continuous family of one-forms.** Let `β` be a smooth `k`-form
on an oriented manifold of dimension `k + 1`, and let `θ_p`, for `p` in a topological space, be
smooth one-forms supported in one compact set `K` whose sections `(p, x) ↦ θ_p x` of the cotangent
bundle are jointly continuous. Then `p ↦ ∫_M β ∧ θ_p` is continuous. -/
theorem continuous_integralTopForm_wedge_of_continuous_degreeOneEquiv
    (o : Manifold.Orientation I M (Fin (k + 1))) (β : SmoothForm I M ℝ k)
    {θ : P → SmoothForm I M ℝ 1}
    (hθ : Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2 (SmoothForm.degreeOneEquiv (θ q.1) q.2))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ p, _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (θ p).val ⊆ K) :
    Continuous fun p ↦ integralTopForm o (RoughForm.wedge β.val (θ p).val) := by
  refine continuous_integralTopForm_of_continuousOn_inChartAt o hK
    (fun p ↦ by
      rw [RoughForm.wedge_def]
      exact (RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans (hsupp p)) fun α ↦ ?_
  -- In a chart, the coordinate expression of the wedge is the wedge of the coordinate expressions.
  simp only [RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith,
    ← ContinuousAlternatingMap.pairedWedgeCLM_apply]
  have hβ : ContinuousOn (fun q : P × E ↦ RoughForm.inChartAt β.val α q.2)
      (univ ×ˢ (extChartAt I α).target) :=
    (β.isSmoothForm.continuousOn_inChartAt α).comp continuousOn_snd
      fun q (hq : q ∈ univ ×ˢ (extChartAt I α).target) ↦ hq.2
  exact (ContinuousAlternatingMap.pairedWedgeCLM
    (ContinuousLinearMap.mul ℝ ℝ)).continuous₂.comp_continuousOn
      (hβ.prodMk (SmoothForm.continuousOn_inChartAt_of_continuous_degreeOneEquiv hθ α))

end TauCeti
