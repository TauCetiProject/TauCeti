/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LimitAdd

/-!
# Local `Lᵖ` convergence of differentials

Let `M` be a boundaryless `C¹` manifold modelled on a finite-dimensional real normed space `E`, and
`F` a normed space. A family `D i` of fields of linear maps `T_xM → F` converges to `D₀` in
`Lᵖ_loc` when, in every chart `e` of the `C¹` maximal atlas, the chart expressions
`y ↦ D i (e⁻¹ y) ∘ de⁻¹_y` (`TauCeti.chartWeakMFDeriv`) converge to that of `D₀` in `Lᵖ(K)`, for
every compact subset `K` of the chart target. This is `TauCeti.TendstoLpLocMFDeriv`. No Riemannian
metric on `M` is involved.

For `1 ≤ p` it suffices to test one chart around each point, on one neighbourhood in the chart
(`TauCeti.tendstoLpLocMFDeriv_of_forall_exists`): on compact sets a change of charts has bounded
derivative and Jacobian bounded below, so it changes `Lᵖ` norms by at most a constant factor, and a
compact set is covered by finitely many of the neighbourhoods.

## Main definitions

* `TauCeti.TendstoLpLocMFDeriv`: convergence in `Lᵖ_loc` of fields of linear maps on tangent spaces.

## Main results

* `TauCeti.tendstoLpLocMFDeriv_of_forall_exists`: convergence can be tested near each point.
* `TauCeti.tendstoLpLocMFDeriv_of_forall_exists_eqOn`: it depends on the fields near each point.
* `TauCeti.TendstoLpLocMFDeriv.add`, `TauCeti.TendstoLpLocMFDeriv.finsetSum`: sums of convergent
  families converge.
* `TauCeti.TendstoLpLocMFDeriv.mono_exponent`: the exponent may be decreased.
* `TauCeti.TendstoLpLocMFDeriv.congr_ae`: the fields may be changed on null sets.
* `TauCeti.tendstoLpLocMFDeriv_modelWithCornersSelf_iff`: the meaning on a normed space.
* `TauCeti.chartWeakMFDeriv_mvfderiv`: the chart expression of the differential of a function is the
  derivative of its representative.
* `TauCeti.chartWeakMFDeriv_smul_add_smulRight`: the product rule for chart expressions.
* `TauCeti.TendstoLpLocMFDeriv.tendsto_eLpNorm_fderiv_sub`: convergence of the differentials of
  differentiable functions, read as convergence of the derivatives of their representatives.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (weak derivatives of
  functions on a manifold, defined in charts).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {l : Filter ι}
  {D D' : ι → (x : M) → TangentSpace I x →L[ℝ] F} {D₀ D₀' : (x : M) → TangentSpace I x →L[ℝ] F}
  {e e' : OpenPartialHomeomorph M H}

variable (I) in
/-- The fields `D i` of linear maps `T_xM → F` converge to `D₀` in `Lᵖ_loc` along the filter `l`: in
every chart of the `C¹` maximal atlas, the chart expressions converge in `Lᵖ(K)` for every compact
subset `K` of the chart target, for the measure `volume` on the model. -/
def TendstoLpLocMFDeriv (p : ℝ≥0∞) (D : ι → (x : M) → TangentSpace I x →L[ℝ] F) (l : Filter ι)
    (D₀ : (x : M) → TangentSpace I x →L[ℝ] F) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ K, IsCompact K → K ⊆ (e.extend I).target →
    Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) p
      (volume.restrict K)) l (𝓝 0)

/-- Unfolding characterization of `TendstoLpLocMFDeriv`. -/
theorem tendstoLpLocMFDeriv_iff :
    TendstoLpLocMFDeriv I p D l D₀ ↔
      ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ K, IsCompact K → K ⊆ (e.extend I).target →
        Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) p
          (volume.restrict K)) l (𝓝 0) :=
  Iff.rfl

/-- Convergence in `Lᵖ_loc` passes to a finer filter, composed with a map of index sets. -/
theorem TendstoLpLocMFDeriv.comp {κ : Type*} {k : Filter κ} {φ : κ → ι}
    (h : TendstoLpLocMFDeriv I p D l D₀) (hφ : Tendsto φ k l) :
    TendstoLpLocMFDeriv I p (fun i ↦ D (φ i)) k D₀ :=
  fun e he K hK hKe ↦ (h e he K hK hKe).comp hφ

/-- Convergence in `Lᵖ_loc` implies convergence in `L^q_loc` for every `q ≤ p`. -/
theorem TendstoLpLocMFDeriv.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {q : ℝ≥0∞} (h : TendstoLpLocMFDeriv I p D l D₀) (hqp : q ≤ p) :
    TendstoLpLocMFDeriv I q D l D₀ := by
  refine tendstoLpLocMFDeriv_iff.2 fun e he K hK hKe ↦ ?_
  have hlim := h e he K hK hKe
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  rcases eq_or_ne q 0 with rfl | hq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually_ne ENNReal.zero_ne_top] with i hi
    exact (eLpNorm_exponent_zero (aestronglyMeasurable_of_eLpNorm_ne_top hi)).symm
  · have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
      rcases eq_or_ne p ⊤ with rfl | hp
      · simp
      · exact sub_nonneg.2 (one_div_le_one_div_of_le
          (ENNReal.toReal_pos hq (ne_top_of_le_ne_top hp hqp)) (ENNReal.toReal_mono hp hqp))
    have hlim' := ENNReal.Tendsto.mul_const hlim
      (.inr (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top (volume.restrict K) univ)))
    rw [zero_mul] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlim.eventually_ne ENNReal.zero_ne_top] with i hi
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (aestronglyMeasurable_of_eLpNorm_ne_top hi)

/-- The sum of two families converging in `Lᵖ_loc` converges to the sum of the limits. -/
theorem TendstoLpLocMFDeriv.add (h : TendstoLpLocMFDeriv I p D l D₀)
    (h' : TendstoLpLocMFDeriv I p D' l D₀') :
    TendstoLpLocMFDeriv I p (fun i ↦ D i + D' i) l (D₀ + D₀') := by
  refine tendstoLpLocMFDeriv_iff.2 fun e he K hK hKe ↦ ?_
  have hsum (i : ι) : chartWeakMFDeriv I e (D i + D' i) - chartWeakMFDeriv I e (D₀ + D₀') =
      (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) +
        (chartWeakMFDeriv I e (D' i) - chartWeakMFDeriv I e D₀') := funext fun y ↦ by
    rw [Pi.sub_apply, chartWeakMFDeriv_add, chartWeakMFDeriv_add]
    exact add_sub_add_comm ..
  simp only [hsum]
  exact tendsto_eLpNorm_add_zero (h e he K hK hKe) (h' e he K hK hKe)

/-- A constant family converges in `Lᵖ_loc`. -/
theorem tendstoLpLocMFDeriv_const : TendstoLpLocMFDeriv I p (fun _ : ι ↦ D₀) l D₀ :=
  tendstoLpLocMFDeriv_iff.2 fun e _ K _ _ ↦
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun _ ↦ by
      rw [sub_self]
      exact (eLpNorm_zero (ε := E →L[ℝ] F)).symm

/-- A finite sum of families converging in `Lᵖ_loc` converges to the sum of the limits. -/
theorem TendstoLpLocMFDeriv.finsetSum {κ : Type*} {s : Finset κ}
    {D : κ → ι → (x : M) → TangentSpace I x →L[ℝ] F} {D₀ : κ → (x : M) → TangentSpace I x →L[ℝ] F}
    (h : ∀ k ∈ s, TendstoLpLocMFDeriv I p (D k) l (D₀ k)) :
    TendstoLpLocMFDeriv I p (fun i ↦ ∑ k ∈ s, D k i) l (∑ k ∈ s, D₀ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoLpLocMFDeriv_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

omit [MeasureSpace E] in
/-- The chart expression of a field vanishes at the points where the field does. -/
theorem chartWeakMFDeriv_eq_zero {y : E} (h : D₀ ((e.extend I).symm y) = 0) :
    chartWeakMFDeriv I e D₀ y = 0 := by
  rw [chartWeakMFDeriv_apply, h]
  exact ContinuousLinearMap.zero_comp _

variable [I.Boundaryless]

omit [MeasureSpace E] in
/-- **Transition law for chart expressions.** On the overlap of two charts, the chart expression in
`e'` is that in `e` read through the chart change `Φ = e ∘ e'⁻¹` and composed with its
derivative. -/
theorem chartWeakMFDeriv_comp_fderiv_transition (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas I 1 M) {y : E}
    (hy : y ∈ (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source) :
    (chartWeakMFDeriv I e D₀ ((e.extend I ∘ (e'.extend I).symm) y)).comp
      (fderiv ℝ (e.extend I ∘ (e'.extend I).symm) y) = chartWeakMFDeriv I e' D₀ y := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  rw [chartWeakMFDeriv_eq_chartTangentHom fun _ ↦ (0 : F),
    chartWeakMFDeriv_eq_chartTangentHom fun _ ↦ (0 : F)]
  exact chartTangentHom_comp_fderiv_transition he he' _ D₀ (hΩ.interior_eq.symm ▸ hy)

omit [MeasureSpace E] in
/-- The chart expression of the differential of a function is the derivative of its representative
in the chart. -/
theorem chartWeakMFDeriv_mvfderiv (he : e ∈ IsManifold.maximalAtlas I 1 M) {u : M → F} {y : E}
    (hy : y ∈ (e.extend I).target)
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ mvfderiv I u x) y = fderiv ℝ (u ∘ (e.extend I).symm) y := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm y :=
    e.mdifferentiableAt_extend_symm_of_mem_interior one_ne_zero he
      ((e.isOpen_extend_target (I := I)).interior_eq.symm ▸ hy)
  have h := mfderiv_comp y hu hsymm
  rw [mfderiv_eq_fderiv] at h
  exact (chartWeakMFDeriv_apply e y).trans h.symm

omit [MeasureSpace E] in
/-- **Product rule for chart expressions.** The chart expression of `ρ • D₀ + dρ ⊗ u` is
`ρ • D₀ + D(ρ) ⊗ u`, with `ρ`, `u` and `D₀` read in the chart. -/
theorem chartWeakMFDeriv_smul_add_smulRight (he : e ∈ IsManifold.maximalAtlas I 1 M) {ρ : M → ℝ}
    {u : M → F} {y : E} (hy : y ∈ (e.extend I).target)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ ρ x • D₀ x + (mvfderiv I ρ x).smulRight (u x)) y =
      (ρ ∘ (e.extend I).symm) y • chartWeakMFDeriv I e D₀ y +
        (fderiv ℝ (ρ ∘ (e.extend I).symm) y).smulRight ((u ∘ (e.extend I).symm) y) := by
  rw [← chartWeakMFDeriv_mvfderiv he hy hρ]
  simp only [chartWeakMFDeriv_apply]
  exact ContinuousLinearMap.add_comp ..

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Change of charts for one point: convergence of the chart expressions in `Lᵖ` of a neighbourhood
of `e x` gives convergence in `Lᵖ` of a neighbourhood of `e' x`. -/
private theorem exists_mem_nhds_tendsto_of_chart (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas I 1 M) {y : E}
    (hy : y ∈ (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source) {K : Set E}
    (hK : K ∈ 𝓝 (e.extend I ((e'.extend I).symm y)))
    (h : Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) p
      (volume.restrict K)) l (𝓝 0)) :
    ∃ S ∈ 𝓝 y, Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e' (D i) - chartWeakMFDeriv I e' D₀) p
      (volume.restrict S)) l (𝓝 0) := by
  set Ω := (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source
  set Φ := e.extend I ∘ (e'.extend I).symm
  have hΩ : IsOpen Ω := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  have hΦ : ContDiffOn ℝ 1 Φ Ω := I.contDiffOn_extend_comp_extend_symm he' he
  -- A compact ball around `y` in the overlap which the chart change maps into `K`.
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hΩ.mem_nhds hy)
    ((hΦ.continuousOn.continuousAt (hΩ.mem_nhds hy)) hK))
  have hSΩ : closedBall y r ⊆ Ω := fun z hz ↦ (hball hz).1
  have hSK : Φ '' closedBall y r ⊆ K := image_subset_iff.2 fun z hz ↦ (hball hz).2
  have hinj : InjOn Φ (closedBall y r) := fun a ha b hb hab ↦
    (e'.extend I).symm.injOn (hSΩ ha).1 (hSΩ hb).1 <| (e.extend I).injOn
      (e.extend_source (I := I) ▸ (hSΩ ha).2) (e.extend_source (I := I) ▸ (hSΩ hb).2) hab
  obtain ⟨c, L, hc, hcK, hLK⟩ := exists_det_bounds_of_isCompact hΩ hΦ (isCompact_closedBall y r)
    hSΩ fun z hz ↦ I.det_fderiv_extendCoordChange_ne_zero one_ne_zero he' he
      (hΩ.interior_eq.symm ▸ hSΩ hz)
  refine ⟨closedBall y r, closedBall_mem_nhds y hr, ?_⟩
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L)
    (ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal) h
      (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')))) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h.eventually_ne ENNReal.zero_ne_top] with i hi
  have hmeas := (aestronglyMeasurable_of_eLpNorm_ne_top hi).mono_measure
    (Measure.restrict_mono hSK le_rfl)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) ((eLpNorm_comp_fderiv_restrict_le hΩ
    (hΦ.differentiableOn one_ne_zero) hinj hSΩ measurableSet_closedBall hc hcK hLK hmeas).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, ContinuousLinearMap.sub_comp,
      chartWeakMFDeriv_comp_fderiv_transition he he' (hSΩ hz),
      chartWeakMFDeriv_comp_fderiv_transition he he' (hSΩ hz)]
  · gcongr

/-- **Convergence in `Lᵖ_loc` is local.** Let `1 ≤ p`. If around every point `x` there is a chart
`e` of the `C¹` maximal atlas and a neighbourhood of `e x` on which the chart expressions converge
in `Lᵖ`, then the fields converge in `Lᵖ_loc`. -/
theorem tendstoLpLocMFDeriv_of_forall_exists (hp : 1 ≤ p)
    (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧ ∃ K ∈ 𝓝 (e.extend I x),
      Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) p
        (volume.restrict K)) l (𝓝 0)) :
    TendstoLpLocMFDeriv I p D l D₀ := by
  intro e' he' K' hK' hKe'
  refine hK'.induction_on (p := fun s ↦ Tendsto (fun i ↦ eLpNorm (chartWeakMFDeriv I e' (D i) -
    chartWeakMFDeriv I e' D₀) p (volume.restrict s)) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun s t hst ht ↦ ?_) (fun s t hs ht ↦ ?_) fun y hy ↦ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun i ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)
  · have hadd := hs.add ht
    rw [add_zero] at hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd (fun _ ↦ zero_le)
      fun i ↦ (eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)).trans
        (eLpNorm_add_measure_le _ hp)
  · obtain ⟨e, he, hxe, K, hK, hlim⟩ := h ((e'.extend I).symm y)
    obtain ⟨S, hS, hSlim⟩ := exists_mem_nhds_tendsto_of_chart he he' ⟨hKe' hy, hxe⟩ hK hlim
    exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, hSlim⟩

/-- On a normed space seen as a manifold over itself, and for `1 ≤ p`, convergence in `Lᵖ_loc` is
convergence in `Lᵖ(K)` for every compact set `K`. -/
theorem tendstoLpLocMFDeriv_modelWithCornersSelf_iff (hp : 1 ≤ p)
    {D : ι → E → E →L[ℝ] F} {D₀ : E → E →L[ℝ] F} :
    TendstoLpLocMFDeriv 𝓘(ℝ, E) p D l D₀ ↔ ∀ K : Set E, IsCompact K →
      Tendsto (fun i ↦ eLpNorm (D i - D₀) p (volume.restrict K)) l (𝓝 0) := by
  -- The identity is a chart, in which the chart expression of a field is the field itself.
  have he : OpenPartialHomeomorph.refl E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 E :=
    IsManifold.chart_mem_maximalAtlas (0 : E)
  have hsymm : ⇑((OpenPartialHomeomorph.refl E).extend 𝓘(ℝ, E)).symm = id := by ext; simp
  have hchart' (T : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] F) (y : E) :
      chartWeakMFDeriv 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) T y = T y := by
    rw [chartWeakMFDeriv_apply, hsymm, mfderiv_id]
    exact ContinuousLinearMap.comp_id _
  have hchart (T : E → E →L[ℝ] F) :
      chartWeakMFDeriv 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) T = T := funext (hchart' T)
  refine ⟨fun h K hK ↦ ?_, fun h ↦ tendstoLpLocMFDeriv_of_forall_exists hp fun x ↦
    ⟨_, he, mem_univ x, closedBall _ 1, closedBall_mem_nhds _ one_pos, ?_⟩⟩
  · simpa only [hchart] using h _ he K hK (by simp)
  · simpa only [hchart] using h _ (isCompact_closedBall _ 1)

omit [I.Boundaryless] in
/-- Changing the fields of a convergent family, and their limit, on null sets of `M` keeps
convergence in `Lᵖ_loc`. -/
theorem TendstoLpLocMFDeriv.congr_ae [IsManifold I 1 M] (h : TendstoLpLocMFDeriv I p D l D₀)
    (hD : ∀ i, ∀ᶠ x in Manifold.ae I M, D i x = D' i x)
    (hD₀ : ∀ᶠ x in Manifold.ae I M, D₀ x = D₀' x) : TendstoLpLocMFDeriv I p D' l D₀' := by
  refine tendstoLpLocMFDeriv_iff.2 fun e he K hK hKe ↦ (h e he K hK hKe).congr fun i ↦
    eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet,
    ae_restrict_of_ae (Manifold.ae_extend_of_ae (hD i) he volume),
    ae_restrict_of_ae (Manifold.ae_extend_of_ae hD₀ he volume)] with y hy h₁ h₂
  simp only [Pi.sub_apply, chartWeakMFDeriv_apply, h₁ (hKe hy), h₂ (hKe hy)]

/-- **Convergence in `Lᵖ_loc` depends on the fields near each point.** Let `1 ≤ p`. If every point
has a neighbourhood on which the fields `D i` and `D₀` agree with fields `D' i` and `D₀'` such that
`D' i → D₀'` in `Lᵖ_loc`, then `D i → D₀` in `Lᵖ_loc`. -/
theorem tendstoLpLocMFDeriv_of_forall_exists_eqOn [IsManifold I 1 M] (hp : 1 ≤ p)
    (h : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ (D' : ι → (x : M) → TangentSpace I x →L[ℝ] F)
      (D₀' : (x : M) → TangentSpace I x →L[ℝ] F), TendstoLpLocMFDeriv I p D' l D₀' ∧
        ∀ z ∈ U, D₀ z = D₀' z ∧ ∀ i, D i z = D' i z) :
    TendstoLpLocMFDeriv I p D l D₀ := by
  refine tendstoLpLocMFDeriv_of_forall_exists hp fun x ↦ ?_
  obtain ⟨U, hU, D', D₀', hlim, heq⟩ := h x
  have he : chartAt H x ∈ IsManifold.maximalAtlas I 1 M := IsManifold.chart_mem_maximalAtlas x
  refine ⟨chartAt H x, he, mem_chart_source H x, ?_⟩
  -- A closed ball in the chart target whose points come from `U`.
  have hsymm : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    continuousAt_extChartAt_symm x
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))
    (hsymm (extChartAt_to_inv (I := I) x ▸ hU)))
  refine ⟨closedBall (extChartAt I x x) r, closedBall_mem_nhds _ hr,
    (hlim _ he _ (isCompact_closedBall _ r) fun y hy ↦ (hball hy).1).congr fun i ↦
      eLpNorm_congr_ae ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  have hy' := heq _ (hball hy).2
  simp only [Pi.sub_apply, chartWeakMFDeriv_apply]
  exact (congrArg₂ (fun A B ↦ ContinuousLinearMap.comp A _ - ContinuousLinearMap.comp B _)
    (hy'.2 i) hy'.1).symm

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Convergence of the derivatives of the representatives.** If the differentials of the
differentiable functions `v i` converge to `D₀` in `Lᵖ_loc`, then in every chart the derivatives of
their representatives converge to the chart expression of `D₀` in `Lᵖ(K)`, for every compact subset
`K` of the chart target. -/
theorem TendstoLpLocMFDeriv.tendsto_eLpNorm_fderiv_sub {v : ι → M → F}
    (h : TendstoLpLocMFDeriv I p (fun i x ↦ mvfderiv I (v i) x) l D₀)
    (hv : ∀ i, MDifferentiable I 𝓘(ℝ, F) (v i)) (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {K : Set E} (hK : IsCompact K) (hKe : K ⊆ (e.extend I).target) :
    Tendsto (fun i ↦ eLpNorm (fderiv ℝ (v i ∘ (e.extend I).symm) - chartWeakMFDeriv I e D₀) p
      (volume.restrict K)) l (𝓝 0) := by
  refine (h e he K hK hKe).congr fun i ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
  rw [Pi.sub_apply, Pi.sub_apply, chartWeakMFDeriv_mvfderiv he (hKe hy) (hv i _)]

end TauCeti
