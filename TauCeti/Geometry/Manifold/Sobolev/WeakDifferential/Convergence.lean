/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Local `Lᵖ` convergence of differentials

Let `M` be a boundaryless `C¹` manifold modelled on a finite-dimensional real normed space `E`, and
`F` a normed space. A family `D i` of fields of linear maps `T_xM → F` converges to `D₀` in
`Lᵖ_loc` when, in every chart `e` of the `C¹` maximal atlas, the chart expressions
`y ↦ D i (e⁻¹ y) ∘ de⁻¹_y` (`TauCeti.chartWeakMFDeriv`) converge to that of `D₀` in `Lᵖ(K)`, for
every compact subset `K` of the chart target. This is `TauCeti.TendstoLpLocMFDeriv`. No Riemannian
metric on `M` is involved.

It suffices to test one chart around each point, on one neighbourhood in the chart
(`TauCeti.tendstoLpLocMFDeriv_of_forall_exists`): on compact sets a change of charts has bounded
derivative and Jacobian bounded below, so it changes `Lᵖ` norms by at most a constant factor, and a
compact set is covered by finitely many of the neighbourhoods. This holds for every exponent `p`.

## Main definitions

* `TauCeti.TendstoLpLocMFDeriv`: convergence in `Lᵖ_loc` of fields of linear maps on tangent spaces.

## Main results

* `TauCeti.tendstoLpLocMFDeriv_of_forall_exists`: convergence can be tested near each point.
* `TauCeti.tendstoLpLocMFDeriv_of_forall_exists_eqOn`: it depends on the fields near each point.
* `TauCeti.TendstoLpLocMFDeriv.add`, `TauCeti.TendstoLpLocMFDeriv.finsetSum`: sums of convergent
  families converge.
* `TauCeti.TendstoLpLocMFDeriv.neg`, `TauCeti.TendstoLpLocMFDeriv.sub`,
  `TauCeti.TendstoLpLocMFDeriv.const_smul`, `TauCeti.TendstoLpLocMFDeriv.clm_comp`: convergence is
  preserved by negation, differences, scalar multiples and postcomposition with a continuous linear
  map.
* `TauCeti.TendstoLpLocMFDeriv.ae_eq`: for `p ≠ 0` the limit is unique up to null sets of `M`.
* `TauCeti.TendstoLpLocMFDeriv.mono_exponent`: the exponent may be decreased.
* `TauCeti.TendstoLpLocMFDeriv.congr_ae`: the fields may be changed on null sets.
* `TauCeti.tendstoLpLocMFDeriv_modelWithCornersSelf_iff`: the meaning on a normed space.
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

variable {E H M F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}
  {l : Filter ι} {D D' : ι → (x : M) → TangentSpace I x →L[ℝ] F}
  {D₀ D₀' : (x : M) → TangentSpace I x →L[ℝ] F} {e e' : OpenPartialHomeomorph M H}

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
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  exact tendsto_eLpNorm_zero_of_exponent_le hqp (h e he K hK hKe)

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
  exact tendsto_eLpNorm_add_of_tendsto (h e he K hK hKe) (h' e he K hK hKe)

/-- Postcomposition with a continuous linear map `L : F → G` preserves convergence in `Lᵖ_loc`. -/
theorem TendstoLpLocMFDeriv.clm_comp (h : TendstoLpLocMFDeriv I p D l D₀) (L : F →L[ℝ] G) :
    TendstoLpLocMFDeriv I p (fun i x ↦ L.comp (D i x)) l fun x ↦ L.comp (D₀ x) := by
  refine tendstoLpLocMFDeriv_iff.2 fun e he K hK hKe ↦ ?_
  let A : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] G := L.postcomp E
  have hle (i : ι) : eLpNorm (chartWeakMFDeriv I e (fun x ↦ L.comp (D i x)) -
      chartWeakMFDeriv I e fun x ↦ L.comp (D₀ x)) p (volume.restrict K) ≤
        ‖A‖ₑ * eLpNorm (chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀) p
          (volume.restrict K) := by
    refine (congrArg (eLpNorm · p (volume.restrict K)) (funext fun y ↦ ?_)).trans_le
      (A.eLpNorm_comp_le (u := chartWeakMFDeriv I e (D i) - chartWeakMFDeriv I e D₀))
    rw [Pi.sub_apply, chartWeakMFDeriv_clm_comp, chartWeakMFDeriv_clm_comp, Pi.sub_apply,
      ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.comp_sub]
  have hlim := ENNReal.Tendsto.const_mul (a := ‖A‖ₑ) (h e he K hK hKe) (.inr eNorm_ne_top)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- Scalar multiplication preserves convergence in `Lᵖ_loc`. -/
theorem TendstoLpLocMFDeriv.const_smul (h : TendstoLpLocMFDeriv I p D l D₀) (c : ℝ) :
    TendstoLpLocMFDeriv I p (fun i ↦ c • D i) l (c • D₀) := by
  have hc := h.clm_comp (c • .id ℝ F)
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] at hc
  exact hc

/-- Negation preserves convergence in `Lᵖ_loc`. -/
theorem TendstoLpLocMFDeriv.neg (h : TendstoLpLocMFDeriv I p D l D₀) :
    TendstoLpLocMFDeriv I p (fun i ↦ -D i) l (-D₀) := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1)

/-- The difference of two families converging in `Lᵖ_loc` converges to the difference of the
limits. -/
theorem TendstoLpLocMFDeriv.sub (h : TendstoLpLocMFDeriv I p D l D₀)
    (h' : TendstoLpLocMFDeriv I p D' l D₀') :
    TendstoLpLocMFDeriv I p (fun i ↦ D i - D' i) l (D₀ - D₀') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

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

variable [I.Boundaryless] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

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

/-- **Convergence in `Lᵖ_loc` is local.** If around every point `x` there is a chart
`e` of the `C¹` maximal atlas and a neighbourhood of `e x` on which the chart expressions converge
in `Lᵖ`, then the fields converge in `Lᵖ_loc`. -/
theorem tendstoLpLocMFDeriv_of_forall_exists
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
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_add_measure_of_tendsto hs ht) (fun _ ↦ zero_le)
      fun i ↦ eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
  · obtain ⟨e, he, hxe, K, hK, hlim⟩ := h ((e'.extend I).symm y)
    obtain ⟨S, hS, hSlim⟩ := exists_mem_nhds_tendsto_of_chart he he' ⟨hKe' hy, hxe⟩ hK hlim
    exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, hSlim⟩

/-- On a normed space seen as a manifold over itself, convergence in `Lᵖ_loc` is
convergence in `Lᵖ(K)` for every compact set `K`. -/
theorem tendstoLpLocMFDeriv_modelWithCornersSelf_iff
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
  refine ⟨fun h K hK ↦ ?_, fun h ↦ tendstoLpLocMFDeriv_of_forall_exists fun x ↦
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

omit [I.Boundaryless] in
/-- **Uniqueness of limits.** For `p ≠ 0`, two limits in `Lᵖ_loc` of the same family agree almost
everywhere on `M`. -/
theorem TendstoLpLocMFDeriv.ae_eq [IsManifold I 1 M] [l.NeBot] (hp : p ≠ 0)
    (h : TendstoLpLocMFDeriv I p D l D₀) (h' : TendstoLpLocMFDeriv I p D l D₀') :
    ∀ᶠ x in Manifold.ae I M, D₀ x = D₀' x := by
  have key (x : M) : ∀ᵐ y ∂volume.restrict (interior (extChartAt I x).target),
      chartWeakMFDeriv I (chartAt H x) D₀ y = chartWeakMFDeriv I (chartAt H x) D₀' y := by
    have he : chartAt H x ∈ IsManifold.maximalAtlas I 1 M := IsManifold.chart_mem_maximalAtlas x
    -- The interior of the chart target is a countable union of compact sets.
    have hσ : IsSigmaCompact (interior (extChartAt I x).target) := by
      have := (isOpen_interior (s := (extChartAt I x).target)).locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    obtain ⟨K, hK, hKU⟩ := hσ
    rw [← hKU, ae_restrict_iUnion_iff]
    intro n
    have hKe : K n ⊆ (extChartAt I x).target :=
      (subset_iUnion K n).trans (hKU.trans_subset interior_subset)
    exact ae_eq_of_tendsto_eLpNorm_sub hp le_rfl (h _ he _ (hK n) hKe)
      (h' _ he _ (hK n) hKe)
  exact (ae_eq_on_of_chartWeakMFDeriv_ae_eq_on (P := fun _ ↦ True) fun x ↦
    (key x).mono fun _ hy _ ↦ hy).mono fun _ hx ↦ hx trivial

/-- **Convergence in `Lᵖ_loc` depends on the fields near each point.** If every point
has a neighbourhood on which the fields `D i` and `D₀` agree with fields `D' i` and `D₀'` such that
`D' i → D₀'` in `Lᵖ_loc`, then `D i → D₀` in `Lᵖ_loc`. -/
theorem tendstoLpLocMFDeriv_of_forall_exists_eqOn [IsManifold I 1 M]
    (h : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ (D' : ι → (x : M) → TangentSpace I x →L[ℝ] F)
      (D₀' : (x : M) → TangentSpace I x →L[ℝ] F), TendstoLpLocMFDeriv I p D' l D₀' ∧
        ∀ z ∈ U, D₀ z = D₀' z ∧ ∀ i, D i z = D' i z) :
    TendstoLpLocMFDeriv I p D l D₀ := by
  refine tendstoLpLocMFDeriv_of_forall_exists fun x ↦ ?_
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
  rw [Pi.sub_apply, Pi.sub_apply, chartWeakMFDeriv_mvfderiv he
    ((e.isOpen_extend_target (I := I)).interior_eq.symm ▸ hKe hy) (hv i _)]

end TauCeti
