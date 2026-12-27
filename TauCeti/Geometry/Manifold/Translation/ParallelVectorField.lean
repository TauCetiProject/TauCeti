/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Translation.Groupoid
import TauCeti.Geometry.Manifold.Flow.AxisChart
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Reverse
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Parallel vector fields on a manifold with a translation atlas

Let `M` be a manifold modelled on a real normed space `E` whose transition maps are locally
translations. A vector `w` of `E` defines the same tangent vector in every chart, so it defines a
vector field on `M`, the *parallel vector field* of `w`. Its trajectories are the straight lines of
direction `w`: in a chart of the maximal translation atlas the flow is `z ↦ z + t • w`, as long as
the segment from `z` to `z + t • w` lies in the target of the chart.

The flow need not be complete, but at each time it is locally a translation: if the trajectory of
`x` is defined at time `t`, then near `x` the flow `φ_t` is, in charts at `x` and at `φ_t x`, a
translation. This is proved by moving along the trajectory of `x`.

## Main definitions

* `TauCeti.parallelVectorField w`: the vector field on `M` that is `w` in every chart.

## Main results

* `TauCeti.contMDiff_parallelVectorField`: a parallel vector field is `C^n` for every `n`.
* `TauCeti.isMIntegralCurveOn_parallelVectorField_iff`: the integral curves are the curves of
  velocity `w` in the charts.
* `TauCeti.apply_flowOf_parallelVectorField_eq_add`: along a trajectory that stays in the source of
  a chart of the maximal translation atlas, the chart moves by `t • w`.
* `TauCeti.mem_flowDomain_parallelVectorField_and_flowOf_eq`: the flow is defined at least as long
  as the straight line stays in the target of a chart, and follows it.
* `TauCeti.eventually_forall_mem_flowDomain_and_flowOf_parallelVectorField_eq`: near `x`, the points
  of the straight line of direction `w` through `x` lie on the trajectory of `x`.
* `TauCeti.exists_eventuallyEq_add_chartAt_flowOf_parallelVectorField`: the flow at a fixed time is
  locally a translation.
* `TauCeti.isMIntegralCurve_parallelVectorField_quotientMk`: on the quotient of `E` by a discrete
  group of translations the trajectories are the images of the straight lines.
* `TauCeti.flowOf_parallelVectorField_quotientMk`: on this quotient the flow moves the class of `z`
  to the class of `z + t • w`.
* `TauCeti.mem_flowDomain_parallelVectorField_neg_iff`,
  `TauCeti.flowOf_parallelVectorField_neg`: the flow of `-w` is the flow of `w` run backwards.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the directional flows of a
  translation surface).
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The *parallel vector field* of a vector `w` on a manifold modelled on `E`: its value in the
tangent space at each point `x` is `w` in the preferred chart at `x`. If the transition maps are
locally translations, then it is `w` in every chart. -/
def parallelVectorField (w : E) : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun _ ↦ w

/-- Each tangent space of `M` is `E`, and the parallel vector field of `w` is constantly `w`. -/
theorem parallelVectorField_def (w : E) :
    (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) = fun _ ↦ w := (rfl)

/-- The parallel vector field of `-w` is the negative of that of `w`. -/
@[simp]
theorem parallelVectorField_neg (w : E) :
    (parallelVectorField (-w) : (x : M) → TangentSpace 𝓘(ℝ, E) x) = -parallelVectorField w := (rfl)

/-- The integral curves of the parallel vector field of `w` are the continuous curves that have the
velocity `w` at each point in the preferred chart there. -/
theorem isMIntegralCurveOn_parallelVectorField_iff {w : E} {γ : ℝ → M} {s : Set ℝ} :
    IsMIntegralCurveOn γ (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s ↔
      ∀ t ∈ s, ContinuousWithinAt γ s t ∧
        HasDerivWithinAt (fun r ↦ chartAt E (γ t) (γ r)) w s t := by
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  simp only [writtenInExtChartAt, mfld_simps, parallelVectorField_def]
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
    ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  -- The two derivatives differ only in the types of their codomains, `E` and the tangent space.
  exact Iff.rfl

variable [HasGroupoid M (translationGroupoid E)]

variable (M) in
/-- A parallel vector field on a manifold with a translation atlas is `C^n` for every `n`. -/
theorem contMDiff_parallelVectorField (w : E) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun x : M ↦ (⟨x, parallelVectorField w x⟩ : TangentBundle 𝓘(ℝ, E) M)) := fun x ↦ by
  refine (Bundle.contMDiffAt_section_iff x).2
    ((contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_)
  filter_upwards [chart_source_mem_nhds E x] with y hy
  rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange, parallelVectorField_def,
    tangentCoordChange_eq_id_of_hasGroupoid_translationGroupoid (mem_chart_source E y) hy]
  exact ContinuousLinearMap.id_apply w

/-- A function that near `y` differs from the preferred chart by a constant is differentiable at
`y`, and its derivative along the parallel vector field of `w` is `w`. -/
theorem mdifferentiableAt_and_mvfderiv_parallelVectorField_of_eventuallyEq {f : M → E} {y : M}
    {c : E} (h : f =ᶠ[𝓝 y] fun z ↦ c + chartAt E y z) (w : E) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f y ∧
      mvfderiv 𝓘(ℝ, E) f y (parallelVectorField w y) = w := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) y (ContinuousLinearMap.id ℝ E) := by
    have := (mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E y)
      (mem_chart_source E y)).hasMFDerivAt
    rwa [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E y),
      tangentCoordChange_eq_id_of_hasGroupoid_translationGroupoid (mem_chart_source E y)
        (mem_chart_source E y)] at this
  have h₂ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f y (ContinuousLinearMap.id ℝ E) := by
    have h₃ := (((hasFDerivAt_id (𝕜 := ℝ) (chartAt E y y)).const_add c).hasMFDerivAt).comp y h₁
    exact (h₃.congr_mfderiv (ContinuousLinearMap.id_comp _)).congr_of_eventuallyEq h
  refine ⟨h₂.mdifferentiableAt, ?_⟩
  rw [mvfderiv, h₂.mfderiv, parallelVectorField_def]
  -- What remains is the identification `NormedSpace.fromTangentSpace` of the tangent space of `E`
  -- with `E`, applied to the identity at `w`.
  rfl

section Chart

variable {e : OpenPartialHomeomorph M E} {w : E}

/-- Let `f` be a function that, near each point of an integral curve `γ` of the parallel vector
field of `w`, differs from the preferred chart by a constant. Then `f ∘ γ` is a straight line of
velocity `w`. -/
theorem _root_.IsMIntegralCurveOn.apply_eq_add_smul_of_parallelVectorField_of_eventuallyEq
    {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s)
    (hs : IsPreconnected s) {f : M → E}
    (hf : ∀ t ∈ s, ∃ c : E, f =ᶠ[𝓝 (γ t)] fun z ↦ c + chartAt E (γ t) z) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : f (γ t) = f (γ t₀) + (t - t₀) • w := by
  refine hγ.apply_eq_add_smul_of_mvfderiv_apply_eq hs (fun u hu ↦ ?_) (fun u hu ↦ ?_) ht₀ ht
  · obtain ⟨c, hc⟩ := hf u hu
    exact (mdifferentiableAt_and_mvfderiv_parallelVectorField_of_eventuallyEq hc w).1
  · obtain ⟨c, hc⟩ := hf u hu
    exact (mdifferentiableAt_and_mvfderiv_parallelVectorField_of_eventuallyEq hc w).2

/-- An integral curve of the parallel vector field of `w` that stays in the source of a chart of
the maximal translation atlas is, in the chart, a straight line of velocity `w`. -/
theorem _root_.IsMIntegralCurveOn.apply_eq_add_smul_of_parallelVectorField_of_mem_maximalAtlas
    {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s)
    (hs : IsPreconnected s) (he : e ∈ (translationGroupoid E).maximalAtlas M)
    (hse : MapsTo γ s e.source) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    e (γ t) = e (γ t₀) + (t - t₀) • w :=
  hγ.apply_eq_add_smul_of_parallelVectorField_of_eventuallyEq hs
    (fun _ hu ↦ mem_maximalAtlas_translationGroupoid_iff.1 he _ (hse hu)) ht₀ ht

/-- A chart of the maximal translation atlas is a partial diffeomorphism that carries the parallel
vector field of `w` to the constant field `w`. -/
private theorem exists_partialDiffeomorph_mfderiv_parallelVectorField_eq
    (he : e ∈ (translationGroupoid E).maximalAtlas M) (w : E) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E 1, Φ.source = e.source ∧ Φ.target = e.target ∧
      (∀ y, Φ y = e y) ∧ (∀ z, Φ.symm z = e.symm z) ∧
        ∀ y ∈ Φ.source, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y (parallelVectorField w y) = w := by
  let Φ := e.toPartialDiffeomorphOfMemMaximalAtlas (I := 𝓘(ℝ, E)) (n := 1)
    (StructureGroupoid.maximalAtlas_mono (translationGroupoid_le_contDiffGroupoid ℝ E 1) he)
  have hΦ (y : M) : Φ y = e y := e.toPartialDiffeomorphOfMemMaximalAtlas_apply _ y
  have hsource : Φ.source = e.source := e.toPartialDiffeomorphOfMemMaximalAtlas_source _
  refine ⟨Φ, hsource, e.toPartialDiffeomorphOfMemMaximalAtlas_target _, hΦ,
    e.toPartialDiffeomorphOfMemMaximalAtlas_symm_apply _, fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he y (hsource ▸ hy)
  exact (mdifferentiableAt_and_mvfderiv_parallelVectorField_of_eventuallyEq
    ((EventuallyEq.of_eq (funext hΦ)).trans hc) w).2

/-- A straight line of velocity `w` in the target of a chart of the maximal translation atlas is an
integral curve of the parallel vector field of `w`. -/
theorem isMIntegralCurveOn_symm_add_smul_parallelVectorField
    (he : e ∈ (translationGroupoid E).maximalAtlas M) {z : E} {s : Set ℝ}
    (hs : ∀ t ∈ s, z + t • w ∈ e.target) :
    IsMIntegralCurveOn (fun t ↦ e.symm (z + t • w))
      (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) s := by
  obtain ⟨Φ, -, htarget, -, hsymm, hΦ⟩ :=
    exists_partialDiffeomorph_mfderiv_parallelVectorField_eq he w
  rw [← htarget] at hs
  simpa only [Function.comp_def, hsymm] using
    ((isMIntegralCurve_translation w z).isMIntegralCurveOn s).map_of_mfderiv_eq
      (fun t ht ↦ Φ.symm.mdifferentiableAt one_ne_zero (hs t ht))
      fun t ht ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq one_ne_zero (Y := fun _ ↦ w) hΦ
        (hs t ht)

end Chart

/-! ### The flow -/

section Flow

variable [T2Space M] {e : OpenPartialHomeomorph M E} {w : E} {x : M} {t : ℝ}

/-- Along a trajectory of the parallel vector field of `w` that stays in the source of a chart of
the maximal translation atlas, the chart moves by `t • w`. -/
theorem apply_flowOf_parallelVectorField_eq_add
    (he : e ∈ (translationGroupoid E).maximalAtlas M)
    (h : (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x))
    (hs : ∀ s ∈ uIcc 0 t, flowOf (parallelVectorField w) s x ∈ e.source) :
    e (flowOf (parallelVectorField w) t x) = e x + t • w := by
  have hγ := (isMIntegralCurveOn_flowOf (contMDiff_parallelVectorField M w 1) x).mono
    (uIcc_subset_setOf_mem_flowDomain h)
  have := hγ.apply_eq_add_smul_of_parallelVectorField_of_mem_maximalAtlas isPreconnected_uIcc he hs
    left_mem_uIcc right_mem_uIcc
  simpa only [flowOf_zero, sub_zero] using this

/-- Let `x` lie in the source of a chart `e` of the maximal translation atlas. If the segment from
`e x` to `e x + t • w` lies in the target of `e`, then the trajectory of the parallel vector field
of `w` through `x` is defined at time `t` and follows this segment. -/
theorem mem_flowDomain_parallelVectorField_and_flowOf_eq
    (he : e ∈ (translationGroupoid E).maximalAtlas M) (hx : x ∈ e.source)
    (h : ∀ s ∈ uIcc 0 t, e x + s • w ∈ e.target) :
    (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) ∧
      flowOf (parallelVectorField w) t x = e.symm (e x + t • w) := by
  obtain ⟨Φ, -, htarget, -, hsymm, hΦ⟩ :=
    exists_partialDiffeomorph_mfderiv_parallelVectorField_eq he w
  rw [← htarget] at h
  simpa only [hsymm, e.left_inv hx] using Φ.flowOf_symm_eq_symm_add_smul one_ne_zero hΦ h

/-- **Points on a line through `x` lie on the trajectory of `x`.** For `y` close to `x`, if in the
preferred chart at `x` the difference of `y` and `x` is a multiple of `w`, then the trajectory
of the parallel vector field of `w` through `x` passes through `y`. -/
theorem eventually_forall_mem_flowDomain_and_flowOf_parallelVectorField_eq (w : E) (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ r : ℝ, chartAt E x y = chartAt E x x + r • w →
      (r, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) ∧
        flowOf (parallelVectorField w) r x = y := by
  suffices ∀ᶠ y in 𝓝 x, ∀ r : ℝ, chartAt E x y = chartAt E x x + r • w →
      ∀ s ∈ uIcc 0 r, chartAt E x x + s • w ∈ (chartAt E x).target by
    filter_upwards [this, chart_source_mem_nhds E x] with y hy hyx r hr
    obtain ⟨h₁, h₂⟩ := mem_flowDomain_parallelVectorField_and_flowOf_eq
      ((translationGroupoid E).chart_mem_maximalAtlas x) (mem_chart_source E x) (hy r hr)
    exact ⟨h₁, by rw [h₂, ← hr, (chartAt E x).left_inv hyx]⟩
  obtain rfl | hw := eq_or_ne w 0
  · simp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_forall_uIcc_add_smul_mem (R := ℝ) (chart_target_mem_nhds E x) w)
  filter_upwards [((chartAt E x).continuousAt (mem_chart_source E x)).eventually
    (Metric.ball_mem_nhds _ (mul_pos hε (norm_pos_iff.2 hw)))] with y hy r hr
  refine hball r ?_
  rw [hr, dist_eq_norm, add_sub_cancel_left, norm_smul,
    mul_lt_mul_iff_left₀ (norm_pos_iff.2 hw)] at hy
  rwa [mem_ball_zero_iff]

/-- Let `x` lie in the source of a chart `e` of the maximal translation atlas. If the segment from
`e x` to `e x + t • w` lies in the target of `e`, then for each point `y` near `x` the flow of the
parallel vector field of `w` is defined at time `t` and moves `e y` to `e y + t • w` in the target
of `e`. -/
theorem eventually_flowOf_parallelVectorField_eq
    (he : e ∈ (translationGroupoid E).maximalAtlas M) (hx : x ∈ e.source)
    (h : ∀ s ∈ uIcc 0 t, e x + s • w ∈ e.target) :
    ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y + t • w ∈ e.target ∧
      (t, y) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) ∧
        flowOf (parallelVectorField w) t y = e.symm (e y + t • w) := by
  -- For `y` near `x` the segment from `e y` to `e y + t • w` lies in the target of `e` as well.
  have hsegment : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 t, e y + s • w ∈ e.target := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    have hcont : ContinuousAt (fun p : M × ℝ ↦ e p.1 + p.2 • w) (x, s) :=
      ((e.continuousAt hx).comp continuousAt_fst).add (by fun_prop)
    exact hcont.eventually_mem (e.open_target.mem_nhds (h s hs))
  filter_upwards [e.open_source.mem_nhds hx, hsegment] with y hy hys
  exact ⟨hy, hys t right_mem_uIcc, mem_flowDomain_parallelVectorField_and_flowOf_eq he hy hys⟩

/-- Near `x` the time-`t` map of the flow of the parallel vector field of `w` is defined, is
continuous at `x`, and is a translation in the preferred charts at `x` and at its image. -/
private structure IsTranslationNear (w : E) (t : ℝ) (x : M) : Prop where
  eventually_mem_flowDomain : ∀ᶠ y in 𝓝 x,
    (t, y) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x)
  continuousAt : ContinuousAt (flowOf (parallelVectorField w) t) x
  exists_eventuallyEq : ∃ c : E, (fun y ↦ chartAt E (flowOf (parallelVectorField w) t x)
    (flowOf (parallelVectorField w) t y)) =ᶠ[𝓝 x] fun y ↦ c + chartAt E x y

/-- The flow is a translation near `x` if it moves `x` along a segment in the target of a chart. -/
private theorem isTranslationNear_of_segment
    (he : e ∈ (translationGroupoid E).maximalAtlas M) (hx : x ∈ e.source)
    (h : ∀ s ∈ uIcc 0 t, e x + s • w ∈ e.target) : IsTranslationNear w t x := by
  have hev := eventually_flowOf_parallelVectorField_eq he hx h
  obtain ⟨-, hxt, -, hx'⟩ := hev.self_of_nhds
  obtain ⟨c, hc⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he x hx
  obtain ⟨c', hc'⟩ := mem_maximalAtlas_translationGroupoid_iff.1 he _ (e.map_target hxt)
  have hcont : ContinuousAt (fun y ↦ e.symm (e y + t • w)) x :=
    (e.continuousAt_symm hxt).comp (f := fun y ↦ e y + t • w)
      ((e.continuousAt hx).add continuousAt_const)
  refine ⟨hev.mono fun _ hy ↦ hy.2.2.1, hcont.congr (hev.mono fun _ hy ↦ hy.2.2.2.symm),
    -c' + (c + t • w), ?_⟩
  rw [hx']
  filter_upwards [hev, hc, hcont.eventually hc'] with y hy' hcy hcy'
  obtain ⟨-, hyt, -, hy⟩ := hy'
  rw [e.right_inv hyt] at hcy'
  rw [hy, eq_neg_add_iff_add_eq.2 hcy'.symm, hcy]
  abel

/-- For a short time `t` the flow is a translation near `x`, and the reversed flow is a translation
near the image of `x`. -/
private theorem eventually_isTranslationNear (w : E) (x : M) :
    ∀ᶠ t : ℝ in 𝓝 0, IsTranslationNear w t x ∧
      IsTranslationNear w (-t) (flowOf (parallelVectorField w) t x) := by
  filter_upwards [eventually_forall_uIcc_add_smul_mem (R := ℝ) (chart_target_mem_nhds E x) w]
    with t ht
  have he := (translationGroupoid E).chart_mem_maximalAtlas x
  have hflow := (mem_flowDomain_parallelVectorField_and_flowOf_eq he (mem_chart_source E x) ht).2
  have htarget := ht t right_mem_uIcc
  refine ⟨isTranslationNear_of_segment he (mem_chart_source E x) ht,
    isTranslationNear_of_segment he (hflow ▸ (chartAt E x).map_target htarget) fun s hs ↦ ?_⟩
  rw [hflow, (chartAt E x).right_inv htarget, add_assoc, ← add_smul]
  refine ht _ ?_
  rw [mem_uIcc] at hs ⊢
  rcases hs with hs | hs
  · exact .inr ⟨by linarith, by linarith⟩
  · exact .inl ⟨by linarith, by linarith⟩

/-- If the flow is a translation near `x` at time `s`, and near the image of `x` at time `t`, then
it is a translation near `x` at time `s + t`. -/
private theorem IsTranslationNear.add {s : ℝ} (h₁ : IsTranslationNear w s x)
    (h₂ : IsTranslationNear w t (flowOf (parallelVectorField w) s x)) :
    IsTranslationNear w (s + t) x := by
  have hv := contMDiff_parallelVectorField M w 1
  obtain ⟨hdom₁, hcont₁, c, hc⟩ := h₁
  obtain ⟨hdom₂, hcont₂, c', hc'⟩ := h₂
  have hadd : ∀ᶠ y in 𝓝 x, (s + t, y) ∈ flowDomain (parallelVectorField w) ∧
      flowOf (parallelVectorField w) t (flowOf (parallelVectorField w) s y) =
        flowOf (parallelVectorField w) (s + t) y := by
    filter_upwards [hdom₁, hcont₁.eventually hdom₂] with y h₁ h₂ using flowOf_add hv h₁ h₂
  refine ⟨hadd.mono fun _ hy ↦ hy.1,
    (hcont₂.comp hcont₁).congr (hadd.mono fun _ hy ↦ hy.2), c' + c, ?_⟩
  rw [← hadd.self_of_nhds.2]
  filter_upwards [hc, hcont₁.eventually hc', hadd] with y h₁ h₂ h₃
  rw [← h₃.2, h₂, h₁, add_assoc]

/-- **The flow of a parallel vector field is locally a translation.** If the trajectory of `x` is
defined at time `t`, then near `x` the time-`t` map of the flow is a translation in the charts at
`x` and at its image. -/
theorem exists_eventuallyEq_add_chartAt_flowOf_parallelVectorField
    (h : (t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x)) :
    ∃ c : E, (fun y ↦ chartAt E (flowOf (parallelVectorField w) t x)
      (flowOf (parallelVectorField w) t y)) =ᶠ[𝓝 x] fun y ↦ c + chartAt E x y := by
  have hv := contMDiff_parallelVectorField M w 1
  -- The statement for the flow from time `a` to time `b` of the trajectory of `x`.
  let P (a b : ℝ) : Prop := IsTranslationNear w (b - a) (flowOf (parallelVectorField w) a x)
  suffices P 0 t by
    simpa only [P, sub_zero, flowOf_zero] using this.exists_eventuallyEq
  refine (ordConnected_setOf_mem_flowDomain (parallelVectorField w) x).isPreconnected.induction₂' P
    (fun a ha ↦ nhdsWithin_le_nhds ?_) (fun a b d ha hb _ h₁ h₂ ↦ ?_)
    (mem_flowDomain_zero_of_mem h) h
  · have hlim : Tendsto (fun b : ℝ ↦ b - a) (𝓝 a) (𝓝 0) := by
      simpa using (continuous_sub_right a).tendsto a
    filter_upwards [isOpen_maximalIntegralCurveInterval.mem_nhds (mem_flowDomain.1 ha),
      hlim.eventually (eventually_isTranslationNear w (flowOf (parallelVectorField w) a x))]
      with b hb hab
    have := (mem_flowDomain_flowOf_and_flowOf_eq_add hv (mem_flowDomain.2 hb) ha right_mem_uIcc).2
    rwa [this, add_sub_cancel, neg_sub] at hab
  · have hab := (mem_flowDomain_flowOf_and_flowOf_eq_add hv hb ha right_mem_uIcc).2
    rw [add_sub_cancel] at hab
    have := h₁.add (t := d - b) (by rw [hab]; exact h₂)
    rwa [sub_add_sub_cancel'] at this

/-! ### Reversing the direction -/

omit [HasGroupoid M (translationGroupoid E)] [T2Space M] in
/-- The trajectories of the parallel vector field of `-w` are those of `w` run backwards: the
domain. -/
theorem mem_flowDomain_parallelVectorField_neg_iff :
    (t, x) ∈ flowDomain (parallelVectorField (-w) : (x : M) → TangentSpace 𝓘(ℝ, E) x) ↔
      (-t, x) ∈ flowDomain (parallelVectorField w : (x : M) → TangentSpace 𝓘(ℝ, E) x) := by
  rw [parallelVectorField_neg, mem_flowDomain_neg_iff]

/-- The trajectories of the parallel vector field of `-w` are those of `w` run backwards: the
flow. -/
theorem flowOf_parallelVectorField_neg (w : E) (t : ℝ) (x : M) :
    flowOf (parallelVectorField (-w)) t x = flowOf (parallelVectorField w) (-t) x := by
  rw [parallelVectorField_neg, flowOf_neg (contMDiff_parallelVectorField M w 1)]

end Flow

/-! ### Quotients by translations -/

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {Γ : Type*} [AddGroup Γ] [AddAction Γ E] [ContinuousConstVAdd Γ E]
  [ProperlyDiscontinuousVAdd Γ E] [IsCancelVAdd Γ E]

/-- On the orbit space of a free, properly discontinuous action by translations, such as that of a
lattice, the images of the straight lines of velocity `w` are integral curves of the parallel vector
field of `w`. -/
theorem isMIntegralCurve_parallelVectorField_quotientMk
    (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x) (z w : E) :
    IsMIntegralCurve (fun t : ℝ ↦ (Quotient.mk _ (z + t • w) : AddAction.orbitRel.Quotient Γ E))
      (parallelVectorField w : (x : AddAction.orbitRel.Quotient Γ E) → TangentSpace 𝓘(ℝ, E) x) := by
  have := hasGroupoid_translationGroupoid_quotient Γ h
  have hf := isLocalHomeomorph_quotientMk_of_properlyDiscontinuousVAdd (G := Γ) (E := E)
  refine isMIntegralCurve_iff_isMIntegralCurveAt.2 fun t ↦ ?_
  -- Near `t` the curve is a straight line in the local inverse of the projection at `z + t • w`.
  have hmem : ∀ᶠ r : ℝ in 𝓝 t, z + r • w ∈ (hf.localInverseAt (z + t • w)).target :=
    (show ContinuousAt (fun r : ℝ ↦ z + r • w) t by fun_prop).eventually
      ((hf.localInverseAt _).open_target.mem_nhds hf.self_mem_localInverseAt_target)
  have hcurve := isMIntegralCurveOn_symm_add_smul_parallelVectorField (w := w)
    (localInverseAt_mem_maximalAtlas_translationGroupoid h hf (z + t • w))
    (s := {r | z + r • w ∈ (hf.localInverseAt (z + t • w)).target}) fun _ hr ↦ hr
  simp only [hf.localInverseAt_symm] at hcurve
  exact hcurve.isMIntegralCurveAt hmem

/-- **The flow on a quotient by translations.** On the orbit space of a free, properly discontinuous
action by translations, such as that of a lattice, the flow of the parallel vector field of `w`
moves the class of `z` to the class of `z + t • w`. -/
theorem flowOf_parallelVectorField_quotientMk
    (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x) (w : E) (t : ℝ) (z : E) :
    flowOf (parallelVectorField w) t (Quotient.mk _ z : AddAction.orbitRel.Quotient Γ E) =
      Quotient.mk _ (z + t • w) := by
  have := hasGroupoid_translationGroupoid_quotient Γ h
  simpa using (isMIntegralCurve_parallelVectorField_quotientMk h z w).flowOf_eq
    (fun _ ↦ contMDiff_parallelVectorField _ w 1 _) t

end Quotient

end TauCeti
