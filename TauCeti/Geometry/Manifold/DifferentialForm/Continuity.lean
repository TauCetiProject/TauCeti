/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Coordinate continuity of regular differential forms

The coordinate expression of a differential form is the fiber coordinate of its section in the
preferred alternating tangent-bundle trivialization. Its base set is exactly the chart source
(`TauCeti.trivializationAt_differentialForm_baseSet`). Consequently even `C⁰` section regularity
implies coordinate continuity on the extended chart target, including boundary and corner points,
and hence boundedness of the coordinate expression on a ball around the chart centre
(`TauCeti.IsSmoothForm.exists_ball_norm_inChartAt_le`).
The zero set of a regular form is closed, as can be checked in local bundle trivializations. A
`C⁰` form evaluated on tangent vectors that converge in the tangent bundle converges to the value
on the limit vectors (`TauCeti.IsSmoothForm.tendsto_apply`), as can likewise be read off in the
trivialization at the limit point. More generally, converging alternating forms on the tangent
spaces evaluate continuously on converging tangent vectors
(`TauCeti.tendsto_continuousAlternatingMap_tangentSpace_apply`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

/-- The preferred trivialization of the bundle of alternating forms with fixed coefficients
is defined on exactly the source of the preferred chart. -/
theorem trivializationAt_differentialForm_baseSet
    {𝕜 E H M F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] (x : M) :
    (trivializationAt (E [⋀^ι]→L[𝕜] F)
      (fun z : M ↦ TangentSpace I z [⋀^ι]→L[𝕜] Trivial M F z) x).baseSet =
        (chartAt H x).source := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    TangentBundle.trivializationAt_baseSet]
  simp

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- On an extended chart target, the form's coordinate expression is exactly its section's
fiber coordinate in the preferred alternating-bundle trivialization. -/
theorem RoughForm.inChartAt_eq_trivializationAt (φ : RoughForm I M F k) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    φ.inChartAt α z =
      (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
          ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, (extChartAt I α).right_inv hz]
  ext v
  rw [RoughForm.inChartAt_apply]
  rfl

/-- Within the model range near the image of the chart centre, the section's fiber coordinate in
the preferred alternating-bundle trivialization is the form's coordinate expression. -/
theorem RoughForm.trivializationAt_snd_eventuallyEq_inChartAt (φ : RoughForm I M F k) (α : M) :
    (fun z ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
        ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2) =ᶠ[
          𝓝[range I] (extChartAt I α α)] φ.inChartAt α := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) α] with z hz
  exact (φ.inChartAt_eq_trivializationAt α hz).symm

/-- Every regular fixed-coefficient form, including a `C⁰` form, has continuous coordinate
coefficients on each preferred extended chart target. -/
theorem IsSmoothForm.continuousOn_inChartAt {n : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) (α : M) :
    ContinuousOn (φ.inChartAt α) (extChartAt I α).target := by
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
  have hmap : MapsTo (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x))
      (extChartAt I α).source e.source := by
    intro x hx
    apply e.mem_source.2
    simpa only [e, trivializationAt_differentialForm_baseSet, extChartAt_source] using hx
  have hc : ContinuousOn (fun x ↦ (e ⟨x, φ x⟩).2) (extChartAt I α).source :=
    (e.continuousOn.comp hφ.contMDiff.continuous.continuousOn hmap).snd
  apply (hc.comp (continuousOn_extChartAt_symm α) (extChartAt I α).mapsTo_symm).congr
  intro z hz
  exact φ.inChartAt_eq_trivializationAt α hz

/-- On a boundaryless manifold, the coordinate expression of a regular differential form,
including a continuous one, in the preferred chart at `α` is bounded on some ball around the image
of `α` contained in the chart target. -/
theorem IsSmoothForm.exists_ball_norm_inChartAt_le [I.Boundaryless] {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (α : M) :
    ∃ r > 0, ∃ B, 0 ≤ B ∧ Metric.ball (extChartAt I α α) r ⊆ (extChartAt I α).target ∧
      ∀ z ∈ Metric.ball (extChartAt I α α) r, ‖φ.inChartAt α z‖ ≤ B := by
  obtain ⟨r₁, hr₁, hψ⟩ := Metric.continuousAt_iff.1
    ((hφ.continuousOn_inChartAt α).continuousAt (extChartAt_target_mem_nhds α)) 1 one_pos
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target α)
    (extChartAt I α α) (mem_extChartAt_target α)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ‖φ.inChartAt α (extChartAt I α α)‖ + 1, by positivity,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball, fun z hz ↦ ?_⟩
  have h := hψ (lt_of_lt_of_le hz (min_le_left _ _))
  rw [dist_eq_norm] at h
  linarith [norm_le_insert' (φ.inChartAt α z) (φ.inChartAt α (extChartAt I α α))]

/-- The zero set of a regular differential form is closed, including for a continuous form.
Neither closedness of the form nor a Hausdorff base is needed. -/
theorem IsSmoothForm.isClosed_zeroSet {n : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I n φ) : IsClosed {x | φ x = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun y ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] F) x
  have hmap : MapsTo (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y))
      e.baseSet e.source := fun y hy ↦ e.mem_source.2 hy
  have hc : ContinuousOn (fun y ↦ (e ⟨y, φ y⟩).2) e.baseSet :=
    (e.continuousOn.comp hφ.contMDiff.continuous.continuousOn hmap).snd
  have heq (y : M) (hy : y ∈ e.baseSet) : (e ⟨y, φ y⟩).2 = 0 ↔ φ y = 0 := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hy]
    exact (e.continuousLinearEquivAt ℝ y hy).map_eq_zero_iff
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hxne : (e ⟨x, φ x⟩).2 ≠ 0 := mt (heq x hxbase).1 hx
  have hnear := (hc.continuousAt (e.open_baseSet.mem_nhds hxbase)).preimage_mem_nhds
    (isOpen_compl_singleton.mem_nhds hxne)
  filter_upwards [hnear, e.open_baseSet.mem_nhds hxbase] with y hy hybase
  exact mt (heq y hybase).2 hy

open Filter in
/-- **Evaluating converging forms along converging tangent vectors.** Let `ω i` be alternating
forms on the tangent spaces at the points `x i`, tending to `ω₀` at `x₀` in the bundle of
alternating forms, and for each `j` let the tangent vectors `v i j ∈ T_(x i) M` tend to `v₀ j` in
the tangent bundle. Then `ω i (v i)` tends to `ω₀ v₀`. -/
theorem tendsto_continuousAlternatingMap_tangentSpace_apply {ι : Type*} {l : Filter ι} {x : ι → M}
    {x₀ : M} {ω : (i : ι) → TangentSpace I (x i) [⋀^Fin k]→L[ℝ] Trivial M F (x i)}
    {ω₀ : TangentSpace I x₀ [⋀^Fin k]→L[ℝ] Trivial M F x₀}
    {v : (i : ι) → Fin k → TangentSpace I (x i)} {v₀ : Fin k → TangentSpace I x₀}
    (hω : Tendsto (fun i ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) (x i) (ω i)) l
      (𝓝 (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x₀ ω₀)))
    (hv : ∀ j, Tendsto (fun i ↦ (⟨x i, v i j⟩ : TangentBundle I M)) l (𝓝 ⟨x₀, v₀ j⟩)) :
    Tendsto (fun i ↦ (ω i (v i) : F)) l (𝓝 (ω₀ v₀ : F)) := by
  set T := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  -- The coordinate expression `A y η` of a form `η` at `y` in the trivialization at `x₀`.
  let A : (y : M) → (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) → E [⋀^Fin k]→L[ℝ] F :=
    fun y η ↦ ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y η
  -- It is continuous on the bundle of alternating forms at the fibre over `x₀`.
  have hid := (continuousAt_continuousAlternatingMap_bundle (𝕜 := ℝ) (ι := Fin k) (F₁ := E)
    (E₁ := fun y : M ↦ TangentSpace I y) (F₂ := F) (E₂ := Trivial M F)
    (x₀ := TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x₀ ω₀) id).1 continuousAt_id
  have hx : Tendsto x l (𝓝 x₀) := hid.1.tendsto.comp hω
  -- Elaborating this composite against the type of `hA` directly times out.
  have hA' := hid.2.tendsto.comp hω
  have hA : Tendsto (fun i ↦ A (x i) (ω i)) l (𝓝 (A x₀ ω₀)) := hA'
  -- On the base set, `η` acts on vectors as `A y η` acts on their coordinates.
  have hφA (y : M) (hy : y ∈ T.baseSet) (η : TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
      (w : Fin k → TangentSpace I y) :
      η w = A y η fun j ↦ T.continuousLinearMapAt ℝ y (w j) := by
    simp only [A, ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    funext j
    exact (T.symmL_continuousLinearMapAt hy (w j)).symm
  have hcoord : Tendsto (fun i j ↦ T.continuousLinearMapAt ℝ (x i) (v i j)) l
      (𝓝 fun j ↦ T.continuousLinearMapAt ℝ x₀ (v₀ j)) :=
    tendsto_pi_nhds.2 fun j ↦ ((T.tendsto_mk_nhds_mk_iff ℝ hx₀).1 (hv j)).2
  rw [hφA x₀ hx₀]
  refine ((continuous_eval.tendsto _).comp (hA.prodMk_nhds hcoord)).congr'
    ((hx.eventually_mem (T.open_baseSet.mem_nhds hx₀)).mono fun i hi ↦
      (hφA (x i) hi (ω i) (v i)).symm)

open Filter in
/-- **Evaluating a continuous form along converging tangent vectors.** If the base points `x i`
tend to `x₀` and, for each `j`, the tangent vectors `v i j ∈ T_(x i) M` tend to `v₀ j` in the
tangent bundle, then `φ (x i) (v i)` tends to `φ x₀ v₀` for every `C⁰` form `φ`. -/
theorem IsSmoothForm.tendsto_apply {φ : RoughForm I M F k} (hφ : IsSmoothForm I 0 φ) {ι : Type*}
    {l : Filter ι} {x : ι → M} {x₀ : M} {v : (i : ι) → Fin k → TangentSpace I (x i)}
    {v₀ : Fin k → TangentSpace I x₀} (hx : Tendsto x l (𝓝 x₀))
    (hv : ∀ j, Tendsto (fun i ↦ (⟨x i, v i j⟩ : TangentBundle I M)) l (𝓝 ⟨x₀, v₀ j⟩)) :
    Tendsto (fun i ↦ φ (x i) (v i)) l (𝓝 (φ x₀ v₀)) :=
  tendsto_continuousAlternatingMap_tangentSpace_apply
    ((hφ.contMDiff.continuous.tendsto x₀).comp hx) hv

/-- **Evaluating a continuous form on continuous families of tangent vectors.** If `f` is continuous
and, for each `j`, the tangent vectors `v y j ∈ T_(f y) M` depend continuously on `y` in the tangent
bundle, then `y ↦ φ (f y) (v y)` is continuous for every `C⁰` form `φ`. -/
theorem IsSmoothForm.continuous_apply {φ : RoughForm I M F k} (hφ : IsSmoothForm I 0 φ)
    {Y : Type*} [TopologicalSpace Y] {f : Y → M} {v : (y : Y) → Fin k → TangentSpace I (f y)}
    (hf : Continuous f) (hv : ∀ j, Continuous fun y ↦ (⟨f y, v y j⟩ : TangentBundle I M)) :
    Continuous fun y ↦ φ (f y) (v y) :=
  continuous_iff_continuousAt.2 fun y ↦
    hφ.tendsto_apply (hf.tendsto y) fun j ↦ (hv j).tendsto y

end TauCeti
