/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Translation.Area
public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Glue

/-!
# The directional flows preserve the flat area

Let `X` be a translation surface and `θ` a direction. A leaf of direction `θ` is, in translation
charts, a countable union of segments, so it has area zero. The singular leaves are countably many,
so their union has area zero, and almost every point of `X` moves under the directional flow of
direction `θ`. At each time the flow is locally a translation in the translation charts, so it
preserves the flat area.

## Main results

* `TauCeti.TranslationSurface.area_leaf`: leaves have area zero.
* `TauCeti.TranslationSurface.area_singularLeaves`: the union of the singular leaves has area zero.
* `TauCeti.TranslationSurface.measurePreserving_directionalFlow`: the directional flow preserves the
  flat area.
* `TauCeti.TranslationSurface.vaddInvariantMeasure_directionalAddAction`: the same for the action
  of `ℝ` given by the directional flow.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the invariant area of the
  directional flows).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

namespace TranslationSurface

variable (T : TranslationSurface X) (θ : Circle)

/-! ### Leaves are null -/

/-- A real line in the complex plane has area zero. -/
private theorem volume_range_add_mul (z w : ℂ) : volume (range fun r : ℝ ↦ z + r * w) = 0 := by
  have hle : range (fun r : ℝ ↦ z + r * w) ⊆ (AffineSubspace.mk' z (ℝ ∙ w) : Set ℂ) := by
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
      Submodule.mem_span_singleton]
    exact ⟨r, Complex.real_smul⟩
  refine measure_mono_null hle (Measure.addHaar_affineSubspace volume _ fun h ↦ ?_)
  have h₁ := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h₁
  have h₂ := finrank_span_le_card (R := ℝ) ({w} : Set ℂ)
  rw [h₁, finrank_top, Complex.finrank_real_complex] at h₂
  simp at h₂

/-- **Leaves have area zero.** -/
@[simp]
theorem area_leaf (x : ↥T.conePointsᶜ) : T.area (T.leaf θ x) = 0 := by
  have hv := T.contMDiff_directionField θ 1
  set D : Set ℝ := {t | (t, x) ∈ flowDomain (T.directionField θ)}
  have hD : IsOpen D := isOpen_setOf_mem_flowDomain hv continuous_id continuous_const
  set f : ℝ → X := fun t ↦ (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ)
  -- Near each time the trajectory is a segment in a translation chart.
  have key : ∀ t ∈ D, ∃ J ∈ 𝓝 t, T.area (f '' J) = 0 := fun t ht ↦ by
    set z := flowOf (T.directionField θ) t x
    have he := (translationGroupoid ℂ).chart_mem_maximalAtlas z
    have hγ := isMIntegralCurveOn_flowOf hv x
    have hcont : ContinuousAt (fun s ↦ flowOf (T.directionField θ) s x) t :=
      (isMIntegralCurveAt_flowOf hv ht).continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hD.eventually_mem ht).and
        (hcont.eventually (chart_source_mem_nhds ℂ z)))
    refine ⟨_, Metric.ball_mem_nhds t hε, ?_⟩
    have hsource : f '' Metric.ball t ε ⊆ ((chartAt ℂ z).liftOpenEmbedding
        T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, (hball s hs).2, rfl⟩
    rw [T.area_apply_of_subset he hsource]
    refine measure_mono_null ?_ (volume_range_add_mul (chartAt ℂ z z) (θ : ℂ))
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s - t, ?_⟩
    rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
    beta_reduce
    rw [← Complex.real_smul]
    exact ((hγ.mono fun s hs ↦ (hball s hs).1).apply_eq_add_of_mem_maximalAtlas
      (convex_ball t ε).isPreconnected he (fun s hs ↦ (hball s hs).2) (Metric.mem_ball_self hε)
      hs).symm
  choose! J hJ hnull using key
  obtain ⟨C, hC, hCD, hcover⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_nhds_subcover J hJ
  refine measure_mono_null (t := ⋃ t ∈ C, f '' J t) ?_
    ((measure_biUnion_null_iff hC).2 fun t ht ↦ hnull t (hCD t ht))
  rw [← image_iUnion₂]
  intro y hy
  obtain ⟨t, ht, rfl⟩ := mem_leaf_iff.1 hy
  exact mem_image_of_mem f (hcover ht)

/-- **The singular leaves have area zero.** -/
@[simp]
theorem area_singularLeaves : T.area (T.singularLeaves θ) = 0 := by
  obtain ⟨C, hC, h⟩ := T.exists_countable_singularLeaves_eq θ
  rw [h]
  exact measure_union_null T.area_conePoints
    ((measure_biUnion_null_iff hC).2 fun x _ ↦ T.area_leaf θ x)

/-- Almost every point lies on no singular leaf. -/
theorem ae_notMem_singularLeaves : ∀ᵐ x ∂T.area, x ∉ T.singularLeaves θ :=
  measure_eq_zero_iff_ae_notMem.1 (T.area_singularLeaves θ)

/-! ### Invariance of the flat area -/

/-- Near a point that lies on no singular leaf, the directional flow preserves the area of the sets
of points that lie on no singular leaf. -/
private theorem exists_nhds_area_image_directionalFlow (t : ℝ) {x : X}
    (hx : x ∉ T.singularLeaves θ) :
    ∃ U ∈ 𝓝 x, ∀ u ⊆ (T.singularLeaves θ)ᶜ, u ⊆ U →
      T.area (T.directionalFlow θ t '' u) = T.area u := by
  obtain ⟨c, hc⟩ := exists_eventually_apply_directionalFlow_eq_add hx t
  have hx' : T.directionalFlow θ t x ∉ T.singularLeaves θ := by simpa using hx
  rw [T.chartAt_of_notMem (mem_compl_conePoints_of_notMem_singularLeaves hx),
    T.chartAt_of_notMem (mem_compl_conePoints_of_notMem_singularLeaves hx')] at hc
  set e := chartAt ℂ (⟨x, mem_compl_conePoints_of_notMem_singularLeaves hx⟩ : ↥T.conePointsᶜ)
  set e' := chartAt ℂ (⟨T.directionalFlow θ t x,
    mem_compl_conePoints_of_notMem_singularLeaves hx'⟩ : ↥T.conePointsᶜ)
  set χ := e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
  set χ' := e'.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
  have hsource : ∀ᶠ y in 𝓝 x, y ∈ χ.source :=
    χ.open_source.mem_nhds ⟨_, mem_chart_source ℂ _, rfl⟩
  have hcont : ContinuousOn (T.directionalFlow θ t) (T.singularLeaves θ)ᶜ :=
    (T.continuousOn_directionalFlow θ).comp (f := fun y ↦ (t, y)) (by fun_prop)
      fun y hy ↦ ⟨mem_univ t, hy⟩
  have hsource' : ∀ᶠ y in 𝓝 x, y ∈ (T.singularLeaves θ)ᶜ → T.directionalFlow θ t y ∈ χ'.source :=
    eventually_nhdsWithin_iff.1 <| (hcont x hx).eventually
      (χ'.open_source.mem_nhds ⟨_, mem_chart_source ℂ _, rfl⟩)
  refine ⟨_, hc.and (hsource.and hsource'), fun u hu huU ↦ ?_⟩
  rw [T.area_apply_of_subset ((translationGroupoid ℂ).chart_mem_maximalAtlas _)
      (image_subset_iff.2 fun y hy ↦ (huU hy).2.2 (hu hy)),
    T.area_apply_of_subset ((translationGroupoid ℂ).chart_mem_maximalAtlas _)
      (fun y hy ↦ (huU hy).2.1), image_image,
    image_congr fun y hy ↦ (huU hy).1 (hu hy), ← image_image (c + ·),
    ← measure_preimage_add volume c,
    preimage_image_eq _ (add_right_injective c)]

/-- The directional flow preserves the area of Borel sets. -/
private theorem area_image_directionalFlow (t : ℝ) {s : Set X} (hs : MeasurableSet s) :
    T.area (T.directionalFlow θ t '' s) = T.area s := by
  have := T.secondCountableTopology
  have hS := T.measurableSet_singularLeaves θ
  have hfix : T.directionalFlow θ t '' T.singularLeaves θ = T.singularLeaves θ :=
    (image_congr fun y hy ↦ directionalFlow_of_mem_singularLeaves hy t).trans (image_id' _)
  have hreg : T.area (T.directionalFlow θ t '' (s \ T.singularLeaves θ)) =
      T.area (s \ T.singularLeaves θ) := by
    let F : X ≃ᵐ X := ⟨T.directionalFlow θ t, T.measurable_directionalFlow θ t, by
      simpa only [directionalFlow_neg, Equiv.Perm.inv_def] using
        T.measurable_directionalFlow θ (-t)⟩
    choose! U hU h using fun x hx ↦ T.exists_nhds_area_image_directionalFlow θ t (x := x) hx
    exact measure_image_eq_of_locally_eq (hs.diff hS)
      (F.measurableEmbedding.comp (.subtypeVal (hs.diff hS)))
      (fun x hx ↦ hU x hx.2) fun x hx u _ hus huU ↦ h x hx.2 u (fun y hy ↦ (hus hy).2) huU
  rwa [image_sdiff (T.directionalFlow θ t).injective, hfix,
    measure_sdiff_null (T.area_singularLeaves θ), measure_sdiff_null (T.area_singularLeaves θ)]
    at hreg

/-- **The directional flow preserves the flat area.** -/
theorem measurePreserving_directionalFlow (t : ℝ) :
    MeasurePreserving (T.directionalFlow θ t) T.area T.area := by
  refine ⟨T.measurable_directionalFlow θ t, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (T.measurable_directionalFlow θ t) hs,
    ← T.area_image_directionalFlow θ (-t) hs, directionalFlow_neg, ← Equiv.image_symm_eq_preimage]
  rfl

/-- **The action of `ℝ` by the directional flow preserves the flat area.** -/
theorem vaddInvariantMeasure_directionalAddAction :
    letI := T.directionalAddAction θ
    VAddInvariantMeasure ℝ X T.area :=
  letI := T.directionalAddAction θ
  ⟨fun t s hs ↦ by
    simpa only [directionalAddAction_vadd] using
      (T.measurePreserving_directionalFlow θ t).measure_preimage hs.nullMeasurableSet⟩

end TranslationSurface

end TauCeti
