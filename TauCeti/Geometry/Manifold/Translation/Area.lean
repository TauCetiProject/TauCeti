/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Geometry.Manifold.SMulGroupoid.Measure
public import TauCeti.Geometry.Manifold.Translation.Rotate
public import TauCeti.Geometry.Manifold.Translation.Surface
public import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.Radial.Plane

/-!
# The flat area of a translation surface

Translations of `ℂ` preserve Lebesgue measure, so the translation charts of a translation surface
`X` define a measure on the complement of the cone points. Extended by zero to the cone points it is
the *flat area* of `X`.

The condition on the charts does not see the cone points: adding atoms there gives other measures
that every translation chart carries to Lebesgue measure. So the uniqueness statement needs the
condition that the set of cone points is null.

## Main definitions

* `TauCeti.TranslationSurface.area`: the flat area, a measure on `X`.

## Main results

* `TauCeti.TranslationSurface.existsUnique_area`: the flat area is the unique finite measure that is
  zero on the set of cone points and that every translation chart carries to Lebesgue measure.
* `TauCeti.TranslationSurface.area_apply_of_subset`: the flat area of a subset of the source
  of a translation chart is the Lebesgue measure of its image.
* `TauCeti.TranslationSurface.area_restrict_source_of_isConeChart`: in a cone chart `φ` of
  multiplicity `k` the flat area is `|w| ^ (2 * (k - 1))` times Lebesgue measure in the coordinate
  `w = φ`.
* `TauCeti.TranslationSurface.area_setOf_norm_lt_of_isConeChart`: for a cone chart `φ` of
  multiplicity `k` onto the disc of radius `R` and `0 ≤ r ≤ R`, the part `|φ| < r` has area
  `π * r ^ (2 * k) / k`.
* `TauCeti.TranslationSurface.measurePreserving_area`: homeomorphisms that respect the cone points
  and are translations in the translation charts preserve the flat area.
* `TauCeti.TranslationSurface.area_ofMarkedPoints`: marked points do not change the flat area.
* `TauCeti.TranslationSurface.area_rotate`: multiplying the charts by a unit complex number does not
  change the flat area.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the invariant area of the
  directional flows).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]

namespace TranslationSurface

variable (T : TranslationSurface X)

/-! ### The flat area -/

variable [MeasurableSpace X] [BorelSpace X]

private theorem measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : ↥T.conePointsᶜ → X) :=
  T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal.measurableEmbedding

/-- The *flat area* of a translation surface: Lebesgue measure in the translation charts, and zero
on the set of cone points. -/
noncomputable def area : Measure X :=
  (smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ) ↥T.conePointsᶜ).map Subtype.val

/-- The flat area is the image of the measure of the translation manifold formed by the points that
are not cone points. -/
theorem area_def : T.area =
    (smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ) ↥T.conePointsᶜ).map
      Subtype.val := (rfl)

/-- The set of cone points has area zero. -/
@[simp]
theorem area_conePoints : T.area T.conePoints = 0 := by
  rw [area_def, T.measurableEmbedding_val.map_apply]
  exact measure_mono_null (fun x hx ↦ x.property hx) measure_empty

/-- Points have area zero. -/
instance instNullSingletonClassArea : NullSingletonClass T.area where
  measure_singleton x := by
    rw [area_def, T.measurableEmbedding_val.map_apply]
    exact (subsingleton_singleton.preimage Subtype.val_injective).measure_zero _

/-- On the source of a translation chart the flat area is Lebesgue measure pulled back through the
chart. -/
theorem area_restrict_source {e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ}
    (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ) :
    T.area.restrict
        (e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source =
      (e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).comapMeasure
        volume := by
  rw [OpenPartialHomeomorph.comapMeasure_liftOpenEmbedding,
    ← smulGroupoidMeasure_restrict_source (Multiplicative ℂ) he, area_def,
    T.measurableEmbedding_val.restrict_map, OpenPartialHomeomorph.liftOpenEmbedding_source,
    preimage_image_eq _ Subtype.val_injective]

/-- **Every translation chart carries the flat area**, restricted to its source, to Lebesgue
measure, restricted to its target. -/
theorem map_restrict_area {e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ}
    (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ) :
    letI φ := e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
    (T.area.restrict φ.source).map φ = volume.restrict φ.target :=
  (OpenPartialHomeomorph.restrict_source_eq_comapMeasure_iff _).1 (T.area_restrict_source he)

/-- The flat area of a subset of the source of a translation chart is the Lebesgue measure of its
image. The set need not be measurable. -/
theorem area_apply_of_subset {e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ}
    (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ) {s : Set X}
    (hse : s ⊆
      (e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source) :
    T.area s =
      volume (e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal '' s) := by
  rw [← Measure.restrict_eq_self _ hse, T.area_restrict_source he,
    OpenPartialHomeomorph.comapMeasure_apply_of_subset _ _ hse]

variable {T} in
/-- **Uniqueness of the flat area**: a measure that is zero on the set of cone points and that the
preferred translation charts carry to Lebesgue measure is the flat area. -/
theorem eq_area {ν : Measure X} (h₀ : ν T.conePoints = 0)
    (h : ∀ q : ↥T.conePointsᶜ,
      letI φ := (chartAt ℂ q).liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
      (ν.restrict φ.source).map φ = volume.restrict φ.target) : ν = T.area := by
  have hι := T.measurableEmbedding_val
  have hν : (ν.comap Subtype.val).map (Subtype.val : ↥T.conePointsᶜ → X) = ν := by
    rw [hι.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
    exact measure_eq_zero_iff_ae_notMem.1 h₀
  rw [area_def, ← hν]
  congr 1
  refine eq_smulGroupoidMeasure _ fun q ↦
    (chartAt ℂ q).restrict_source_eq_comapMeasure_iff.1 ?_
  have hq := (OpenPartialHomeomorph.restrict_source_eq_comapMeasure_iff _).2 (h q)
  rw [OpenPartialHomeomorph.comapMeasure_liftOpenEmbedding, ← hν, hι.restrict_map,
    OpenPartialHomeomorph.liftOpenEmbedding_source, preimage_image_eq _ Subtype.val_injective] at hq
  rw [← hι.comap_map ((ν.comap Subtype.val).restrict _), hq, hι.comap_map]

/-- The flat area is positive on nonempty open sets. -/
instance instIsOpenPosMeasureArea : T.area.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hxU, hx⟩ := T.dense_compl_conePoints.inter_open_nonempty U hU hne
    rw [area_def, T.measurableEmbedding_val.map_apply]
    exact (hU.preimage continuous_subtypeVal).measure_ne_zero _ ⟨⟨x, hx⟩, hxU⟩

/-! ### Cone charts -/

variable {T} in
/-- **The flat area in a cone chart.** In a cone chart `φ` of multiplicity `k` the flat area is
`|w| ^ (2 * (k - 1))` times Lebesgue measure in the coordinate `w = φ`: off the centre `w ^ k / k`
is a translation coordinate, with derivative `w ^ (k - 1)`. -/
theorem area_restrict_source_of_isConeChart {k : ℕ} {p : X}
    {φ : OpenPartialHomeomorph X ℂ} (hφ : IsConeChart T.conePoints k p φ) :
    T.area.restrict φ.source =
      φ.comapMeasure (volume.withDensity fun w ↦ ‖w‖ₑ ^ (2 * (k - 1))) := by
  have hk := hφ.multiplicity_ne_zero
  have := T.secondCountableTopology
  set ρ : Measure ℂ := volume.withDensity fun w ↦ ‖w‖ₑ ^ (2 * (k - 1)) with hρ
  have hp : φ.comapMeasure ρ {p} = 0 := by
    rw [φ.comapMeasure_apply_of_subset ρ (singleton_subset_iff.2 hφ.mem_source), image_singleton]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  rw [← φ.comapMeasure_restrict_source ρ,
    ← Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton p)),
    ← Measure.restrict_congr_set (sdiff_null_ae_eq_self hp)]
  refine restrict_eq_restrict_of_forall_nhds fun q ⟨hq, hqp⟩ ↦ ?_
  obtain ⟨e, he, hqe, hey⟩ := hφ.exists_mem_maximalAtlas
    ⟨q, fun h ↦ hqp (hφ.eq_center_of_mem q hq h)⟩ hq
  set χ := e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal with hχ
  have hχφ : ∀ y ∈ χ.source, y ∈ φ.source ∧ χ y = φ y ^ k / k := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hχ, OpenPartialHomeomorph.liftOpenEmbedding_apply]
    exact hey y hy
  refine ⟨χ.source, χ.open_source.mem_nhds ⟨_, hqe, rfl⟩, ?_⟩
  rw [T.area_restrict_source he, ← hχ, ← χ.comapMeasure_restrict_source]
  ext s hs
  have hsχ : MeasurableSet (s ∩ χ.source) := hs.inter χ.open_source.measurableSet
  have hsφ : s ∩ χ.source ⊆ φ.source := fun y hy ↦ (hχφ y hy.2).1
  have himage : χ '' (s ∩ χ.source) = (fun w : ℂ ↦ w ^ k / k) '' (φ '' (s ∩ χ.source)) := by
    rw [image_image]
    exact image_congr fun y hy ↦ (hχφ y hy.2).2
  have hinj : InjOn (fun w : ℂ ↦ w ^ k / k) (φ '' (s ∩ χ.source)) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
    rw [χ.injOn hy.2 hz.2 ((hχφ y hy.2).2.trans (hyz.trans (hχφ z hz.2).2.symm))]
  have hderiv (w : ℂ) : HasDerivAt (fun w : ℂ ↦ w ^ k / k) (w ^ (k - 1)) w := by
    simpa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk : (k : ℂ) ≠ 0)] using
      (hasDerivAt_pow k w).div_const (k : ℂ)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    χ.comapMeasure_apply_of_subset _ inter_subset_right,
    φ.comapMeasure_apply_of_subset _ hsφ, himage,
    volume_image_eq_lintegral_enorm_deriv_sq (fun w _ ↦ (hderiv w).differentiableAt)
      (φ.measurableSet_image_of_subset_source hsχ hsφ).nullMeasurableSet hinj, hρ,
    withDensity_apply']
  simp_rw [(hderiv _).deriv, eNorm_pow, ← pow_mul, mul_comm (k - 1) 2]

variable {T} in
/-- The flat area of a subset of the source of a cone chart. The set need not be measurable. -/
theorem area_apply_of_isConeChart {k : ℕ} {p : X} {φ : OpenPartialHomeomorph X ℂ}
    (hφ : IsConeChart T.conePoints k p φ) {s : Set X} (hsφ : s ⊆ φ.source) :
    T.area s = ∫⁻ w in φ '' s, ‖w‖ₑ ^ (2 * (k - 1)) := by
  rw [← Measure.restrict_eq_self _ hsφ, area_restrict_source_of_isConeChart hφ,
    φ.comapMeasure_apply_of_subset _ hsφ, withDensity_apply']

variable {T} in
/-- **The area of a disc about a cone point.** Let `φ` be a cone chart of multiplicity `k` whose
target is the disc of radius `R`. For `0 ≤ r ≤ R` the part of the source where `|φ| < r` has flat
area `π * r ^ (2 * k) / k`. The radius `r` is measured in the coordinate `φ`, not in the translation
coordinate `φ ^ k / k`. -/
theorem area_setOf_norm_lt_of_isConeChart {k : ℕ} {p : X} {φ : OpenPartialHomeomorph X ℂ}
    (hφ : IsConeChart T.conePoints k p φ) {r R : ℝ} (hR : φ.target = Metric.ball 0 R)
    (hr : 0 ≤ r) (hrR : r ≤ R) :
    T.area {x ∈ φ.source | ‖φ x‖ < r} = ENNReal.ofReal (Real.pi * r ^ (2 * k) / k) := by
  have hset : {x ∈ φ.source | ‖φ x‖ < r} = φ.source ∩ φ ⁻¹' Metric.ball 0 r := by
    ext x
    simp
  have himage : φ '' (φ.source ∩ φ ⁻¹' Metric.ball 0 r) = Metric.ball 0 r := by
    rw [image_inter_preimage, φ.image_source_eq_target, hR,
      inter_eq_right.2 (Metric.ball_subset_ball hrR)]
  rw [hset, area_apply_of_isConeChart hφ inter_subset_left, himage,
    Complex.setLIntegral_ball_enorm_pow _ hr]
  have hpow : 2 * (k - 1) + 2 = 2 * k := by have := hφ.multiplicity_ne_zero; lia
  have hcast : ((2 * (k - 1) : ℕ) : ℝ) + 2 = 2 * k := by exact_mod_cast hpow
  rw [hpow, hcast, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- The flat area of a translation surface is finite. -/
instance instIsFiniteMeasureArea : IsFiniteMeasure T.area := by
  have : IsLocallyFiniteMeasure T.area := ⟨fun x ↦ ?_⟩
  · infer_instance
  by_cases hx : x ∈ T.conePoints
  · obtain ⟨φ, hφ⟩ := T.exists_isConeChart ⟨x, hx⟩
    obtain ⟨R, hR, hball⟩ := hφ.exists_target_eq_ball
    have hsource : {y ∈ φ.source | ‖φ y‖ < R} = φ.source := by
      refine sep_eq_self_iff_mem_true.2 fun y hy ↦ ?_
      simpa [hball] using φ.map_source hy
    refine ⟨φ.source, φ.open_source.mem_nhds hφ.mem_source, ?_⟩
    rw [← hsource, area_setOf_norm_lt_of_isConeChart hφ hball hR.le le_rfl]
    exact ENNReal.ofReal_lt_top
  · have hemb := T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
    obtain ⟨u, hu, hfin⟩ := (smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ)
      ↥T.conePointsᶜ).finiteAt_nhds ⟨x, hx⟩
    refine ⟨Subtype.val '' u, hemb.map_nhds_eq ⟨x, hx⟩ ▸ image_mem_map hu, ?_⟩
    rwa [area_def, T.measurableEmbedding_val.map_apply, preimage_image_eq _ Subtype.val_injective]

/-- The total flat area is positive. -/
theorem area_univ_pos : 0 < T.area univ :=
  isOpen_univ.measure_pos _ univ_nonempty

/-- **The flat area of a translation surface**: there is a unique finite measure that is zero on the
set of cone points and that every translation chart carries to Lebesgue measure. -/
theorem existsUnique_area :
    ∃! ν : Measure X, IsFiniteMeasure ν ∧ ν T.conePoints = 0 ∧
      ∀ e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ,
        letI φ := e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
        (ν.restrict φ.source).map φ = volume.restrict φ.target :=
  ⟨T.area, ⟨inferInstance, T.area_conePoints, fun _ he ↦ T.map_restrict_area he⟩, fun _ hν ↦
    eq_area hν.2.1 fun q ↦ hν.2.2 _ ((translationGroupoid ℂ).chart_mem_maximalAtlas q)⟩

/-! ### Isomorphisms and marked points -/

/-- **Isomorphisms preserve the flat area.** Let `h : X ≃ₜ Y` map the cone points of a translation
surface onto those of another, and suppose that near each point that is not a cone point `h` is a
translation in the translation charts. Then `h` preserves the flat area. -/
theorem measurePreserving_area {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (T' : TranslationSurface Y) (h : X ≃ₜ Y)
    (hS : h '' T.conePoints = T'.conePoints)
    (hh :
      letI := T.chartedSpace
      letI := T'.chartedSpace
      ∀ x ∉ T.conePoints, ∃ c : ℂ,
        (fun y ↦ chartAt ℂ (h x) (h y)) =ᶠ[𝓝 x] fun y ↦ c + chartAt ℂ x y) :
    MeasurePreserving h T.area T'.area := by
  have hmem (x : X) : x ∈ T.conePointsᶜ ↔ h x ∈ T'.conePointsᶜ := by
    rw [← hS, mem_compl_iff, mem_compl_iff, h.injective.mem_set_image]
  let h₀ : ↥T.conePointsᶜ ≃ₜ ↥T'.conePointsᶜ := h.subtype hmem
  have hcoe (x : ↥T.conePointsᶜ) : (h₀ x : Y) = h x := h.subtype_apply_coe hmem x
  have key : MeasurePreserving h₀
      (smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ) ↥T.conePointsᶜ)
      (smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ) ↥T'.conePointsᶜ) := by
    refine measurePreserving_smulGroupoidMeasure _ h₀ fun x ↦ ?_
    obtain ⟨c, hc⟩ := hh x x.property
    refine ⟨.ofAdd c, ?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hc] with y hy
    rw [T.chartAt_of_notMem x.property, T'.chartAt_of_notMem ((hmem x).1 x.property),
      OpenPartialHomeomorph.liftOpenEmbedding_apply, ← hcoe y,
      OpenPartialHomeomorph.liftOpenEmbedding_apply] at hy
    rw [ofAdd_smul, vadd_eq_add]
    exact hy
  refine ⟨h.measurable, ?_⟩
  rw [area_def, area_def, Measure.map_map h.measurable measurable_subtypeVal, ← key.map_eq,
    Measure.map_map measurable_subtypeVal h₀.measurable,
    show Subtype.val ∘ h₀ = h ∘ Subtype.val from funext hcoe]

/-- **Marked points do not change the flat area**: on a space `X` with a translation atlas, the flat
area of `ofMarkedPoints S hS` is the measure of the translation manifold `X`. -/
theorem area_ofMarkedPoints [SecondCountableTopology X] [ChartedSpace ℂ X]
    [HasGroupoid X (translationGroupoid ℂ)] (S : Set X) (hS : S.Finite) :
    (ofMarkedPoints S hS).area =
      smulGroupoidMeasure (Multiplicative ℂ) (volume : Measure ℂ) X := by
  refine (eq_area ?_ fun q ↦ map_restrict_smulGroupoidMeasure (Multiplicative ℂ) ?_).symm
  · rw [conePoints_ofMarkedPoints]
    exact hS.measure_zero _
  · exact atlas_ofMarkedPoints_subset_maximalAtlas S hS
      ((ofMarkedPoints S hS).mem_atlas_iff.2 (.inl ⟨_, chart_mem_atlas ℂ q, rfl⟩))

/-- **Rotating a translation surface does not change the flat area.** -/
@[simp]
theorem area_rotate (η : Circle) : (T.rotate η).area = T.area := by
  refine (eq_area (by simp) fun q ↦ ?_).symm
  set χ := (chartAt ℂ (T.complConePointsRotate η q)).liftOpenEmbedding
    T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal with hχ
  set χ' := (chartAt ℂ q).liftOpenEmbedding
    (T.rotate η).isOpen_compl_conePoints.isOpenEmbedding_subtypeVal with hχ'
  -- The charts `χ'` of the rotated surface and `χ` of the surface have the same source, and there
  -- `χ'` is `χ` followed by the rotation.
  have hsource : χ'.source = χ.source := by
    ext x
    simp [hχ, hχ', chartAt_rotate]
  have htarget : χ'.target = (rotation η).symm ⁻¹' χ.target := by
    simp [hχ, hχ', chartAt_rotate]
  have heq : EqOn χ' (rotation η ∘ χ) χ'.source := by
    rintro _ ⟨y, -, rfl⟩
    have hy := (chartAt ℂ (T.complConePointsRotate η q)).liftOpenEmbedding_apply
      T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal (x := T.complConePointsRotate η y)
    rw [complConePointsRotate_apply T η y] at hy
    rw [hχ', OpenPartialHomeomorph.liftOpenEmbedding_apply, chartAt_rotate_apply,
      Function.comp_apply, hχ, hy, rotation_apply, complConePointsRotate_apply]
  have hpre : rotation η ⁻¹' χ'.target = χ.target := by
    rw [htarget, ← preimage_comp]
    simp
  have hR := (rotation η).measurePreserving.restrict_preimage χ'.open_target.measurableSet
  rw [Measure.map_congr ((ae_restrict_mem χ'.open_source.measurableSet).mono fun _ hx ↦ heq hx),
    hsource, ← AEMeasurable.map_map_of_aemeasurable (rotation η).continuous.aemeasurable
      (χ.continuousOn.aemeasurable χ.open_source.measurableSet),
    T.map_restrict_area ((translationGroupoid ℂ).chart_mem_maximalAtlas _), ← hR.map_eq, hpre]

end TranslationSurface

end TauCeti
