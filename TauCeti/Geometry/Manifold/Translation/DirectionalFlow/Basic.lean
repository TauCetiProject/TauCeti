/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.Leaves

/-!
# The directional flows of a translation surface

Let `X` be a translation surface and `θ` a direction, that is, a unit complex number. The
*directional flow* `φ_θ` moves each point that lies on no singular leaf along its leaf with unit
speed: in translation charts it is `z ↦ z + t * θ`. The trajectories of these points are defined for
all times. The points of the singular leaves, that is, the cone points and the points whose
trajectory runs into a cone point in finite time, are fixed by convention
(`TauCeti.TranslationSurface.directionalFlow_of_mem_singularLeaves`). With this convention `φ_θ` is
an action of `ℝ` on `X`, and it is jointly measurable in time and position.

A surface has one directional flow for each direction, so the action of `ℝ` is not an instance; it
is the definition `TauCeti.TranslationSurface.directionalAddAction`.

## Main definitions

* `TauCeti.TranslationSurface.directionalFlow`: the time-`t` map of the directional flow, a
  bijection of `X`.
* `TauCeti.TranslationSurface.directionalAddAction`: the directional flow as an action of `ℝ`.

## Main results

* `TauCeti.TranslationSurface.directionalFlow_zero`,
  `TauCeti.TranslationSurface.directionalFlow_add`: the group law.
* `TauCeti.TranslationSurface.apply_directionalFlow_eq_add`: in translation charts the directional
  flow is `z ↦ z + t * θ`.
* `TauCeti.TranslationSurface.exists_eventually_apply_directionalFlow_eq_add`: at each time the
  flow is locally a translation.
* `IsMIntegralCurve.directionalFlow_eq`: a straight line of direction `θ` that is defined for all
  times is a trajectory of the directional flow.
* `TauCeti.TranslationSurface.directionalFlow_neg_direction`: the flow in the direction `-θ` is the
  flow in the direction `θ` run backwards.
* `TauCeti.TranslationSurface.continuousOn_directionalFlow`: the flow is jointly continuous off the
  singular leaves.
* `TauCeti.TranslationSurface.measurableVAdd₂_directionalAddAction`: the flow is jointly measurable.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the directional flows of a
  translation surface).
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]

namespace TranslationSurface

variable (T : TranslationSurface X) (θ : Circle)

/-! ### The flow -/

open scoped Classical in
/-- The map underlying the directional flow at time `t`. -/
private def flowMap (t : ℝ) (x : X) : X :=
  if hx : x ∈ T.singularLeaves θ then x
  else (flowOf (T.directionField θ) t ⟨x, mem_compl_conePoints_of_notMem_singularLeaves hx⟩ :
    ↥T.conePointsᶜ)

variable {T θ}

private theorem flowMap_of_mem {x : X} (hx : x ∈ T.singularLeaves θ) (t : ℝ) :
    T.flowMap θ t x = x :=
  dite_eq_left hx

private theorem flowMap_coe {x : ↥T.conePointsᶜ} (hx : (x : X) ∉ T.singularLeaves θ) (t : ℝ) :
    T.flowMap θ t x = (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) :=
  dite_eq_right hx

private theorem flowMap_zero (x : X) : T.flowMap θ 0 x = x := by
  by_cases hx : x ∈ T.singularLeaves θ
  · exact flowMap_of_mem hx 0
  · lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
    rw [flowMap_coe hx, flowOf_zero]

private theorem flowMap_add (s t : ℝ) (x : X) :
    T.flowMap θ (s + t) x = T.flowMap θ s (T.flowMap θ t x) := by
  by_cases hx : x ∈ T.singularLeaves θ
  · simp only [flowMap_of_mem hx]
  · lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
    have ht := mem_flowDomain_of_notMem_singularLeaves hx t
    have hx' := mt (flowOf_mem_singularLeaves_iff ht).1 hx
    rw [flowMap_coe hx, flowMap_coe hx, flowMap_coe hx',
      (flowOf_add (T.contMDiff_directionField θ 1) ht
        (mem_flowDomain_of_notMem_singularLeaves hx' s)).2, add_comm]

variable (T θ)

/-- **The directional flow** of a translation surface in the direction `θ`, at time `t`, as a
bijection of the surface. A point that lies on no singular leaf moves along its leaf with unit speed
for the time `t`, and the points of the singular leaves are fixed. -/
def directionalFlow (t : ℝ) : Equiv.Perm X where
  toFun := T.flowMap θ t
  invFun := T.flowMap θ (-t)
  left_inv x := by rw [← flowMap_add, neg_add_cancel, flowMap_zero]
  right_inv x := by rw [← flowMap_add, add_neg_cancel, flowMap_zero]

variable {T θ}

/-- The directional flow fixes the points of the singular leaves, by convention. -/
theorem directionalFlow_of_mem_singularLeaves {x : X} (hx : x ∈ T.singularLeaves θ) (t : ℝ) :
    T.directionalFlow θ t x = x :=
  flowMap_of_mem hx t

/-- The directional flow fixes the cone points. -/
theorem directionalFlow_of_mem_conePoints {x : X} (hx : x ∈ T.conePoints) (t : ℝ) :
    T.directionalFlow θ t x = x :=
  directionalFlow_of_mem_singularLeaves (T.conePoints_subset_singularLeaves θ hx) t

/-- Off the singular leaves the directional flow is the flow of the unit vector field of direction
`θ` on the complement of the cone points. -/
theorem directionalFlow_coe {x : ↥T.conePointsᶜ} (hx : (x : X) ∉ T.singularLeaves θ) (t : ℝ) :
    T.directionalFlow θ t x = (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) :=
  flowMap_coe hx t

variable (T θ) in
/-- The directional flow at time `0` is the identity. -/
@[simp]
theorem directionalFlow_zero : T.directionalFlow θ 0 = 1 :=
  Equiv.ext flowMap_zero

variable (T θ) in
/-- **The group law of the directional flow.** -/
theorem directionalFlow_add (s t : ℝ) :
    T.directionalFlow θ (s + t) = T.directionalFlow θ s * T.directionalFlow θ t :=
  Equiv.ext (flowMap_add s t)

variable (T θ) in
/-- The directional flow at time `-t` is the inverse of the directional flow at time `t`. -/
@[simp]
theorem directionalFlow_neg (t : ℝ) : T.directionalFlow θ (-t) = (T.directionalFlow θ t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← directionalFlow_add, neg_add_cancel, directionalFlow_zero])

/-- The union of the singular leaves and its complement are invariant under the directional
flow. -/
@[simp]
theorem directionalFlow_mem_singularLeaves_iff {t : ℝ} {x : X} :
    T.directionalFlow θ t x ∈ T.singularLeaves θ ↔ x ∈ T.singularLeaves θ := by
  by_cases hx : x ∈ T.singularLeaves θ
  · rw [directionalFlow_of_mem_singularLeaves hx]
  · lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
    rw [directionalFlow_coe hx,
      flowOf_mem_singularLeaves_iff (mem_flowDomain_of_notMem_singularLeaves hx t)]

/-- The leaf of a point `x` that lies on no singular leaf is the orbit of `x` under the directional
flow. -/
theorem range_directionalFlow {x : ↥T.conePointsᶜ} (hx : (x : X) ∉ T.singularLeaves θ) :
    range (fun t ↦ T.directionalFlow θ t x) = T.leaf θ x := by
  ext y
  simp [mem_leaf_iff, directionalFlow_coe hx, mem_flowDomain_of_notMem_singularLeaves hx,
    -mem_flowDomain, -flowOf_apply]

variable (T θ) in
/-- The directional flow in the direction `-θ` is the directional flow in the direction `θ` run
backwards. -/
theorem directionalFlow_neg_direction (t : ℝ) :
    T.directionalFlow (-θ) t = T.directionalFlow θ (-t) := by
  have hS : T.singularLeaves (-θ) = T.singularLeaves θ := singularLeaves_neg
  ext x
  by_cases hx : x ∈ T.singularLeaves θ
  · rw [directionalFlow_of_mem_singularLeaves hx,
      directionalFlow_of_mem_singularLeaves (hS.symm ▸ hx)]
  · lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
    rw [directionalFlow_coe hx, directionalFlow_coe (hS.symm ▸ hx), directionField,
      Circle.coe_neg, flowOf_parallelVectorField_neg]

/-- **A straight line that is defined for all times is a trajectory of the directional flow.** Let
`γ` be an integral curve, defined for all times, of the unit vector field of direction `θ` on the
complement of the cone points. Then its points lie on no singular leaf, and the directional flow
moves `γ 0` to `γ t` in the time `t`. -/
theorem _root_.IsMIntegralCurve.directionalFlow_eq {γ : ℝ → ↥T.conePointsᶜ}
    (hγ : IsMIntegralCurve γ (T.directionField θ)) :
    (γ 0 : X) ∉ T.singularLeaves θ ∧ ∀ t, T.directionalFlow θ t (γ 0) = γ t := by
  have h (t : ℝ) := (hγ.isMIntegralCurveOn (uIcc 0 t)).mem_flowDomain_and_flowOf_eq
    (T.contMDiff_directionField θ 1) rfl
  have h0 : (γ 0 : X) ∉ T.singularLeaves θ :=
    notMem_singularLeaves_iff.2 ⟨(γ 0).property, fun t ↦ (h t).1⟩
  exact ⟨h0, fun t ↦ by rw [directionalFlow_coe h0, (h t).2]⟩

/-! ### The flow in translation charts -/

/-- **In translation charts the directional flow is `z ↦ z + t * θ`.** Let `e` be a chart of the
maximal translation atlas, and `x` a point that lies on no singular leaf. If the trajectory of `x`
stays in the source of `e` between the times `0` and `t`, then `e` moves by `t * θ`. -/
theorem apply_directionalFlow_eq_add {e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ}
    (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ) {x : X}
    (hx : x ∉ T.singularLeaves θ) {t : ℝ}
    (hs : ∀ s ∈ uIcc 0 t, T.directionalFlow θ s x ∈
      (e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source) :
    e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
        (T.directionalFlow θ t x) =
      e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal x + t * θ := by
  lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
  simp only [directionalFlow_coe hx, OpenPartialHomeomorph.liftOpenEmbedding_source,
    Subtype.val_injective.mem_set_image] at hs
  rw [directionalFlow_coe hx, OpenPartialHomeomorph.liftOpenEmbedding_apply,
    OpenPartialHomeomorph.liftOpenEmbedding_apply, ← Complex.real_smul]
  exact apply_flowOf_parallelVectorField_eq_add he
    (mem_flowDomain_of_notMem_singularLeaves hx t) hs

/-- **The directional flow at a fixed time is locally a translation**, off the singular leaves: if
`x` lies on no singular leaf, then there is a constant `c` such that for each point `y` near `x`
that lies on no singular leaf the coordinates of `φ_t y` and `y`, in the preferred charts at `φ_t x`
and at `x`, differ by `c`. -/
theorem exists_eventually_apply_directionalFlow_eq_add {x : X} (hx : x ∉ T.singularLeaves θ)
    (t : ℝ) :
    letI := T.chartedSpace
    ∃ c : ℂ, ∀ᶠ y in 𝓝 x, y ∉ T.singularLeaves θ →
      chartAt ℂ (T.directionalFlow θ t x) (T.directionalFlow θ t y) = c + chartAt ℂ x y := by
  lift x to ↥T.conePointsᶜ using mem_compl_conePoints_of_notMem_singularLeaves hx
  obtain ⟨c, hc⟩ := exists_eventuallyEq_add_chartAt_flowOf_parallelVectorField
    (mem_flowDomain_of_notMem_singularLeaves hx t)
  refine ⟨c, ?_⟩
  rw [← T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
  filter_upwards [hc] with y hy hyS
  rw [directionalFlow_coe hx, directionalFlow_coe hyS,
    T.chartAt_of_notMem (flowOf (T.directionField θ) t x).property,
    T.chartAt_of_notMem x.property, OpenPartialHomeomorph.liftOpenEmbedding_apply,
    OpenPartialHomeomorph.liftOpenEmbedding_apply]
  exact hy

/-! ### Continuity and measurability -/

variable (T θ) in
/-- The directional flow is jointly continuous in time and position off the singular leaves. -/
theorem continuousOn_directionalFlow :
    ContinuousOn (fun p : ℝ × X ↦ T.directionalFlow θ p.1 p.2)
      (univ ×ˢ (T.singularLeaves θ)ᶜ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let j : ↥(univ ×ˢ (T.singularLeaves θ)ᶜ : Set (ℝ × X)) → ℝ × ↥T.conePointsᶜ := fun p ↦
    (p.val.1, ⟨p.val.2, mem_compl_conePoints_of_notMem_singularLeaves p.property.2⟩)
  have hj : Continuous j := by fun_prop
  have h : Continuous fun p ↦ flowOf (T.directionField θ) (j p).1 (j p).2 :=
    (contMDiffOn_flowOf le_rfl (T.contMDiff_directionField θ 1)).continuousOn.comp_continuous hj
      fun p ↦ mem_flowDomain_of_notMem_singularLeaves p.property.2 _
  exact (continuous_subtypeVal.comp h).congr fun p ↦ (directionalFlow_coe p.property.2 _).symm

/-- The trajectory of a point under the directional flow is continuous. -/
theorem continuous_directionalFlow_apply (x : X) : Continuous fun t ↦ T.directionalFlow θ t x := by
  by_cases hx : x ∈ T.singularLeaves θ
  · simpa only [directionalFlow_of_mem_singularLeaves hx] using continuous_const
  · exact (T.continuousOn_directionalFlow θ).comp_continuous (f := fun t ↦ (t, x)) (by fun_prop)
      fun t ↦ ⟨mem_univ t, hx⟩

variable [MeasurableSpace X] [BorelSpace X]

variable (T θ) in
/-- The union of the singular leaves is a Borel set. -/
theorem measurableSet_singularLeaves : MeasurableSet (T.singularLeaves θ) := by
  have hv := T.contMDiff_directionField θ 1
  -- Off the singular leaves, the trajectory is defined at all integer times.
  have h : (T.singularLeaves θ)ᶜ =
      Subtype.val '' ⋂ n : ℤ,
        {x : ↥T.conePointsᶜ | ((n : ℝ), x) ∈ flowDomain (T.directionField θ)} := by
    ext x
    simp only [mem_compl_iff, notMem_singularLeaves_iff, mem_image, mem_iInter, mem_ofPred_eq,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine exists_congr fun hx ↦ ⟨fun h n ↦ h n, fun h t ↦ ?_⟩
    exact (ordConnected_setOf_mem_flowDomain (T.directionField θ) ⟨x, hx⟩).out (h ⌊t⌋) (h ⌈t⌉)
      ⟨Int.floor_le t, Int.le_ceil t⟩
  rw [← MeasurableSet.compl_iff, h]
  exact (T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal.measurableEmbedding
    |>.measurableSet_image).2 <| .iInter fun n ↦
      (isOpen_setOf_mem_flowDomain hv continuous_const continuous_id).measurableSet

variable (T θ) in
/-- **The directional flow is jointly measurable** in time and position. -/
theorem measurable_uncurry_directionalFlow :
    Measurable fun p : ℝ × X ↦ T.directionalFlow θ p.1 p.2 := by
  classical
  have := T.secondCountableTopology
  have h := (T.continuousOn_directionalFlow θ).measurable_piecewise
    (g := fun p : ℝ × X ↦ T.directionalFlow θ p.1 p.2)
    (continuousOn_snd.congr fun p hp ↦ directionalFlow_of_mem_singularLeaves
      (by simpa using hp) p.1)
    (MeasurableSet.univ.prod (T.measurableSet_singularLeaves θ).compl)
  rwa [piecewise_same] at h

variable (T θ) in
/-- The directional flow at a fixed time is measurable. -/
@[fun_prop]
theorem measurable_directionalFlow (t : ℝ) : Measurable (T.directionalFlow θ t) :=
  (T.measurable_uncurry_directionalFlow θ).comp measurable_prodMk_left

/-! ### The action of `ℝ` -/

section Action

omit [MeasurableSpace X] [BorelSpace X]

variable (T θ)

/-- **The directional flow as an action of `ℝ`** on a translation surface: `t +ᵥ x` is the point
`T.directionalFlow θ t x`. It depends on the direction `θ`, so it is not an instance. -/
@[instance_reducible]
def directionalAddAction : AddAction ℝ X where
  vadd t x := T.directionalFlow θ t x
  zero_vadd x := congrArg (· x) (T.directionalFlow_zero θ)
  add_vadd s t x := congrArg (· x) (T.directionalFlow_add θ s t)

/-- The action of `t` is the directional flow at time `t`. -/
theorem directionalAddAction_vadd (t : ℝ) (x : X) :
    letI := T.directionalAddAction θ
    t +ᵥ x = T.directionalFlow θ t x := (rfl)

end Action

variable (T θ) in
/-- The action of `ℝ` by the directional flow is jointly measurable. -/
theorem measurableVAdd₂_directionalAddAction :
    letI := T.directionalAddAction θ
    MeasurableVAdd₂ ℝ X :=
  letI := T.directionalAddAction θ
  ⟨T.measurable_uncurry_directionalFlow θ⟩

end TranslationSurface

end TauCeti
