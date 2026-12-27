/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Geometry.Manifold.Translation.ParallelVectorField
public import TauCeti.Geometry.Manifold.Translation.Surface

/-!
# The leaves of a direction on a translation surface

Let `X` be a translation surface with set of cone points `Σ`, and let `θ` be a direction, that is, a
unit complex number. In the translation charts the straight lines of direction `θ` are the
trajectories of a vector field on the complement of `Σ`, and each point outside `Σ` lies on one
maximal trajectory, its *leaf*. A leaf need not be defined for all times. The only obstruction is a
cone point: if the trajectory of `x` is defined up to the finite time `b` but not at `b`, then it
converges to a cone point at `b`. The *singular leaves* are the cone points together with the leaves
that are not defined for all times, that is, the leaves that run into a cone point in finite time,
forwards or backwards. They are countably many.

To see the last point, let `φ` be a cone chart of multiplicity `k` at the cone point `p`. A
trajectory that reaches `p` at time `b` satisfies `φ ^ k / k = (t - b) * θ` near the time `b`. So
all these trajectories pass through the set `A` where `φ ^ k / k` is a real multiple of `θ`, and
near a point of `A` the set `A` is a segment of the leaf of that point. As `A` is a Lindelöf space,
it meets only countably many leaves in this way.

## Main definitions

* `TauCeti.TranslationSurface.directionField`: the unit vector field of direction `θ` on the
  complement of the cone points.
* `TauCeti.TranslationSurface.leaf`: the leaf of direction `θ` through a point that is not a cone
  point.
* `TauCeti.TranslationSurface.singularLeaves`: the union of the set of cone points and of the leaves
  of direction `θ` that are not defined for all times.

## Main results

* `TauCeti.TranslationSurface.exists_tendsto_flowOf_directionField`: a trajectory that ends in
  finite time converges to a cone point.
* `TauCeti.TranslationSurface.mem_singularLeaves_iff_exists_tendsto`: the singular leaves are the
  cone points and the leaves that run into a cone point in finite time.
* `TauCeti.TranslationSurface.measurableSet_singularLeaves`: the union of the singular leaves is a
  Borel set.
* `TauCeti.TranslationSurface.exists_countable_singularLeaves_eq`: the singular leaves are the cone
  points and countably many leaves.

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

/-- The unit vector field of direction `θ` on the complement of the cone points of a translation
surface: in every translation chart it is the constant `θ`. -/
abbrev directionField : (x : ↥T.conePointsᶜ) → TangentSpace 𝓘(ℝ, ℂ) x :=
  parallelVectorField (θ : ℂ)

/-- The unit vector field of a direction is `C^n` for every `n`. -/
theorem contMDiff_directionField (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent n
      (fun x ↦ (⟨x, T.directionField θ x⟩ : TangentBundle 𝓘(ℝ, ℂ) ↥T.conePointsᶜ)) :=
  contMDiff_parallelVectorField _ _ n

/-! ### Leaves -/

/-- The *leaf* of direction `θ` through a point `x` that is not a cone point: the set of the points
that the trajectory of `x` in the direction `θ` passes through, forwards and backwards. -/
def leaf (x : ↥T.conePointsᶜ) : Set X :=
  (fun t ↦ ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X)) ''
    {t | (t, x) ∈ flowDomain (T.directionField θ)}

variable {T θ}

/-- The points of the leaf of `x` are the points of its trajectory. -/
theorem mem_leaf_iff {x : ↥T.conePointsᶜ} {y : X} :
    y ∈ T.leaf θ x ↔
      ∃ t, (t, x) ∈ flowDomain (T.directionField θ) ∧ flowOf (T.directionField θ) t x = y :=
  Iff.rfl

/-- The points of the trajectory of `x` lie on the leaf of `x`. -/
theorem flowOf_mem_leaf {x : ↥T.conePointsᶜ} {t : ℝ}
    (ht : (t, x) ∈ flowDomain (T.directionField θ)) :
    ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X) ∈ T.leaf θ x :=
  mem_leaf_iff.2 ⟨t, ht, rfl⟩

variable (T θ) in
/-- A point lies on its leaf. -/
theorem mem_leaf_self (x : ↥T.conePointsᶜ) : (x : X) ∈ T.leaf θ x :=
  mem_leaf_iff.2
    ⟨0, mem_flowDomain_zero (T.contMDiff_directionField θ 1 x), by rw [flowOf_zero]⟩

/-- A leaf contains no cone point. -/
theorem leaf_subset_compl_conePoints (x : ↥T.conePointsᶜ) : T.leaf θ x ⊆ T.conePointsᶜ := by
  rintro _ ⟨t, -, rfl⟩
  exact Subtype.property _

/-- Two points on one trajectory have the same leaf. -/
theorem leaf_flowOf {x : ↥T.conePointsᶜ} {t : ℝ}
    (ht : (t, x) ∈ flowDomain (T.directionField θ)) :
    T.leaf θ (flowOf (T.directionField θ) t x) = T.leaf θ x := by
  have hv := T.contMDiff_directionField θ 1
  ext y
  simp only [mem_leaf_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h₁, h₂⟩ := flowOf_add hv ht hs
    exact ⟨t + s, h₁, by rw [h₂]⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_flowDomain_flowOf_and_flowOf_eq_add hv hs ht right_mem_uIcc
    exact ⟨s - t, h₁, by rw [h₂, add_sub_cancel]⟩

/-- **Leaves are disjoint or equal**: a point `y` of the leaf of `x` has the same leaf as `x`. -/
theorem leaf_eq_of_mem {x y : ↥T.conePointsᶜ} (h : (y : X) ∈ T.leaf θ x) :
    T.leaf θ y = T.leaf θ x := by
  obtain ⟨t, ht, hy⟩ := mem_leaf_iff.1 h
  rw [← Subtype.ext hy, leaf_flowOf ht]

/-- The leaves of the direction `-θ` are the leaves of the direction `θ`. -/
@[simp]
theorem leaf_neg (x : ↥T.conePointsᶜ) : T.leaf (-θ) x = T.leaf θ x := by
  ext y
  simp only [mem_leaf_iff, directionField, Circle.coe_neg,
    mem_flowDomain_parallelVectorField_neg_iff, flowOf_parallelVectorField_neg]
  exact (Equiv.neg ℝ).exists_congr_left.trans (by simp)

/-! ### Singular leaves -/

variable (T θ) in
/-- The *singular leaves* of direction `θ`: the set of the cone points, and of the other points
whose trajectory in the direction `θ` is not defined for all times. By
`TauCeti.TranslationSurface.mem_singularLeaves_iff_exists_tendsto` the latter are the points of the
leaves that run into a cone point in finite time. -/
def singularLeaves : Set X :=
  {x | ∀ hx : x ∈ T.conePointsᶜ, ∃ t, (t, ⟨x, hx⟩) ∉ flowDomain (T.directionField θ)}

/-- A point that is not a cone point lies on a singular leaf if its trajectory is not defined for
all times. -/
theorem coe_mem_singularLeaves_iff {x : ↥T.conePointsᶜ} :
    (x : X) ∈ T.singularLeaves θ ↔ ∃ t, (t, x) ∉ flowDomain (T.directionField θ) :=
  ⟨fun h ↦ h x.property, fun h _ ↦ h⟩

/-- A point lies on no singular leaf if and only if it is not a cone point and its trajectory is
defined for all times. -/
theorem notMem_singularLeaves_iff {x : X} :
    x ∉ T.singularLeaves θ ↔
      ∃ hx : x ∈ T.conePointsᶜ, ∀ t, (t, ⟨x, hx⟩) ∈ flowDomain (T.directionField θ) := by
  simp [singularLeaves]

variable (T θ) in
/-- The cone points lie on singular leaves. -/
theorem conePoints_subset_singularLeaves : T.conePoints ⊆ T.singularLeaves θ :=
  fun _ hx hx' ↦ absurd hx hx'

/-- A point that lies on no singular leaf is not a cone point. -/
theorem mem_compl_conePoints_of_notMem_singularLeaves {x : X} (hx : x ∉ T.singularLeaves θ) :
    x ∈ T.conePointsᶜ :=
  mt (T.conePoints_subset_singularLeaves θ ·) hx

/-- The trajectory of a point that lies on no singular leaf is defined for all times. -/
theorem mem_flowDomain_of_notMem_singularLeaves {x : ↥T.conePointsᶜ}
    (hx : (x : X) ∉ T.singularLeaves θ) (t : ℝ) : (t, x) ∈ flowDomain (T.directionField θ) :=
  (notMem_singularLeaves_iff.1 hx).2 t

/-- The points of a trajectory lie on a singular leaf together. -/
theorem flowOf_mem_singularLeaves_iff {x : ↥T.conePointsᶜ} {t : ℝ}
    (ht : (t, x) ∈ flowDomain (T.directionField θ)) :
    ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X) ∈ T.singularLeaves θ ↔
      (x : X) ∈ T.singularLeaves θ := by
  simp only [coe_mem_singularLeaves_iff,
    mem_flowDomain_flowOf_iff (T.contMDiff_directionField θ 1) ht]
  exact (Equiv.addLeft t).exists_congr_left.trans (by simp)

/-- The leaf of a point `x` that lies on a singular leaf consists of such points. -/
theorem leaf_subset_singularLeaves {x : ↥T.conePointsᶜ} (hx : (x : X) ∈ T.singularLeaves θ) :
    T.leaf θ x ⊆ T.singularLeaves θ := by
  rintro _ ⟨t, ht, rfl⟩
  exact (flowOf_mem_singularLeaves_iff ht).2 hx

/-- The directions `θ` and `-θ` have the same singular leaves. -/
@[simp]
theorem singularLeaves_neg : T.singularLeaves (-θ) = T.singularLeaves θ := by
  ext x
  refine forall_congr' fun hx ↦ ?_
  simp only [directionField, Circle.coe_neg, mem_flowDomain_parallelVectorField_neg_iff]
  exact (Equiv.neg ℝ).exists_congr_left.trans (by simp)

variable (T θ) in
/-- The union of the singular leaves is a Borel set. -/
theorem measurableSet_singularLeaves [MeasurableSpace X] [BorelSpace X] :
    MeasurableSet (T.singularLeaves θ) := by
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

/-! ### Trajectories that end at a cone point -/

/-- If the trajectory of `x` ends at time `b`, then `b` is positive and the trajectory is defined
on an interval `(a, b)` with `a < 0`. -/
private theorem exists_Ioo_subset_of_isLUB {x : ↥T.conePointsᶜ} {b : ℝ}
    (hb : IsLUB {t | (t, x) ∈ flowDomain (T.directionField θ)} b) :
    ∃ a < 0, 0 < b ∧ Ioo a b ⊆ {t | (t, x) ∈ flowDomain (T.directionField θ)} := by
  have h : {t | (t, x) ∈ flowDomain (T.directionField θ)} =
      maximalIntegralCurveInterval (T.directionField θ) x := ext fun _ ↦ mem_flowDomain
  rw [h] at hb ⊢
  exact exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb

/-- **A trajectory that ends in finite time runs into a cone point.** If the times at which the
trajectory of `x` is defined have the least upper bound `b`, then the trajectory converges to a cone
point at `b`. -/
theorem exists_tendsto_flowOf_directionField {x : ↥T.conePointsᶜ} {b : ℝ}
    (hb : IsLUB {t | (t, x) ∈ flowDomain (T.directionField θ)} b) :
    ∃ p ∈ T.conePoints,
      Tendsto (fun t ↦ ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X)) (𝓝[<] b)
        (𝓝 p) := by
  have hv := T.contMDiff_directionField θ 1
  obtain ⟨a₀, ha₀, hb₀, hdom⟩ := exists_Ioo_subset_of_isLUB hb
  set f : ℝ → X := fun t ↦ (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ)
  -- The trajectory leaves the complement of each neighbourhood of the set of cone points.
  have hesc (U : Set X) (hU : IsOpen U) (hSU : T.conePoints ⊆ U) : ∀ᶠ t in 𝓝[<] b, f t ∈ U := by
    have hK : IsCompact (Subtype.val ⁻¹' Uᶜ : Set ↥T.conePointsᶜ) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff
        (by rwa [Subtype.range_coe, compl_subset_compl])).2 hU.isClosed_compl.isCompact
    filter_upwards [eventually_flowOf_notMem hv hb hK] with t ht using not_not.1 ht
  -- Near the time `b` the trajectory stays in one of a family of disjoint neighbourhoods of the
  -- cone points.
  obtain ⟨U, hU, hdisj⟩ := T.finite_conePoints.t2_separation
  obtain ⟨a, hab, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := b)).1
    ((hesc (⋃ p ∈ T.conePoints, U p) (isOpen_biUnion fun p _ ↦ (hU p).2)
      fun p hp ↦ mem_biUnion hp (hU p).1).and
      (mem_of_superset (Ioo_mem_nhdsLT (ha₀.trans hb₀)) hdom))
  obtain ⟨t₀, ht₀⟩ := exists_between (show a < b from hab)
  obtain ⟨p, hp, hpt₀⟩ := mem_iUnion₂.1 (ha ht₀).1
  refine ⟨p, hp, ?_⟩
  have hrest : IsOpen (⋃ q ∈ T.conePoints \ {p}, U q) := isOpen_biUnion fun q _ ↦ (hU q).2
  have hcover : ⋃ q ∈ T.conePoints, U q = U p ∪ ⋃ q ∈ T.conePoints \ {p}, U q := by
    rw [← biUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hp]
  have hdisj' : Disjoint (U p) (⋃ q ∈ T.conePoints \ {p}, U q) :=
    disjoint_iUnion₂_right.2 fun q hq ↦ hdisj hp hq.1 (Ne.symm hq.2)
  have hfp : f '' Ioo a b ⊆ U p := by
    refine IsPreconnected.subset_left_of_subset_union (hU p).2 hrest hdisj' ?_
      ⟨f t₀, mem_image_of_mem f ht₀, hpt₀⟩ (isPreconnected_Ioo.image f ?_)
    · rw [← hcover]
      exact image_subset_iff.2 fun t ht ↦ (ha ht).1
    · exact continuous_subtypeVal.comp_continuousOn
        ((isMIntegralCurveOn_flowOf hv x).continuousOn.mono fun t ht ↦ (ha ht).2)
  refine tendsto_nhds.2 fun V hV hpV ↦ ?_
  have hsub : T.conePoints ⊆ V ∪ ⋃ q ∈ T.conePoints \ {p}, U q := fun q hq ↦ by
    obtain rfl | hqp := eq_or_ne q p
    · exact .inl hpV
    · exact .inr (mem_biUnion ⟨hq, hqp⟩ (hU q).1)
  filter_upwards [hesc _ (hV.union hrest) hsub, Ioo_mem_nhdsLT hab] with t ht htab
  exact ht.resolve_right (disjoint_left.1 hdisj' (hfp (mem_image_of_mem f htab)))

/-- A trajectory cannot converge to a cone point at a time at which it is defined. -/
theorem notMem_flowDomain_of_tendsto {x : ↥T.conePointsᶜ} {b : ℝ} {p : X} (hp : p ∈ T.conePoints)
    (h : Tendsto (fun t ↦ ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X)) (𝓝[<] b)
      (𝓝 p)) : (b, x) ∉ flowDomain (T.directionField θ) := fun hb ↦ by
  have hc : ContinuousAt (fun t ↦ ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X)) b :=
    continuousAt_subtypeVal.comp
      (isMIntegralCurveAt_flowOf (T.contMDiff_directionField θ 1) hb).continuousAt
  have := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact (flowOf (T.directionField θ) b x).property (this ▸ hp)

/-- A trajectory that is not defined for all times ends in finite time, forwards or backwards. -/
private theorem exists_isLUB_of_mem_singularLeaves {x : ↥T.conePointsᶜ}
    (hx : (x : X) ∈ T.singularLeaves θ) :
    ∃ ψ, (ψ = θ ∨ ψ = -θ) ∧ ∃ b, IsLUB {t | (t, x) ∈ flowDomain (T.directionField ψ)} b := by
  have key (ψ : Circle) (t : ℝ) (ht : 0 < t) (h : (t, x) ∉ flowDomain (T.directionField ψ)) :
      ∃ b, IsLUB {t | (t, x) ∈ flowDomain (T.directionField ψ)} b := by
    refine Real.exists_isLUB ⟨0, mem_flowDomain_zero (T.contMDiff_directionField ψ 1 x)⟩
      ⟨t, fun s hs ↦ le_of_not_gt fun hts ↦ h ?_⟩
    exact uIcc_subset_setOf_mem_flowDomain hs (Icc_subset_uIcc ⟨ht.le, hts.le⟩)
  obtain ⟨t, ht⟩ := coe_mem_singularLeaves_iff.1 hx
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine ⟨-θ, .inr rfl, key (-θ) (-t) (neg_pos.2 h) ?_⟩
    rwa [directionField, Circle.coe_neg, mem_flowDomain_parallelVectorField_neg_iff, neg_neg]
  · exact absurd (mem_flowDomain_zero (T.contMDiff_directionField θ 1 x)) ht
  · exact ⟨θ, .inl rfl, key θ t h ht⟩

/-- **The singular leaves are the leaves that run into cone points.** A point that is not a cone
point lies on a singular leaf if and only if its trajectory in the direction `θ` or in the direction
`-θ` converges to a cone point in finite time. -/
theorem mem_singularLeaves_iff_exists_tendsto {x : ↥T.conePointsᶜ} :
    (x : X) ∈ T.singularLeaves θ ↔ ∃ ψ, (ψ = θ ∨ ψ = -θ) ∧ ∃ b > 0,
      (∀ t ∈ Ico 0 b, (t, x) ∈ flowDomain (T.directionField ψ)) ∧ ∃ p ∈ T.conePoints,
        Tendsto (fun t ↦ ((flowOf (T.directionField ψ) t x : ↥T.conePointsᶜ) : X)) (𝓝[<] b)
          (𝓝 p) := by
  constructor
  · intro hx
    obtain ⟨ψ, hψ, b, hb⟩ := exists_isLUB_of_mem_singularLeaves hx
    obtain ⟨a, ha, hb₀, hdom⟩ := exists_Ioo_subset_of_isLUB hb
    exact ⟨ψ, hψ, b, hb₀, fun t ht ↦ hdom ⟨ha.trans_le ht.1, ht.2⟩,
      exists_tendsto_flowOf_directionField hb⟩
  · rintro ⟨ψ, hψ, b, -, -, p, hp, hlim⟩
    have h : (x : X) ∈ T.singularLeaves ψ :=
      coe_mem_singularLeaves_iff.2 ⟨b, notMem_flowDomain_of_tendsto hp hlim⟩
    obtain rfl | rfl := hψ
    · exact h
    · rwa [singularLeaves_neg] at h

/-- **The end of a trajectory in a cone chart.** Let `φ` be a cone chart of multiplicity `k` at the
cone point `p`. If the trajectory of `x` converges to `p` at time `b`, then `φ ^ k / k` equals
`(t - b) * θ` along the trajectory, for the times `t` just before `b`. -/
theorem eventually_pow_div_eq_of_isConeChart {k : ℕ} {p : X} {φ : OpenPartialHomeomorph X ℂ}
    (hφ : IsConeChart T.conePoints k p φ) {x : ↥T.conePointsᶜ} {b : ℝ}
    (hdom : ∀ᶠ t in 𝓝[<] b, (t, x) ∈ flowDomain (T.directionField θ))
    (hlim : Tendsto (fun t ↦ ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X)) (𝓝[<] b)
      (𝓝 p)) :
    ∀ᶠ t in 𝓝[<] b, ((flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) : X) ∈ φ.source ∧
      φ (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) ^ k / k = (t - b) * θ := by
  obtain ⟨a, hab, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := b)).1
    (hdom.and (hlim.eventually (φ.open_source.mem_nhds hφ.mem_source)))
  filter_upwards [Ioo_mem_nhdsLT hab] with t₀ ht₀
  refine ⟨(ha ht₀).2, ?_⟩
  have hline : ∀ t ∈ Ioo a b, φ (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) ^ k / k =
      φ (flowOf (T.directionField θ) t₀ x : ↥T.conePointsᶜ) ^ k / k + (t - t₀) • (θ : ℂ) :=
    fun t ht ↦ ((isMIntegralCurveOn_flowOf (T.contMDiff_directionField θ 1) x).mono
      fun s hs ↦ (ha hs).1).apply_eq_add_of_eventuallyEq isPreconnected_Ioo
        (f := fun y : ↥T.conePointsᶜ ↦ φ y ^ k / k)
        (fun s hs ↦ hφ.exists_eventuallyEq (ha hs).2) ht₀ ht
  -- Compare the limits of both sides as `t` tends to `b`.
  have h₁ : Tendsto (fun t ↦ φ (flowOf (T.directionField θ) t x : ↥T.conePointsᶜ) ^ k / k)
      (𝓝[<] b) (𝓝 0) := by
    have := (((φ.continuousAt hφ.mem_source).tendsto.comp hlim).pow k).div_const (k : ℂ)
    simpa [hφ.map_center, hφ.multiplicity_ne_zero] using this
  have h₂ : Tendsto (fun t : ℝ ↦ φ (flowOf (T.directionField θ) t₀ x : ↥T.conePointsᶜ) ^ k / k +
      (t - t₀) • (θ : ℂ)) (𝓝[<] b)
      (𝓝 (φ (flowOf (T.directionField θ) t₀ x : ↥T.conePointsᶜ) ^ k / k + (b - t₀) • (θ : ℂ))) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) b) nhdsWithin_le_nhds
  have h := tendsto_nhds_unique (h₁.congr' (mem_of_superset (Ioo_mem_nhdsLT hab) hline)) h₂
  rw [eq_neg_of_add_eq_zero_left h.symm, Complex.real_smul]
  push_cast
  ring

/-! ### There are countably many singular leaves -/

/-- Let `φ` be a cone chart of multiplicity `k`, and let `x` be a point of its source at which
`φ ^ k / k` is a real multiple of `θ`. Then the points near `x` with this property lie on the leaf
of `x`. -/
private theorem eventually_mem_leaf_of_isConeChart {k : ℕ} {p : X} {φ : OpenPartialHomeomorph X ℂ}
    (hφ : IsConeChart T.conePoints k p φ) {x : ↥T.conePointsᶜ} (hx : (x : X) ∈ φ.source)
    (hr : ∃ r : ℝ, φ x ^ k / k = r * θ) :
    ∀ᶠ y : ↥T.conePointsᶜ in 𝓝 x, (∃ r : ℝ, φ y ^ k / k = r * θ) → (y : X) ∈ T.leaf θ x := by
  obtain ⟨c, hc⟩ := hφ.exists_eventuallyEq hx
  obtain ⟨r, hr⟩ := hr
  filter_upwards [hc,
    eventually_forall_mem_flowDomain_and_flowOf_parallelVectorField_eq (θ : ℂ) x] with y hy hyx
  rintro ⟨s, hs⟩
  have hcx : φ x ^ k / k = c + chartAt ℂ x x := hc.self_of_nhds
  have h := hyx (s - r) (by
    rw [hr] at hcx
    rw [hs] at hy
    rw [Complex.real_smul]
    push_cast
    linear_combination hcx - hy)
  exact mem_leaf_iff.2 ⟨s - r, h.1, by rw [h.2]⟩

variable (T θ) in
/-- **There are countably many singular leaves**: the singular leaves of direction `θ` are the cone
points and the leaves of countably many points. -/
theorem exists_countable_singularLeaves_eq :
    ∃ C : Set ↥T.conePointsᶜ, C.Countable ∧
      T.singularLeaves θ = T.conePoints ∪ ⋃ x ∈ C, T.leaf θ x := by
  choose φ hφ using T.exists_isConeChart
  -- The points of singular leaves near `p` at which `φ ^ k / k` is a real multiple of `θ`.
  let A (p : T.conePoints) : Set ↥T.conePointsᶜ := {y | (y : X) ∈ T.singularLeaves θ ∧
    (y : X) ∈ (φ p).source ∧ ∃ r : ℝ, φ p y ^ T.multiplicity p / T.multiplicity p = r * θ}
  have hA (p : T.conePoints) : ∃ C : Set ↥T.conePointsᶜ, C.Countable ∧ C ⊆ A p ∧
      ∀ y ∈ A p, ∃ x ∈ C, (y : X) ∈ T.leaf θ x := by
    obtain ⟨C, hC, hCA, hcover⟩ := (HereditarilyLindelofSpace.isLindelof (A p)).elim_nhds_subcover
      (fun x ↦ {y | (∃ r : ℝ, φ p y ^ T.multiplicity p / T.multiplicity p = r * θ) →
        (y : X) ∈ T.leaf θ x})
      fun x hx ↦ eventually_mem_leaf_of_isConeChart (hφ p) hx.2.1 hx.2.2
    refine ⟨C, hC, hCA, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    exact ⟨x, hx, hyx hy.2.2⟩
  choose C hC hCA hcover using hA
  have : Countable T.conePoints := T.finite_conePoints.countable
  refine ⟨⋃ p, C p, countable_iUnion hC, Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (T.conePoints_subset_singularLeaves θ) (iUnion₂_subset fun x hx ↦ ?_))⟩
  · by_cases hxS : x ∈ T.conePoints
    · exact .inl hxS
    lift x to ↥T.conePointsᶜ using hxS
    obtain ⟨ψ, hψ, b, hb₀, hdom, p, hp, hlim⟩ := mem_singularLeaves_iff_exists_tendsto.1 hx
    have hdom' : ∀ᶠ t in 𝓝[<] b, (t, x) ∈ flowDomain (T.directionField ψ) :=
      mem_of_superset (Ico_mem_nhdsLT hb₀) hdom
    obtain ⟨t, ⟨hts, ht⟩, htD⟩ :=
      ((eventually_pow_div_eq_of_isConeChart (hφ ⟨p, hp⟩) hdom' hlim).and hdom').exists
    have hleaf : T.leaf ψ = T.leaf θ := by
      obtain rfl | rfl := hψ
      · rfl
      · exact funext leaf_neg
    have hsing : T.singularLeaves ψ = T.singularLeaves θ := by
      obtain rfl | rfl := hψ
      · rfl
      · exact singularLeaves_neg
    have hmem : flowOf (T.directionField ψ) t x ∈ A ⟨p, hp⟩ := by
      refine ⟨?_, hts, ?_⟩
      · rw [← hsing] at hx ⊢
        exact (flowOf_mem_singularLeaves_iff htD).2 hx
      · obtain rfl | rfl := hψ
        · exact ⟨t - b, by rw [ht]; push_cast; ring⟩
        · exact ⟨b - t, by rw [ht, Circle.coe_neg]; push_cast; ring⟩
    obtain ⟨y, hy, hyx⟩ := hcover _ _ hmem
    refine .inr (mem_iUnion₂.2 ⟨y, mem_iUnion.2 ⟨_, hy⟩, ?_⟩)
    rw [← leaf_eq_of_mem hyx, ← hleaf, leaf_flowOf htD]
    exact mem_leaf_self T ψ x
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    exact leaf_subset_singularLeaves (hCA p hp).1

end TranslationSurface

end TauCeti
