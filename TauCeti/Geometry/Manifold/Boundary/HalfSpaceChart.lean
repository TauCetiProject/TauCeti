/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Boundary.Model
public import TauCeti.Geometry.Manifold.Corners.RangeChart
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Half-space charts cut out by a sign condition

Let `e` be a chart of a space `M` with values in `ℝⁿ⁺¹`, and let `s` be a subset of `M` such that,
on the source of `e`, a point lies in `s` exactly when its zeroth coordinate is nonnegative. Then
`e` restricts to a chart `OpenPartialHomeomorph.halfSpaceChart` of `s`, modelled on the half-space
`EuclideanHalfSpace (n + 1)`: the half-space is the range of the model `𝓡∂ (n + 1)`, and
`halfSpaceChart` is the range chart `OpenPartialHomeomorph.rangeChart` of this model. The
transition maps between such charts are the transition maps of the ambient charts, restricted to
the half-space
(`OpenPartialHomeomorph.contDiffOn_halfSpaceChart_symm_trans`), so smooth ambient transitions give
a smooth atlas on `s`. This is how regular domains, such as the sublevels of a function at a
regular value, become manifolds with boundary.

The ambient `ℝⁿ⁺¹`-valued charts typically come from charts of a manifold with a boundaryless
model, read in the model vector space and moved by a homeomorphism
(`OpenPartialHomeomorph.extendTrans`, whose smooth transition maps are
`OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm`). Such charts, taken from the maximal
atlas and moved by `C^m` homeomorphisms with `C^m` inverses, are recorded by
`OpenPartialHomeomorph.IsExtendTransChart`. A charted space on `s` all of whose charts are
half-space restrictions of them is a `C^m` manifold with boundary
(`TauCeti.isManifold_of_forall_mem_atlas_halfSpaceChart`).

A chart with values in `EuclideanHalfSpace (n + 1) × F` similarly restricts to a chart
`OpenPartialHomeomorph.hyperplaneChart` with values in `ℝⁿ × F` of a set `s` that it reads as the
hyperplane where the zeroth coordinate vanishes. With a trivial factor `F` these are the charts of
the boundary of a manifold modelled on the half-space (`TauCeti.boundaryChartedSpace`); in general
they chart the boundary of a thickening of an implicit atlas with boundary in its local product
model.

## Main declarations

* `OpenPartialHomeomorph.halfSpaceChart`, with its source, target, apply and inverse laws, and
  `OpenPartialHomeomorph.contDiffOn_halfSpaceChart_symm_trans`.
* `OpenPartialHomeomorph.exists_halfSpaceChart_apply_zero_eq`: a chart whose zeroth coordinate is
  `q` gives a half-space chart of a set that is `{0 ≤ q}` near a point where `q` vanishes, with the
  point at height zero.
* `OpenPartialHomeomorph.exists_halfSpaceChart_val_ne_zero_of_isOpen_subset`: a chart at a point
  with an open neighbourhood inside `s` gives a half-space chart of `s` with the point off height
  zero.
* `OpenPartialHomeomorph.hyperplaneChart`, with its source, target, apply and inverse laws.
* `TauCeti.isManifold_of_forall_mem_atlas_halfSpaceChart`: an atlas of half-space
  restrictions of smoothly moved charts from the maximal atlas makes `s` a manifold with boundary.
* `TauCeti.contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart` and
  `TauCeti.isInvertible_mfderiv_subtypeVal_of_forall_mem_atlas_halfSpaceChart`: for such an atlas
  the inclusion `s → M` is smooth, with invertible derivative also at the boundary points of `s`.
  This is what transports orientations of `M` to `s`.
* `TauCeti.contMDiffWithinAt_subtypeVal_comp_iff_of_forall_mem_atlas_halfSpaceChart`: for such an
  atlas a map into `s` is smooth exactly when its composite with the inclusion `s → M` is.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, proof of Proposition 5.47 (charts of regular domains cut out by a defining
  function).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

section HalfSpaceChart

variable {M : Type*} [TopologicalSpace M] {n : ℕ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} {s : Set M}

/-- On the source of `e`, a point lies in `s` exactly when `e` reads it in the half-space, the range
of `𝓡∂ (n + 1)`. -/
private theorem mem_iff_mem_range_of_halfSpace (he : ∀ w ∈ e.source, w ∈ s ↔ 0 ≤ e w 0) :
    ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact he

variable (e) in
/-- An `ℝⁿ⁺¹`-valued chart `e` restricts to a half-space chart of a set `s` when, on the source of
`e`, a point lies in `s` exactly when its zeroth coordinate is nonnegative. This is the range chart
`OpenPartialHomeomorph.rangeChart` of the half-space model `𝓡∂ (n + 1)`. The base point `x` only
witnesses that `s` is nonempty. -/
noncomputable def halfSpaceChart (he : ∀ w ∈ e.source, w ∈ s ↔ 0 ≤ e w 0) (x : s) :
    OpenPartialHomeomorph s (EuclideanHalfSpace (n + 1)) :=
  e.rangeChart (𝓡∂ (n + 1)) (mem_iff_mem_range_of_halfSpace he) ⟨x⟩

variable (he : ∀ w ∈ e.source, w ∈ s ↔ 0 ≤ e w 0)

/-- The half-space chart is the range chart of the half-space model `𝓡∂ (n + 1)`, for any proof
`he'` that `e` reads the points of `s` in its range. -/
theorem halfSpaceChart_eq_rangeChart (x : s)
    (he' : ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range (𝓡∂ (n + 1))) :
    e.halfSpaceChart he x = e.rangeChart (𝓡∂ (n + 1)) he' ⟨x⟩ := by
  unfold halfSpaceChart
  rfl

/-- The source of the half-space chart is the part of `s` in the source of `e`. -/
@[simp]
theorem halfSpaceChart_source (x : s) :
    (e.halfSpaceChart he x).source = Subtype.val ⁻¹' e.source := by
  rw [halfSpaceChart_eq_rangeChart he x (mem_iff_mem_range_of_halfSpace he), rangeChart_source]

/-- The target of the half-space chart is the part of the half-space in the target of `e`. -/
@[simp]
theorem halfSpaceChart_target (x : s) :
    (e.halfSpaceChart he x).target = (𝓡∂ (n + 1)) ⁻¹' e.target := by
  rw [halfSpaceChart_eq_rangeChart he x (mem_iff_mem_range_of_halfSpace he), rangeChart_target]

/-- On its source, the half-space chart reads a point through `e`. -/
theorem coe_halfSpaceChart_apply (x : s) {w : s} (hw : (w : M) ∈ e.source) :
    (e.halfSpaceChart he x w).val = e w := by
  rw [halfSpaceChart_eq_rangeChart he x (mem_iff_mem_range_of_halfSpace he),
    ← modelWithCornersEuclideanHalfSpace_toFun]
  exact rangeChart_apply _ ⟨x⟩ hw

/-- On its target, the inverse half-space chart is the inverse of `e`. -/
theorem coe_halfSpaceChart_symm_apply (x : s) {z : EuclideanHalfSpace (n + 1)}
    (hz : z.val ∈ e.target) : ((e.halfSpaceChart he x).symm z : M) = e.symm z.val := by
  rw [← modelWithCornersEuclideanHalfSpace_toFun] at hz ⊢
  rw [halfSpaceChart_eq_rangeChart he x (mem_iff_mem_range_of_halfSpace he)]
  exact coe_rangeChart_symm_apply _ ⟨x⟩ hz

/-- The transition maps between half-space charts are those of the ambient charts, restricted to
the half-space. In particular they are `C^m` when the ambient transition maps are. -/
theorem contDiffOn_halfSpaceChart_symm_trans {m : ℕ∞ω}
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}
    (he₁ : ∀ w ∈ e₁.source, w ∈ s ↔ 0 ≤ e₁ w 0) (he₂ : ∀ w ∈ e₂.source, w ∈ s ↔ 0 ≤ e₂ w 0)
    (x₁ x₂ : s) (h : ContDiffOn ℝ m (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source) :
    ContDiffOn ℝ m ((𝓡∂ (n + 1)) ∘ (e₁.halfSpaceChart he₁ x₁).symm ≫ₕ
        e₂.halfSpaceChart he₂ x₂ ∘ (𝓡∂ (n + 1)).symm)
      ((𝓡∂ (n + 1)).symm ⁻¹' ((e₁.halfSpaceChart he₁ x₁).symm ≫ₕ
        e₂.halfSpaceChart he₂ x₂).source ∩ range (𝓡∂ (n + 1))) := by
  rw [halfSpaceChart_eq_rangeChart he₁ x₁ (mem_iff_mem_range_of_halfSpace he₁),
    halfSpaceChart_eq_rangeChart he₂ x₂ (mem_iff_mem_range_of_halfSpace he₂)]
  exact contDiffOn_rangeChart_symm_trans _ _ ⟨x₁⟩ ⟨x₂⟩ h

end HalfSpaceChart

section ExistsHalfSpaceChart

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- **A boundary half-space chart of a region cut out by a coordinate.** Suppose that `q x = 0`
and that near `x` the set `s` is `{w | 0 ≤ q w}`. Then a chart of `M` at `x` whose zeroth
coordinate is `q` restricts to a half-space chart of `s` in which `x` is at height zero. -/
theorem exists_halfSpaceChart_apply_zero_eq
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))) {s : Set M} {x : M}
    (hx : x ∈ s) {q : M → ℝ} (hq : q x = 0) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hs : ∀ w ∈ U, w ∈ s ↔ 0 ≤ q w) (hxe : x ∈ e.source) (he : ∀ w ∈ e.source, e w 0 = q w) :
    ∃ c : OpenPartialHomeomorph s (EuclideanHalfSpace (n + 1)),
      ⟨x, hx⟩ ∈ c.source ∧ (c ⟨x, hx⟩).val 0 = 0 := by
  have hmem : ∀ w ∈ (e.restrOpen U hU).source, w ∈ s ↔ 0 ≤ e.restrOpen U hU w 0 := fun w hw ↦ by
    rw [e.restrOpen_source] at hw
    rw [hs w hw.2, ← he w hw.1, e.coe_restrOpen]
  have hxs : x ∈ (e.restrOpen U hU).source := by
    rw [e.restrOpen_source]
    exact ⟨hxe, hxU⟩
  refine ⟨(e.restrOpen U hU).halfSpaceChart hmem ⟨x, hx⟩, by simpa using hxs, ?_⟩
  rw [OpenPartialHomeomorph.coe_halfSpaceChart_apply hmem _ hxs, e.coe_restrOpen, he x hxe, hq]

/-- **An interior half-space chart.** A chart of `M` at a point `x` that has a neighbourhood
contained in `s` gives a half-space chart of `s` at `x` in which `x` is not at height zero. -/
theorem exists_halfSpaceChart_val_ne_zero_of_isOpen_subset
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))) {s U : Set M} (hU : IsOpen U)
    (hUs : U ⊆ s) {x : M} (hxU : x ∈ U) (hxe : x ∈ e.source) :
    ∃ c : OpenPartialHomeomorph s (EuclideanHalfSpace (n + 1)),
      ⟨x, hUs hxU⟩ ∈ c.source ∧ (c ⟨x, hUs hxU⟩).val 0 ≠ 0 := by
  let j :=
    (TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
  have hs : ∀ z ∈ (e.restrOpen U hU).target, (e.restrOpen U hU).symm z ∈ s := fun z hz ↦ by
    have h := (e.restrOpen U hU).map_target hz
    rw [e.restrOpen_source] at h
    exact hUs h.2
  let c := (e.restrOpen U hU).subtypeCoord s ⟨⟨x, hUs hxU⟩⟩ id id (fun {z} hz ↦ hs z hz)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuous_id continuousOn_id
  refine ⟨c.trans j, ?_, ?_⟩
  · have hxc : x ∈ (e.restrOpen U hU).source := by
      rw [e.restrOpen_source]
      exact ⟨hxe, hxU⟩
    have hcs : c.source = Subtype.val ⁻¹' (e.restrOpen U hU).source :=
      OpenPartialHomeomorph.subtypeCoord_source ..
    rw [OpenPartialHomeomorph.trans_source, hcs]
    exact ⟨hxc, by simp [j]⟩
  · simp [c, j]

end ExistsHalfSpaceChart

section HyperplaneChart

open TauCeti

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {F : Type*} [TopologicalSpace F]
  {e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1) × F)} {s : Set M}

/-- Points of the target of `e` on the hyperplane `x₀ = 0` come from `s`. -/
private theorem symm_boundaryParam_mem_of_hyperplane
    (he : ∀ w ∈ e.source, w ∈ s ↔ (e w).1.val 0 = 0) {z : EuclideanSpace ℝ (Fin n) × F}
    (hz : Prod.map (EuclideanHalfSpace.boundaryParam n) id z ∈ e.target) :
    e.symm (Prod.map (EuclideanHalfSpace.boundaryParam n) id z) ∈ s :=
  (he _ (e.map_target hz)).2 (by simp [e.right_inv hz])

/-- Points of `s` are read by `e` on the hyperplane `x₀ = 0`. -/
private theorem boundaryParam_boundaryProj_of_hyperplane
    (he : ∀ w ∈ e.source, w ∈ s ↔ (e w).1.val 0 = 0) {w : M} (hw : w ∈ e.source) (hws : w ∈ s) :
    Prod.map (EuclideanHalfSpace.boundaryParam n) id
      (Prod.map (EuclideanHalfSpace.boundaryProj n) id (e w)) = e w := by
  refine Prod.ext ?_ rfl
  rw [Prod.map_fst, Prod.map_fst, EuclideanHalfSpace.boundaryProj_coe]
  exact EuclideanHalfSpace.boundaryParam_boundaryProj ((he _ hw).1 hws)

variable (e) in
/-- A chart `e` with values in `EuclideanHalfSpace (n + 1) × F` restricts to a chart of a set `s`
with values in `ℝⁿ × F` when, on the source of `e`, a point lies in `s` exactly when its zeroth
half-space coordinate vanishes: read a point of `s` through `e` and delete that coordinate. The base
point `x` only witnesses that `s` is nonempty. -/
noncomputable def hyperplaneChart (he : ∀ w ∈ e.source, w ∈ s ↔ (e w).1.val 0 = 0) (x : s) :
    OpenPartialHomeomorph s (EuclideanSpace ℝ (Fin n) × F) :=
  e.subtypeCoord s ⟨x⟩ (Prod.map (EuclideanHalfSpace.boundaryParam n) id)
    (Prod.map (EuclideanHalfSpace.boundaryProj n) id) (symm_boundaryParam_mem_of_hyperplane he)
    (boundaryParam_boundaryProj_of_hyperplane he)
    ((Function.LeftInverse.prodMap EuclideanHalfSpace.boundaryProj_boundaryParam
      fun _ ↦ rfl).leftInvOn _)
    (EuclideanHalfSpace.continuous_boundaryParam.prodMap continuous_id)
    (EuclideanHalfSpace.continuous_boundaryProj.prodMap continuous_id).continuousOn

variable (he : ∀ w ∈ e.source, w ∈ s ↔ (e w).1.val 0 = 0)

/-- The source of the hyperplane chart is the part of `s` in the source of `e`. -/
@[simp]
theorem hyperplaneChart_source (x : s) :
    (e.hyperplaneChart he x).source = Subtype.val ⁻¹' e.source := by
  unfold hyperplaneChart
  exact OpenPartialHomeomorph.subtypeCoord_source ..

/-- The target of the hyperplane chart is the part of the hyperplane in the target of `e`. -/
@[simp]
theorem hyperplaneChart_target (x : s) :
    (e.hyperplaneChart he x).target =
      Prod.map (EuclideanHalfSpace.boundaryParam n) id ⁻¹' e.target := by
  unfold hyperplaneChart
  exact OpenPartialHomeomorph.subtypeCoord_target ..

/-- The hyperplane chart reads a point through `e` and deletes the zeroth coordinate. -/
@[simp]
theorem hyperplaneChart_apply (x w : s) :
    e.hyperplaneChart he x w = Prod.map (EuclideanHalfSpace.boundaryProj n) id (e w) := by
  unfold hyperplaneChart
  exact OpenPartialHomeomorph.subtypeCoord_apply ..

/-- On its target, the inverse hyperplane chart is the inverse of `e` on the parametrized point. -/
theorem coe_hyperplaneChart_symm_apply (x : s) {z : EuclideanSpace ℝ (Fin n) × F}
    (hz : Prod.map (EuclideanHalfSpace.boundaryParam n) id z ∈ e.target) :
    ((e.hyperplaneChart he x).symm z : M) =
      e.symm (Prod.map (EuclideanHalfSpace.boundaryParam n) id z) := by
  unfold hyperplaneChart
  exact OpenPartialHomeomorph.coe_subtypeCoord_symm_apply _ _ _ _ _
    (symm_boundaryParam_mem_of_hyperplane he) (boundaryParam_boundaryProj_of_hyperplane he) _ _ _ hz

end HyperplaneChart

end OpenPartialHomeomorph

namespace TauCeti

open OpenPartialHomeomorph

section IsManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- An atlas of half-space restrictions of charts satisfying
`OpenPartialHomeomorph.IsExtendTransChart` is an atlas of range restrictions of charts that are
`C^m` with `C^m` inverses. -/
private theorem forall_mem_atlas_rangeChart_of_halfSpaceChart {m : ℕ∞ω} {n : ℕ} {s : Set M}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) s]
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) :
    ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ e' w ∈ range (𝓡∂ (n + 1))) (hs : Nonempty s),
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) m e' e'.source ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I m e'.symm e'.target ∧
            e = e'.rangeChart (𝓡∂ (n + 1)) he' hs := by
  intro e he
  obtain ⟨e', he', x, hce, rfl⟩ := h e he
  obtain ⟨c, Ψ, hc, hΨ, hΨ', rfl⟩ := isExtendTransChart_iff.1 hce
  exact ⟨_, mem_iff_mem_range_of_halfSpace he', ⟨x⟩, contMDiffOn_extendTrans c hc hΨ.contDiffOn,
    contMDiffOn_extendTrans_symm c hc hΨ'.contDiffOn, halfSpaceChart_eq_rangeChart he' x _⟩

/-- **Regular domains from half-space charts.** A charted space on a subset `s` of `M`, modelled on
the half-space `EuclideanHalfSpace (n + 1)`, all of whose charts are half-space restrictions
`OpenPartialHomeomorph.halfSpaceChart` of charts satisfying
`OpenPartialHomeomorph.IsExtendTransChart` for `C^m`, is a `C^m` manifold with boundary. -/
theorem isManifold_of_forall_mem_atlas_halfSpaceChart {m : ℕ∞ω} {n : ℕ} {s : Set M}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) s]
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) :
    IsManifold (𝓡∂ (n + 1)) m s :=
  isManifold_of_forall_mem_atlas_rangeChart (forall_mem_atlas_rangeChart_of_halfSpaceChart h)

variable {m : ℕ∞ω} {n : ℕ} {s : Set M} [ChartedSpace (EuclideanHalfSpace (n + 1)) s]

/-- **The inclusion of a regular domain is smooth.** If every chart of a charted space on a subset
`s` of `M`, modelled on the half-space `EuclideanHalfSpace (n + 1)`, is a half-space restriction of
a chart satisfying `OpenPartialHomeomorph.IsExtendTransChart` for `C^m`, then the inclusion
`s → M` is `C^m`, also at the boundary points of `s`. -/
theorem contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) :
    ContMDiff (𝓡∂ (n + 1)) I m (Subtype.val : s → M) :=
  contMDiff_subtypeVal_of_forall_mem_atlas_rangeChart
    (forall_mem_atlas_rangeChart_of_halfSpaceChart h)

/-- In an atlas of half-space restrictions, the preferred extended chart agrees near its
centre with an ambient chart whose forward and inverse maps are both of class `C^m`. -/
theorem exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) (x : s) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))),
      ContMDiffOn I (𝓡 (n + 1)) m e e.source ∧ ContMDiffOn (𝓡 (n + 1)) I m e.symm e.target ∧
        (x : M) ∈ e.source ∧ (e ∘ Subtype.val : s → _) =ᶠ[nhds x] extChartAt (𝓡∂ (n + 1)) x :=
  exists_eventuallyEq_extChartAt_of_forall_mem_atlas_rangeChart
    (forall_mem_atlas_rangeChart_of_halfSpaceChart h) x

/-- **Maps into a regular domain.** Under the hypotheses of
`TauCeti.contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart`, a map `g` into `s` is `C^k`,
`k ≤ m`, within a set `t` at a point exactly when its composite with the inclusion `s → M` is, also
at the points that `g` sends to the boundary of `s`. -/
theorem contMDiffWithinAt_subtypeVal_comp_iff_of_forall_mem_atlas_halfSpaceChart
    {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] {k : ℕ∞ω}
    (hk : k ≤ m)
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x)
    {g : X → s} {t : Set X} {y : X} :
    ContMDiffWithinAt J I k (Subtype.val ∘ g) t y ↔
      ContMDiffWithinAt J (𝓡∂ (n + 1)) k g t y := by
  refine ⟨fun hg ↦ ?_, fun hg ↦
    ((contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart h (g y)).of_le
      hk).comp_contMDiffWithinAt y hg⟩
  obtain ⟨e, hc, -, hx, heq⟩ := exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart
    h (g y)
  have hcont : ContinuousWithinAt g t y :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hg.continuousWithinAt
  -- Near `y`, the reading of `g` in the preferred chart of `s` is the ambient chart after `g`.
  have he : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k e (g y) :=
    (hc.contMDiffAt (e.open_source.mem_nhds hx)).of_le hk
  have hev : extChartAt (𝓡∂ (n + 1)) (g y) ∘ g =ᶠ[nhdsWithin y t] e ∘ (Subtype.val ∘ g) :=
    (hcont.tendsto.eventually heq).mono fun _ hw ↦ hw.symm
  exact contMDiffWithinAt_iff_target.2 ⟨hcont,
    (he.comp_contMDiffWithinAt y hg).congr_of_eventuallyEq hev heq.eq_of_nhds.symm⟩

/-- **The inclusion of a regular domain has invertible derivative.** Under the hypotheses of
`TauCeti.contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart` with `m ≠ 0`, and when `M` is
modelled on a space of dimension `n + 1`, the manifold derivative of the inclusion `s → M` is
invertible at every point of `s`, including the boundary points, where the inclusion is not a
local diffeomorphism. -/
theorem isInvertible_mfderiv_subtypeVal_of_forall_mem_atlas_halfSpaceChart
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n + 1) (hm : m ≠ 0)
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) (x : s) :
    (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : s → M) x).IsInvertible := by
  obtain ⟨e, hc, -, hx, heq⟩ := exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart
    h x
  -- The ambient chart `e` composed with the inclusion is the extended chart of `s` near `x`,
  -- whose derivative at `x` is the identity.
  have he : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) e (x : M) :=
    (hc.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt hm
  have hcomp : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (e ∘ Subtype.val) x).IsInvertible := by
    have : IsManifold (𝓡∂ (n + 1)) 1 s :=
      have := isManifold_of_forall_mem_atlas_halfSpaceChart h
      IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.2 hm)
    rw [heq.mfderiv_eq, mfderiv_extChartAt_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  exact (isInvertible_mfderiv_of_isInvertible_mfderiv_comp
    (by rw [finrank_euclideanSpace_fin, hn]) he
    ((contMDiff_subtypeVal_of_forall_mem_atlas_halfSpaceChart h x).mdifferentiableAt hm)
    hcomp).1

end IsManifold

end TauCeti
