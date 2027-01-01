/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The interior of a manifold with corners is a manifold without boundary

Let `M` be a charted space modelled with corners, through `I : H → E`, on a finite-dimensional
space `E`: for instance a topological manifold with boundary (the half-space model `𝓡∂ n`) or
with corners (the quadrant model `𝓡c n`). Its interior `I.interior M` is open
(`ModelWithCorners.isOpen_interior_of_finiteDimensional`), and this file makes it a charted space
modelled on the vector space `E` itself, so a manifold without boundary
(`ModelWithCorners.instChartedSpaceInterior`).

A chart `e` of `M` gives a chart `e.interiorExtend I` of the interior: the extended chart
`x ↦ I (e x)` restricted to the interior points. It is defined on all the interior points of the
source of `e` (`OpenPartialHomeomorph.interiorExtend_source`), because every chart, in the atlas or
not, reads an interior point in the interior of the range of `I`. That is the topological
invariance of the boundary, proved by invariance of domain, so no smoothness of the transition maps
is needed. Its target is the open set `I.symm ⁻¹' e.target ∩ interior (range I)` of `E`
(`OpenPartialHomeomorph.interiorExtend_target`). If `M` is a `C^n` manifold, so is its interior,
now modelled on `𝓘(𝕜, E)` (`ModelWithCorners.instIsManifoldInterior`): its transition maps are
those of `M` read on the interior of the range of `I`.

The point of the construction is that the interior of a compact topological manifold `X` with
boundary or with corners is a boundaryless manifold, open in `X` with complement the boundary
(`ModelWithCorners.range_subtypeVal_interior`). So an orientation of the interior, in the sense
of `TauCeti.HomologicalOrientation`, together with a collar of the boundary, gives the fundamental
class `[X, ∂X]` of `X` relative to its boundary
(`TauCeti.HomologicalOrientation.fundamentalClassRel`).

For a manifold `M` that is already boundaryless as a `C¹` manifold,
`TauCeti.BoundarylessModel.interiorChartedSpace` puts charts in `E` on a copy of all of `M`; here
`M` may have boundary, only its interior carries charts in `E`, and no smoothness is assumed.

## Main definitions

* `OpenPartialHomeomorph.interiorExtend`: the chart of the interior given by a chart of `M`.
* `ModelWithCorners.interiorOpensInclusion`: the inclusion of the interior of an open subset of
  `M` into the interior of `M`, an open embedding
  (`ModelWithCorners.isOpenEmbedding_interiorOpensInclusion`).
* `ModelWithCorners.instChartedSpaceInterior`: the interior of `M` as a charted space modelled
  on `E`.

## Main results

* `OpenPartialHomeomorph.interiorExtend_source`, `OpenPartialHomeomorph.interiorExtend_target`,
  `OpenPartialHomeomorph.coe_interiorExtend_symm_apply`: the source, target and inverse of the
  chart of the interior given by a chart of `M`.
* `ModelWithCorners.chartAt_interior`, `ModelWithCorners.coe_chartAt_interior_symm_apply`,
  `ModelWithCorners.mem_atlas_interior_iff`: the preferred charts, their inverses and the atlas of
  the interior.
* `ModelWithCorners.instIsManifoldInterior`: the interior of a `C^n` manifold with corners is a
  `C^n` manifold modelled on `E`.
* `ModelWithCorners.contMDiff_subtypeVal_interior`: its inclusion into `M` is `C^n`.
* `ModelWithCorners.contMDiffAt_comp_subtypeVal_interior_iff` and
  `ModelWithCorners.contMDiff_comp_subtypeVal_interior_iff`: a function has the same `C^n`
  regularity at and on the interior as its restriction to the interior.
* `ModelWithCorners.range_subtypeVal_interior`, `ModelWithCorners.compl_range_subtypeVal_interior`:
  the interior is the complement of the boundary.
* `ModelWithCorners.isPreconnected_interior_of_finiteDimensional`: the interior of a preconnected
  `M` is preconnected, with no smoothness assumption, by the topological invariance of the
  boundary.
* `ModelWithCorners.connectedSpace_interior`: the interior of a connected `M` is connected.
* `ModelWithCorners.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq`: near an interior point, a
  function on `M` and its restriction to the interior have the same coordinate expression.
* `ModelWithCorners.hasMFDerivWithinAt_subtypeVal_comp_iff`,
  `ModelWithCorners.hasMFDerivAt_subtypeVal_comp_iff`: a map into the interior has the same
  derivatives as a map into `M`, since the charts of the interior are those of `M`.
* `ModelWithCorners.mfderiv_subtypeVal_interior`: the differential of the inclusion is the identity
  of `E`.
* `ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior`: the inclusion of the interior is a
  `C^n` local diffeomorphism.
* `ModelWithCorners.hasMFDerivAt_comp_subtypeVal_interior_iff` and
  `ModelWithCorners.mfderiv_comp_subtypeVal_interior`: a map out of `M` and its restriction to the
  interior have the same differential at every interior point.
* `ContMDiffOn.isLocalDiffeomorph_comp_subtypeVal_interior`: a map that is `C^n` on the interior,
  `1 ≤ n`, with invertible differential at every interior point is a local diffeomorphism on the
  interior.
* `ContMDiff.extend_one_of_mulTSupport_subset_interior`: extension by one of a map that is `C^n`
  on the interior is `C^n` when its multiplicative topological support stays in the interior, with
  additive version `ContMDiff.extend_zero_of_tsupport_subset_interior`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 1, manifolds with boundary: the interior of a manifold with boundary is an open
  submanifold without boundary.
-/

public section

noncomputable section

open Set Topology TopologicalSpace

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  [TopologicalSpace M] [ChartedSpace H M]

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M H) [Nonempty (I.interior M)]

/-- **The chart of the interior given by a chart of `M`.** For a chart `e` of a charted space `M`
modelled with corners on a finite-dimensional space `E`, the extended chart `x ↦ I (e x)`
restricted to the interior of `M`, as an open partial homeomorphism to `E`. Its source is the set
of all interior points of the source of `e` (`OpenPartialHomeomorph.interiorExtend_source`), and
its target is the open set `I.symm ⁻¹' e.target ∩ interior (range I)`
(`OpenPartialHomeomorph.interiorExtend_target`). -/
def interiorExtend : OpenPartialHomeomorph (I.interior M) E :=
  ((I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val).trans (e.trans I.interiorChart)

/-- The chart of the interior given by `e` is the extended chart of `e`. -/
@[simp, mfld_simps]
theorem interiorExtend_apply (x : I.interior M) : e.interiorExtend I x = I (e x) := by
  simp only [interiorExtend, coe_trans, Function.comp_apply, ModelWithCorners.interiorChart_coe,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

/-- The chart of the interior given by `e` is defined at every interior point of the source of
`e`: every chart reads an interior point in the interior of the range of `I`. -/
@[simp, mfld_simps]
theorem interiorExtend_source : (e.interiorExtend I).source = Subtype.val ⁻¹' e.source := by
  ext x
  simp only [interiorExtend, trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, ModelWithCorners.interiorChart_source,
    mem_inter_iff, mem_univ, mem_preimage, true_and, and_iff_left_iff_imp]
  exact fun hx ↦ (I.isInteriorPoint_iff_mem_interior_range_of_finiteDimensional hx).1 x.property

/-- The target of the chart of the interior given by `e` is the set of points of the interior of
the range of `I` whose coordinates lie in the target of `e`. -/
@[simp, mfld_simps]
theorem interiorExtend_target :
    (e.interiorExtend I).target = I.symm ⁻¹' e.target ∩ interior (range I) := by
  ext v
  simp only [interiorExtend, trans_target, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Subtype.range_coe_subtype, ModelWithCorners.interiorChart_target,
    ModelWithCorners.interiorChart_coe_symm, trans_symm_eq_symm_trans_symm, coe_trans,
    Function.comp_apply, mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨⟨hv, he⟩, _⟩ ↦ ⟨he, hv⟩, fun ⟨he, hv⟩ ↦ ⟨⟨hv, he⟩, ?_⟩⟩
  -- The point `e.symm (I.symm v)` of the source of `e` is read by `e` at `v`, an interior point
  -- of the range of `I`, so it is an interior point of `M`.
  refine (I.isInteriorPoint_iff_mem_interior_range_of_finiteDimensional (e.map_target he)).2 ?_
  rwa [e.right_inv he, I.right_inv (interior_subset hv)]

/-- The inverse of the chart of the interior given by `e` is the inverse of the extended chart of
`e`. -/
theorem coe_interiorExtend_symm_apply {v : E} (hv : v ∈ (e.interiorExtend I).target) :
    ((e.interiorExtend I).symm v : M) = e.symm (I.symm v) := by
  have h := (e.interiorExtend I).right_inv hv
  rw [interiorExtend_apply] at h
  have hsrc : ((e.interiorExtend I).symm v : M) ∈ e.source := by
    have := (e.interiorExtend I).map_target hv
    rwa [interiorExtend_source] at this
  rw [← e.left_inv hsrc, ← I.left_inv (e _), h]

end OpenPartialHomeomorph

namespace ModelWithCorners

/-- **The interior of a manifold with corners is a manifold without boundary.** The interior of a
charted space modelled with corners on a finite-dimensional space `E` is a charted space modelled
on `E`: its charts are the restrictions of the extended charts of `M` to the interior points
(`OpenPartialHomeomorph.interiorExtend`). -/
instance instChartedSpaceInterior : ChartedSpace E (I.interior M) where
  atlas := {f | ∃ (_ : Nonempty (I.interior M)) (e : OpenPartialHomeomorph M H),
    e ∈ atlas H M ∧ f = e.interiorExtend I}
  chartAt x :=
    have : Nonempty (I.interior M) := ⟨x⟩
    (chartAt H (x : M)).interiorExtend I
  mem_chart_source x := by
    have : Nonempty (I.interior M) := ⟨x⟩
    simp only [OpenPartialHomeomorph.interiorExtend_source, mem_preimage, mem_chart_source]
  chart_mem_atlas x := ⟨⟨x⟩, _, chart_mem_atlas H _, rfl⟩

/-- The preferred chart of the interior at `x` is the chart of the interior given by the preferred
chart of `M` at `x`. -/
theorem chartAt_interior (x : I.interior M) :
    have : Nonempty (I.interior M) := ⟨x⟩
    chartAt E x = (chartAt H (x : M)).interiorExtend I :=
  (rfl)

/-- The preferred chart of the interior at `x` is the extended preferred chart of `M` at `x`. -/
@[simp, mfld_simps]
theorem chartAt_interior_apply (x y : I.interior M) :
    chartAt E x y = I (chartAt H (x : M) y) := by
  have : Nonempty (I.interior M) := ⟨x⟩
  exact (chartAt H (x : M)).interiorExtend_apply I y

/-- The preferred chart of the interior at `x` is defined at every interior point of the source
of the preferred chart of `M` at `x`. -/
@[simp, mfld_simps]
theorem chartAt_interior_source (x : I.interior M) :
    (chartAt E x).source = Subtype.val ⁻¹' (chartAt H (x : M)).source := by
  have : Nonempty (I.interior M) := ⟨x⟩
  rw [chartAt_interior, OpenPartialHomeomorph.interiorExtend_source]

/-- The target of the preferred chart of the interior at `x`. -/
@[simp, mfld_simps]
theorem chartAt_interior_target (x : I.interior M) :
    (chartAt E x).target = I.symm ⁻¹' (chartAt H (x : M)).target ∩ interior (range I) := by
  have : Nonempty (I.interior M) := ⟨x⟩
  rw [chartAt_interior, OpenPartialHomeomorph.interiorExtend_target]

/-- The inverse of the preferred chart of the interior at `x` is the inverse of the extended
preferred chart of `M` at `x`. -/
theorem coe_chartAt_interior_symm_apply (x : I.interior M) {v : E}
    (hv : v ∈ (chartAt E x).target) :
    ((chartAt E x).symm v : M) = (chartAt H (x : M)).symm (I.symm v) := by
  have : Nonempty (I.interior M) := ⟨x⟩
  exact (chartAt H (x : M)).coe_interiorExtend_symm_apply I hv

/-- The charts of the atlas of the interior are the charts of the interior given by the charts of
the atlas of `M`. -/
theorem mem_atlas_interior_iff [Nonempty (I.interior M)]
    {f : OpenPartialHomeomorph (I.interior M) E} :
    f ∈ atlas E (I.interior M) ↔ ∃ e ∈ atlas H M, f = e.interiorExtend I :=
  ⟨fun ⟨_, e, he, hf⟩ ↦ ⟨e, he, hf⟩, fun ⟨e, he, hf⟩ ↦ ⟨inferInstance, e, he, hf⟩⟩

/-- **The interior of a `C^n` manifold with corners is a `C^n` manifold**, modelled on the vector
space `E` with its trivial model with corners. A transition map of the interior is a transition
map of `M` read on the interior of the range of `I`. -/
instance instIsManifoldInterior {n : WithTop ℕ∞} [IsManifold I n M] :
    IsManifold 𝓘(𝕜, E) n (I.interior M) := by
  refine isManifold_of_contDiffOn _ _ _ fun f f' hf hf' ↦ ?_
  obtain ⟨_, e, he, rfl⟩ := hf
  obtain ⟨_, e', he', rfl⟩ := hf'
  -- The transition map `e.symm ≫ₕ e'` of `M` is `C^n` in the coordinates of `I`.
  have hG := (mem_groupoid_of_pregroupoid.1
    (StructureGroupoid.compatible (contDiffGroupoid n I) he he')).1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.id_comp, Function.comp_id, preimage_id, inter_univ]
  have hsrc {v : E} (hv : v ∈ ((e.interiorExtend I).symm ≫ₕ e'.interiorExtend I).source) :
      I.symm v ∈ e.target ∧ v ∈ interior (range I) ∧ e.symm (I.symm v) ∈ e'.source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.interiorExtend_target, OpenPartialHomeomorph.interiorExtend_source,
      mem_inter_iff, mem_preimage] at hv
    rw [OpenPartialHomeomorph.coe_interiorExtend_symm_apply I e (by simpa using hv.1)] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  refine (hG.mono fun v hv ↦ ?_).congr fun v hv ↦ ?_
  · obtain ⟨h₁, h₂, h₃⟩ := hsrc hv
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨⟨h₁, h₃⟩, interior_subset h₂⟩
  · obtain ⟨h₁, h₂, -⟩ := hsrc hv
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.interiorExtend_apply]
    rw [OpenPartialHomeomorph.coe_interiorExtend_symm_apply I e (by simpa using And.intro h₁ h₂)]

/-- **The inclusion of the interior is smooth.** For every `n`, the inclusion of the interior of
`M`, with its charts in `E`, into `M` is `C^n`: read in the preferred charts it is the identity
of `E` near each point. No smoothness of `M` is needed. -/
theorem contMDiff_subtypeVal_interior {n : WithTop ℕ∞} :
    ContMDiff 𝓘(𝕜, E) I n (Subtype.val : I.interior M → M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtypeVal.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  have hx : extChartAt 𝓘(𝕜, E) x x ∈ (chartAt E x).target := by
    simpa using (chartAt E x).map_source (mem_chart_source E x)
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_target.mem_nhds hx] with v hv
  -- On the target of the chart of the interior, its inverse is the inverse of the extended chart
  -- of `M` at `x`, which the extended chart of `M` at `x` undoes.
  have hv' := hv
  rw [chartAt_interior_target] at hv'
  simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq]
  rw [coe_chartAt_interior_symm_apply I x hv, (chartAt H (x : M)).right_inv hv'.1,
    I.right_inv (interior_subset hv'.2)]

omit [FiniteDimensional 𝕜 E] in
/-- The interior of `M` is the complement of its boundary. -/
theorem range_subtypeVal_interior :
    range (Subtype.val : I.interior M → M) = (range (Subtype.val : I.boundary M → M))ᶜ := by
  rw [Subtype.range_coe, Subtype.range_coe, compl_boundary]

omit [FiniteDimensional 𝕜 E] in
/-- The boundary of `M` is the complement of the range of the inclusion of its interior. -/
theorem compl_range_subtypeVal_interior :
    (range (Subtype.val : I.interior M → M))ᶜ = I.boundary M := by
  rw [Subtype.range_coe, compl_interior]

/-- **The interior of a preconnected topological manifold with corners is preconnected.** On a
charted space modelled with corners on a finite-dimensional space, no smoothness is needed: every
chart detects interior points, by the topological invariance of the boundary. -/
theorem isPreconnected_interior_of_finiteDimensional [PreconnectedSpace M] :
    IsPreconnected (I.interior M) :=
  isPreconnected_interior_of_chart fun _ _ ↦
    I.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional

/-- **The interior of a connected topological manifold with corners is connected.** It is dense
(`ModelWithCorners.dense_interior_of_finiteDimensional`), hence nonempty, and preconnected
(`ModelWithCorners.isPreconnected_interior_of_finiteDimensional`). -/
instance connectedSpace_interior [ConnectedSpace M] : ConnectedSpace (I.interior M) :=
  isConnected_iff_connectedSpace.1
    ⟨(I.dense_interior_of_finiteDimensional (M := M)).nonempty,
      I.isPreconnected_interior_of_finiteDimensional⟩

/-! ### Derivatives of maps into the interior -/

section Derivative

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The extended preferred chart of the interior at `x` is the extended preferred chart of `M` at
`x`, read on the interior. -/
theorem extChartAt_interior_apply (x y : I.interior M) :
    extChartAt 𝓘(𝕜, E) x y = extChartAt I (x : M) y := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
    chartAt_interior_apply]

/-- Near the chart image of an interior point `x`, the coordinate expression of the restriction
`f ∘ (↑)` of a function `f` on `M` in the preferred chart of the interior is that of `f` in the
preferred extended chart of `M`. -/
theorem comp_subtypeVal_comp_extChartAt_symm_eventuallyEq {α : Type*} (f : M → α)
    (x : I.interior M) :
    (f ∘ Subtype.val) ∘ (extChartAt 𝓘(𝕜, E) x).symm =ᶠ[𝓝 (extChartAt 𝓘(𝕜, E) x x)]
      f ∘ (extChartAt I (x : M)).symm := by
  have hx : extChartAt 𝓘(𝕜, E) x x ∈ (chartAt E x).target := by
    simpa using (chartAt E x).map_source (mem_chart_source E x)
  filter_upwards [(chartAt E x).open_target.mem_nhds hx] with v hv
  simp only [Function.comp_apply, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, id_eq]
  rw [I.coe_chartAt_interior_symm_apply x hv]

/-- A function on `M` is `C^n` at an interior point exactly when its restriction to the interior
is `C^n` there. No manifold regularity is needed. -/
theorem contMDiffAt_comp_subtypeVal_interior_iff {n : WithTop ℕ∞} {f : M → N}
    {x : I.interior M} :
    ContMDiffAt 𝓘(𝕜, E) J n (f ∘ Subtype.val) x ↔ ContMDiffAt I J n f x := by
  rw [contMDiffAt_iff_source, contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, I.extChartAt_interior_apply]
  have hr : range I ∈ 𝓝 (extChartAt I (x : M) x) :=
    range_mem_nhds_isInteriorPoint x.property
  have heq := I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x
  rw [I.extChartAt_interior_apply] at heq
  constructor
  · intro h
    exact (h.congr_of_eventuallyEq heq.symm).contMDiffWithinAt
  · intro h
    exact (h.contMDiffAt hr).congr_of_eventuallyEq heq

/-- A function on `M` is `C^n` on the interior exactly when its restriction to the interior is
`C^n`. No manifold regularity is needed. -/
theorem contMDiff_comp_subtypeVal_interior_iff {n : WithTop ℕ∞} {f : M → N} :
    ContMDiff 𝓘(𝕜, E) J n (f ∘ (Subtype.val : I.interior M → M)) ↔
      ContMDiffOn I J n f (I.interior M) := by
  constructor
  · intro hf x hx
    exact ((I.contMDiffAt_comp_subtypeVal_interior_iff (J := J) (n := n)
      (f := f) (x := ⟨x, hx⟩)).1 (hf ⟨x, hx⟩)).contMDiffWithinAt
  · intro hf x
    apply (I.contMDiffAt_comp_subtypeVal_interior_iff (J := J) (n := n) (f := f)).2
    exact (hf x x.property).contMDiffAt
      ((I.isOpen_interior_of_finiteDimensional M).mem_nhds x.property)

/-- A map into the interior and its composite with the inclusion into `M` are written alike in
the extended preferred charts. -/
theorem writtenInExtChartAt_subtypeVal_comp (f : N → I.interior M) (x : N) :
    writtenInExtChartAt J I x (Subtype.val ∘ f) = writtenInExtChartAt J 𝓘(𝕜, E) x f := by
  funext v
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_interior_apply]

/-- **Derivatives of maps into the interior.** A map `f` into the interior of `M` has derivative
`f'` within `s` at `x` if and only if its composite with the inclusion into `M` does: the charts of
the interior are the extended charts of `M`, and both tangent spaces are `E`. -/
theorem hasMFDerivWithinAt_subtypeVal_comp_iff {f : N → I.interior M} {s : Set N} {x : N}
    {f' : TangentSpace J x →L[𝕜] E} :
    HasMFDerivWithinAt J I (Subtype.val ∘ f) s x f' ↔ HasMFDerivWithinAt J 𝓘(𝕜, E) f s x f' := by
  simp only [HasMFDerivWithinAt, writtenInExtChartAt_subtypeVal_comp,
    ← IsInducing.subtypeVal.continuousWithinAt_iff]
  -- The two sides differ only in the casts `tangentSpaceCastModel I` and
  -- `tangentSpaceCastModel 𝓘(𝕜, E)` of the tangent space at `f x` to `E`, both the identity.
  exact Iff.rfl

/-- A map `f` into the interior of `M` has derivative `f'` at `x` if and only if its composite
with the inclusion into `M` does. -/
theorem hasMFDerivAt_subtypeVal_comp_iff {f : N → I.interior M} {x : N}
    {f' : TangentSpace J x →L[𝕜] E} :
    HasMFDerivAt J I (Subtype.val ∘ f) x f' ↔ HasMFDerivAt J 𝓘(𝕜, E) f x f' :=
  hasMFDerivWithinAt_univ.symm.trans ((hasMFDerivWithinAt_subtypeVal_comp_iff I).trans
    hasMFDerivWithinAt_univ)

/-- The inclusion of the interior has the identity of `E` as its derivative. -/
theorem hasMFDerivAt_subtypeVal_interior (x : I.interior M) :
    HasMFDerivAt 𝓘(𝕜, E) I (Subtype.val : I.interior M → M) x (ContinuousLinearMap.id 𝕜 E) :=
  (hasMFDerivAt_subtypeVal_comp_iff (f := id)).2 (hasMFDerivAt_id x)

/-- The differential of the inclusion of the interior is the identity of `E`. -/
@[simp]
theorem mfderiv_subtypeVal_interior (x : I.interior M) :
    mfderiv 𝓘(𝕜, E) I (Subtype.val : I.interior M → M) x = ContinuousLinearMap.id 𝕜 E :=
  (I.hasMFDerivAt_subtypeVal_interior x).mfderiv

/-- **The inclusion of the interior is a local diffeomorphism.** For a `C^n` manifold with
corners `M`, the inclusion of its interior, with its charts in `E`, is a `C^n` local
diffeomorphism: read in the extended preferred charts it is the identity of `E` near each point. -/
theorem isLocalDiffeomorph_subtypeVal_interior {n : WithTop ℕ∞} [IsManifold I n M] :
    IsLocalDiffeomorph 𝓘(𝕜, E) I n (Subtype.val : I.interior M → M) := by
  intro x
  have hx : extChartAt 𝓘(𝕜, E) x x ∈ (extChartAt 𝓘(𝕜, E) x).target := mem_extChartAt_target x
  refine TauCeti.isLocalDiffeomorphAt_of_writtenInExtChartAt
    BoundarylessManifold.isInteriorPoint x.property continuous_subtypeVal.continuousAt ?_
  have h := I.writtenInExtChartAt_subtypeVal_comp (J := 𝓘(𝕜, E)) id x
  rw [Function.comp_id] at h
  rw [h]
  refine ((Diffeomorph.refl 𝓘(𝕜, E) E n).isLocalDiffeomorph _).congr_of_eventuallyEq ?_
  -- Near the chart image of `x`, the chart at `x` undoes its inverse.
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(𝕜, E)) x).mem_nhds hx] with v hv
  exact (extChartAt 𝓘(𝕜, E) x).right_inv hv

/-- Extension by one of a function `g` that is `C^n` on the interior is `C^n` when its
multiplicative topological support stays in the interior. -/
@[to_additive /-- Extension by zero of a function `g` that is `C^n` on the interior is `C^n` when
its topological support stays in the interior. -/]
theorem _root_.ContMDiff.extend_one_of_mulTSupport_subset_interior {n : WithTop ℕ∞}
    [One N] {g : I.interior M → N}
    (hg : ContMDiff 𝓘(𝕜, E) J n g) (hs : mulTSupport (Subtype.val.extend g 1) ⊆ I.interior M) :
    ContMDiff I J n (Subtype.val.extend g 1) := by
  apply contMDiff_of_mulTSupport
  intro x hxT
  let xi : I.interior M := ⟨x, hs hxT⟩
  apply (I.contMDiffAt_comp_subtypeVal_interior_iff (J := J) (n := n)
    (f := Subtype.val.extend g 1) (x := xi)).1
  rw [Function.extend_comp Subtype.val_injective]
  exact hg.contMDiffAt

/-- **Derivatives of maps out of the interior.** The restriction of a map `f` out of `M` to the
interior of `M` has derivative `f'` at `x` if and only if `f` does. The charts of `M` need not be
differentiably compatible. -/
theorem hasMFDerivAt_comp_subtypeVal_interior_iff {f : M → N} {x : I.interior M}
    {f' : E →L[𝕜] TangentSpace J (f x)} :
    HasMFDerivAt 𝓘(𝕜, E) J (f ∘ (Subtype.val : I.interior M → M)) x f' ↔
      HasMFDerivAt I J f x f' := by
  have hx : extChartAt 𝓘(𝕜, E) x x = extChartAt I (x : M) x := I.extChartAt_interior_apply x x
  have hrange : range I ∈ 𝓝 (extChartAt I (x : M) x) := range_mem_nhds_isInteriorPoint x.property
  have hwritten : writtenInExtChartAt 𝓘(𝕜, E) J x (f ∘ (Subtype.val : I.interior M → M))
      =ᶠ[𝓝 (extChartAt I (x : M) x)] writtenInExtChartAt I J (x : M) f :=
    hx ▸ I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq (extChartAt J (f x) ∘ f) x
  refine and_congr
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal.continuousAt_iff ?_
  rw [hx, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ,
    hwritten.hasFDerivAt_iff]
  -- The two sides differ only in the casts `tangentSpaceCastModel`, all the identity.
  exact ⟨HasFDerivAt.hasFDerivWithinAt, fun h ↦ h.hasFDerivAt hrange⟩

/-- The restriction of a map `f` out of `M` to the interior of `M` has the same differential as `f`.
No differentiability of `f` is assumed. -/
@[simp]
theorem mfderiv_comp_subtypeVal_interior (f : M → N) (x : I.interior M) :
    mfderiv 𝓘(𝕜, E) J (f ∘ (Subtype.val : I.interior M → M)) x = mfderiv I J f x := by
  by_cases h : MDifferentiableAt I J f x
  · exact (I.hasMFDerivAt_comp_subtypeVal_interior_iff.2 h.hasMFDerivAt).mfderiv
  · have h0 : ¬ MDifferentiableAt 𝓘(𝕜, E) J (f ∘ (Subtype.val : I.interior M → M)) x := fun h' ↦
      h (I.hasMFDerivAt_comp_subtypeVal_interior_iff.1 h'.hasMFDerivAt).mdifferentiableAt
    exact (mfderiv_zero_of_not_mdifferentiableAt h0).trans
      (mfderiv_zero_of_not_mdifferentiableAt h).symm

end Derivative

section InverseFunction

variable {𝕂 : Type*} [RCLike 𝕂] {E₁ H₁ M₁ F₁ G₁ N₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace 𝕂 E₁] [FiniteDimensional 𝕂 E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕂 E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [NormedAddCommGroup F₁] [NormedSpace 𝕂 F₁]
  [TopologicalSpace G₁] {J₁ : ModelWithCorners 𝕂 F₁ G₁} [TopologicalSpace N₁] [ChartedSpace G₁ N₁]
  {n : WithTop ℕ∞}

/-- **The inverse function theorem on the interior.** A map `f` out of a manifold with corners `M`
that is `C^n`, `1 ≤ n`, on the interior of `M` and whose differential is invertible at every
interior point restricts to a `C^n` local diffeomorphism on the interior of `M`, with its charts in
the model vector space. -/
theorem _root_.ContMDiffOn.isLocalDiffeomorph_comp_subtypeVal_interior
    [IsManifold I₁ n M₁] [IsManifold J₁ n N₁]
    {f : M₁ → N₁} (hf : ContMDiffOn I₁ J₁ n f (I₁.interior M₁)) (hn : 1 ≤ n)
    (hd : ∀ x ∈ I₁.interior M₁, (mfderiv I₁ J₁ f x).IsInvertible) :
    IsLocalDiffeomorph 𝓘(𝕂, E₁) J₁ n (f ∘ (Subtype.val : I₁.interior M₁ → M₁)) := fun x ↦ by
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace 𝕂 E₁
  obtain ⟨e, he⟩ := hd x.val x.property
  exact (I₁.isLocalDiffeomorph_subtypeVal_interior x).comp _ _
    (TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hf (I₁.isOpen_interior_of_finiteDimensional M₁)
      x.property x.property hn he)

end InverseFunction

/-! ### Interiors of open subsets -/

/-- The inclusion of the interior of an open subset `u` of `M` into the interior of `M`: by
`ModelWithCorners.interior_open`, the interior of `u` is the preimage of the interior of `M`, and
the map is `Set.restrictPreimage` of the inclusion `u → M`. -/
def interiorOpensInclusion (u : Opens M) : I.interior u → I.interior M :=
  (I.interior M).restrictPreimage ((↑) : u → M) ∘ Homeomorph.setCongr I.interior_open

omit [FiniteDimensional 𝕜 E] in
@[simp]
theorem coe_interiorOpensInclusion (u : Opens M) (x : I.interior u) :
    (I.interiorOpensInclusion u x : M) = x.val.val :=
  (rfl)

omit [FiniteDimensional 𝕜 E] in
/-- The image of the interior of the open subset `u` in the interior of `M` consists of the
interior points of `M` that lie in `u`. -/
@[simp]
theorem range_interiorOpensInclusion (u : Opens M) :
    range (I.interiorOpensInclusion u) = (↑) ⁻¹' (u : Set M) := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    exact x.val.property
  · refine ⟨⟨⟨y, hy⟩, ?_⟩, rfl⟩
    rw [I.interior_open]
    exact y.property

omit [FiniteDimensional 𝕜 E] in
/-- The inclusion of the interior of an open subset into the interior is an open embedding. -/
theorem isOpenEmbedding_interiorOpensInclusion (u : Opens M) :
    IsOpenEmbedding (I.interiorOpensInclusion u) :=
  ((I.interior M).restrictPreimage_isOpenEmbedding u.isOpen.isOpenEmbedding_subtypeVal).comp
    (Homeomorph.setCongr I.interior_open).isOpenEmbedding

end ModelWithCorners
