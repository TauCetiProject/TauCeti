/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Recenter
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

-- Access the constructor body to supply its missing public computation rule, and the body of
-- `IsLocalDiffeomorphAt` to construct and destructure its witness.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The inverse function theorem for manifolds

Mathlib knows that a `C^n` local diffeomorphism has invertible differentials
(`IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`) and lists the converse as a TODO in
`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean`. This file proves that converse at interior
points of Banach manifolds: a map which is `C^n` on an open set, with `1 ≤ n`, and whose `mfderiv`
at a point of that set is a continuous linear equivalence, is a `C^n` local diffeomorphism there.

The interior-point form applies to maps between manifolds with boundary whenever the source point
lies away from the boundary; invertibility of the differential then forces its image to be an
interior point as well. On a boundaryless source manifold the source condition is automatic, even
when either ambient model has boundary, yielding the usual global criterion from invertibility of
every differential.

The file also records that maximal-atlas charts and their inverses are local diffeomorphisms, and
that being a local diffeomorphism at a point is an open condition: the partial diffeomorphism
witnessing it at one point witnesses it at every nearby point, and that a local diffeomorphism can
be cancelled on the right of a composite local diffeomorphism, and on the left when the remaining
right factor is continuous at the point. Conversely, an open partial homeomorphism to the model
space which is a local diffeomorphism on its source is a chart of the maximal atlas.

The extended-chart constructor lets maximal-atlas coordinates, including Frobenius flat charts,
serve as partial diffeomorphisms in constructions of local submanifolds. A partial
diffeomorphism of the model space read through it has explicit source and forward map
(`TauCeti.mem_extChartPartialDiffeomorph_trans_trans_symm_source`,
`TauCeti.extChartPartialDiffeomorph_trans_trans_symm_apply`).

## Main results

* `TauCeti.isLocalDiffeomorphAt_comp_extChartAt_symm_add`: a `C^n` map, `1 ≤ n`, from a manifold
  with a boundaryless model to a manifold modelled on a finite-dimensional space `E`, restricted to
  a chart slice parametrized by `E`, is a local diffeomorphism at the base point if its differential
  is injective along the slice.
* `IsLocalDiffeomorph.coe_diffeomorphOfBijective`: the associated global diffeomorphism
  has the original forward map.
* `OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas`: extend any maximal-atlas chart
  for a boundaryless model to a partial diffeomorphism onto the model vector space.
* `OpenPartialHomeomorph.centeredPartialDiffeomorph`: the same partial diffeomorphism, translated
  so that it sends a given point to `0`.
* `TauCeti.centeredChartAt`: the preferred chart at `x` of a boundaryless manifold, translated so
  that it sends `x` to `0`, as a partial diffeomorphism.
* `OpenPartialHomeomorph.toPartialDiffeomorph`: any maximal-atlas chart as a partial
  diffeomorphism onto its target in the model space.
* `TauCeti.extChartPartialDiffeomorph`: an extended chart restricted to the interior of its target,
  as a partial diffeomorphism onto an open subset of the model space.
* `TauCeti.exists_partialDiffeomorph_comp_extChartAt`: a diffeomorphism from the model space onto
  a normed space composed with an extended chart restricted to an open set, as a partial
  diffeomorphism with its derivative.
* `TauCeti.exists_mem_maximalAtlas_mfderiv_eq`: a coordinate change of the model space at the chart
  image of an interior point, read through the extended chart and translated to fix that image, is
  a chart of the maximal atlas, with the differential given by the chain rule.
* `TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`: an open partial homeomorphism between
  model spaces which is `C^n` in both directions, as a partial diffeomorphism.
* `PartialDiffeomorph.symm_apply_apply`: the inverse of a partial diffeomorphism undoes it on its
  source.
* `TauCeti.exists_norm_fderiv_comp_extend_symm_le_mul_norm_fderiv_comp_extChartAt_symm`: on a
  boundaryless manifold, Fréchet derivative norms of a map into a normed space read in any
  maximal-atlas chart are bounded by a multiple of those read in the preferred chart.
* `OpenPartialHomeomorph.exists_partialDiffeomorph_coe_eq_comp`: near an interior point, the
  extension `I ∘ e` of a chart `e` of the maximal atlas is a partial diffeomorphism to the model
  vector space.
* `TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`: the inverse function theorem for manifolds.
* `TauCeti.isLocalDiffeomorphAt_iff_exists_mfderiv_eq`: the resulting characterisation of
  `IsLocalDiffeomorphAt` at an interior point, for a map which is `C^n` on an open set.
* `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`: in equal finite dimensions, an injective
  differential suffices.
* `TauCeti.isLocalDiffeomorphAt_of_eqOn_comp`: if `Φ ∘ Ψ = κ` on an open set containing `x`,
  where `Ψ` is a local diffeomorphism at `x` and `κ` has injective differential there in equal
  finite dimensions, then `Φ` is a local diffeomorphism at `Ψ x`.
* `TauCeti.isLocalDiffeomorphAt_of_eqOn`: a map agreeing with a partial diffeomorphism on its
  source is a local diffeomorphism there.
* `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas`: a maximal-atlas chart is a
  local diffeomorphism at every point of its source.
* `OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas`: its inverse is a local
  diffeomorphism at every point of its target.
* `IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt`: conversely, an open partial
  homeomorphism to the model space which is a local diffeomorphism at every point of its source
  is a maximal-atlas chart.
* `PartialDiffeomorph.trans_mem_maximalAtlas`: a partial diffeomorphism followed by a
  maximal-atlas chart is a maximal-atlas chart.
* `PartialDiffeomorph.contDiffOn_comp_symm_of_contMDiffOn`: a `C^n` map `K : P × M → W` into a
  normed space, read through the inverse of a partial diffeomorphism `φ : M → V`, is `C^n`.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eventuallyEq`: a maximal-atlas chart pulls back
  along a local diffeomorphism to a maximal-atlas chart.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_extend_eventuallyEq`: the pulled back chart can
  be chosen with the same extended coordinates at the basepoint, so that `f` composed with the
  inverse extended chart agrees near that point with the inverse extended chart of the target.
* `IsLocalDiffeomorphAt.eventually`: being a local diffeomorphism at a point is an open
  condition.
* `IsLocalDiffeomorphAt.exists_mem_nhds_injOn`: a local diffeomorphism is locally injective.
* `Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`: a local diffeomorphism injective on a
  compact set is injective, and a local diffeomorphism, on an open neighbourhood of it.
* `IsLocalDiffeomorphAt.of_comp_right`: a map whose composite with a local diffeomorphism is a local
  diffeomorphism is itself one.
* `IsLocalDiffeomorphAt.comp_iff_right`: the resulting characterisation of local
  diffeomorphisms out of the target of a local diffeomorphism.
* `IsLocalDiffeomorphAt.of_comp_left`: a continuous map followed by a local diffeomorphism is a
  local diffeomorphism if the composite is one.
* `TauCeti.isLocalDiffeomorphAt_of_writtenInExtChartAt`: at an interior point with interior image,
  a continuous map whose extended-chart representative is a local diffeomorphism is one.
* `TauCeti.isLocalDiffeomorphAt_of_fderiv_eq`: the inverse function theorem in a Banach space, as a
  local diffeomorphism.
* `TauCeti.isLocalDiffeomorph_of_mfderiv_eq`: the global version.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 4.5 (the inverse
  function theorem for manifolds): a smooth map whose differential at a point is invertible is a
  local diffeomorphism near that point.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology

namespace OpenPartialHomeomorph

open Manifold
open scoped ContDiff

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M)

/-- A maximal-atlas chart for a boundaryless model, followed by the model, as a partial
diffeomorphism to the model vector space. -/
def toPartialDiffeomorphOfMemMaximalAtlas : PartialDiffeomorph I 𝓘(𝕜, E) M E n where
  toPartialEquiv := e.extend I
  open_source := e.isOpen_extend_source
  open_target := e.isOpen_extend_target
  contMDiffOn_toFun := by
    simpa only [OpenPartialHomeomorph.extend_source] using e.contMDiffOn_extend he
  contMDiffOn_invFun := by
    -- The field uses the inverse function, while the chart API uses the inverse partial map.
    change ContMDiffOn 𝓘(𝕜, E) I n (e.extend I).symm (e.extend I).target
    simpa only [OpenPartialHomeomorph.extend_target'] using contMDiffOn_extend_symm he

/-- Extending a maximal-atlas chart preserves its source. -/
@[simp]
theorem toPartialDiffeomorphOfMemMaximalAtlas_source :
    (e.toPartialDiffeomorphOfMemMaximalAtlas he).source = e.source := by
  -- Compute through the underlying extended chart; the constructor stays opaque to callers.
  change (e.extend I).source = _
  exact e.extend_source (I := I)

/-- The target of the extended chart is read through the inverse model. -/
@[simp]
theorem toPartialDiffeomorphOfMemMaximalAtlas_target :
    (e.toPartialDiffeomorphOfMemMaximalAtlas he).target = I.symm ⁻¹' e.target := by
  -- The constructor is opaque; expose its target projection for the chart target equation.
  change (e.extend I).target = _
  rw [OpenPartialHomeomorph.extend_target, I.range_eq_univ, inter_univ]

/-- The extended chart is the chart followed by the model. -/
theorem coe_toPartialDiffeomorphOfMemMaximalAtlas :
    ⇑(e.toPartialDiffeomorphOfMemMaximalAtlas he).toPartialEquiv = I ∘ e := by
  -- The constructor is opaque; expose its function projection for the chart evaluation rule.
  change ⇑(e.extend I) = _
  exact e.extend_coe (I := I)

/-- The extended maximal-atlas chart evaluates as the model applied to the original chart. -/
@[simp]
theorem toPartialDiffeomorphOfMemMaximalAtlas_apply (x : M) :
    e.toPartialDiffeomorphOfMemMaximalAtlas he x = I (e x) :=
  congrFun (e.extend_coe (I := I)) x

/-- The inverse extended chart is the inverse model followed by the inverse chart. -/
@[simp]
theorem toPartialDiffeomorphOfMemMaximalAtlas_symm_apply (v : E) :
    (e.toPartialDiffeomorphOfMemMaximalAtlas he).toPartialEquiv.symm v = e.symm (I.symm v) := by
  -- The constructor is opaque; expose its inverse field for the inverse evaluation rule.
  change (e.extend I).symm v = _
  exact congrFun (e.extend_coe_symm (I := I)) v

/-- The inverse partial diffeomorphism of the extended maximal-atlas chart is the inverse of the
extended chart. -/
theorem coe_toPartialDiffeomorphOfMemMaximalAtlas_symm :
    ⇑(e.toPartialDiffeomorphOfMemMaximalAtlas he).symm = (e.extend I).symm :=
  -- The constructor is opaque; its inverse field is the inverse of the extended chart.
  (rfl)

/-- A maximal-atlas chart `e` for a boundaryless model, extended to the model vector space and
centred at `x`: the extended chart recentred at `e.extend I x` with no linear part
(`PartialDiffeomorph.recenter`). It is the partial diffeomorphism
`y ↦ e.extend I y - e.extend I x` (`OpenPartialHomeomorph.centeredPartialDiffeomorph_apply`) with
source `e.source` (`OpenPartialHomeomorph.centeredPartialDiffeomorph_source`), and it sends `x` to
`0` (`OpenPartialHomeomorph.centeredPartialDiffeomorph_self`). -/
def centeredPartialDiffeomorph (x : M) : PartialDiffeomorph I 𝓘(𝕜, E) M E n :=
  (e.toPartialDiffeomorphOfMemMaximalAtlas he).recenter (e.extend I x) (.refl 𝕜 E)

/-- The centred chart is the extended chart minus its value at the centre. -/
@[simp]
theorem centeredPartialDiffeomorph_apply (x y : M) :
    e.centeredPartialDiffeomorph he x y = e.extend I y - e.extend I x := by
  simp only [centeredPartialDiffeomorph, PartialDiffeomorph.recenter_apply,
    ContinuousLinearEquiv.coe_refl', id_eq, toPartialDiffeomorphOfMemMaximalAtlas_apply,
    extend_coe, Function.comp_apply]

/-- The centred chart has the source of the chart. -/
@[simp]
theorem centeredPartialDiffeomorph_source (x : M) :
    (e.centeredPartialDiffeomorph he x).source = e.source := by
  rw [centeredPartialDiffeomorph, PartialDiffeomorph.recenter_source,
    toPartialDiffeomorphOfMemMaximalAtlas_source]

/-- The target of the centred chart is the target of the chart, read through the inverse model and
translated by the value of the extended chart at the centre. -/
@[simp]
theorem centeredPartialDiffeomorph_target (x : M) :
    (e.centeredPartialDiffeomorph he x).target = (· + e.extend I x) ⁻¹' (I.symm ⁻¹' e.target) := by
  simp only [centeredPartialDiffeomorph, PartialDiffeomorph.recenter_target,
    toPartialDiffeomorphOfMemMaximalAtlas_target, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.coe_refl', id_eq]

/-- The inverse of the centred chart undoes the translation, then the model and the chart. -/
@[simp]
theorem centeredPartialDiffeomorph_symm_apply (x : M) (v : E) :
    (e.centeredPartialDiffeomorph he x).toPartialEquiv.symm v =
      e.symm (I.symm (v + e.extend I x)) := by
  rw [centeredPartialDiffeomorph, PartialDiffeomorph.recenter_toPartialEquiv_symm_apply,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl', id_eq,
    toPartialDiffeomorphOfMemMaximalAtlas_symm_apply]

/-- The centred chart sends its centre to `0`. -/
theorem centeredPartialDiffeomorph_self (x : M) : e.centeredPartialDiffeomorph he x x = 0 := by
  rw [centeredPartialDiffeomorph_apply, sub_self]

end OpenPartialHomeomorph

namespace TauCeti

/-! ### The centred chart at a point -/

section CenteredChart

variable {𝕜 E H N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (J : ModelWithCorners 𝕜 E H) [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] (n : WithTop ℕ∞) [IsManifold J n N] (x : N)

/-- The preferred chart at `x` of a `C^n` manifold, translated so that it sends `x` to `0`, as a
`C^n` partial diffeomorphism. -/
def centeredChartAt : PartialDiffeomorph J 𝓘(𝕜, E) N E n :=
  (chartAt H x).centeredPartialDiffeomorph (IsManifold.chart_mem_maximalAtlas x) x

/-- The centred chart at `x` has the source of the preferred chart at `x`. -/
@[simp]
theorem centeredChartAt_source : (centeredChartAt J n x).source = (chartAt H x).source :=
  OpenPartialHomeomorph.centeredPartialDiffeomorph_source _ _ x

/-- The target of the centred chart at `x` is the target of the extended chart at `x`, translated
by the value of the extended chart at `x`. -/
@[simp]
theorem centeredChartAt_target :
    (centeredChartAt J n x).target = (· + extChartAt J x x) ⁻¹' (extChartAt J x).target := by
  rw [centeredChartAt, OpenPartialHomeomorph.centeredPartialDiffeomorph_target, extChartAt_target,
    J.range_eq_univ, inter_univ]
  rfl

/-- The centred chart at `x` is the extended chart at `x` minus its value at `x`. -/
@[simp]
theorem centeredChartAt_apply (y : N) :
    centeredChartAt J n x y = extChartAt J x y - extChartAt J x x :=
  OpenPartialHomeomorph.centeredPartialDiffeomorph_apply _ _ x y

/-- The inverse of the centred chart at `x` undoes the translation, then the extended chart. -/
@[simp]
theorem centeredChartAt_symm_apply (v : E) :
    (centeredChartAt J n x).toPartialEquiv.symm v = (extChartAt J x).symm (v + extChartAt J x x) :=
  OpenPartialHomeomorph.centeredPartialDiffeomorph_symm_apply _ _ x v

/-- The point `x` lies in the domain of the centred chart at `x`. -/
theorem mem_centeredChartAt_source : x ∈ (centeredChartAt J n x).source := by
  simp

/-- The centred chart at `x` sends `x` to `0`. -/
theorem centeredChartAt_self : centeredChartAt J n x x = 0 :=
  (chartAt H x).centeredPartialDiffeomorph_self _ x

/-- The origin lies in the image of the centred chart at `x`. -/
theorem zero_mem_centeredChartAt_target : (0 : E) ∈ (centeredChartAt J n x).target :=
  centeredChartAt_self J n x ▸ (centeredChartAt J n x).map_source (mem_centeredChartAt_source J n x)

/-- The inverse of the centred chart at `x` sends `0` to `x`. -/
theorem centeredChartAt_symm_zero : (centeredChartAt J n x).symm 0 = x :=
  (centeredChartAt_symm_apply J n x 0).trans (by rw [zero_add, extChartAt_to_inv])

end CenteredChart

section General

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The diffeomorphism associated to a bijective local diffeomorphism has the given forward map.
This computation rule lets callers use the constructor without unfolding its choice of inverse. -/
@[simp]
theorem _root_.IsLocalDiffeomorph.coe_diffeomorphOfBijective
    {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
    {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hf' : Function.Bijective f) :
    ⇑(hf.diffeomorphOfBijective hf') = f := by
  rfl

/-- The coordinate expression of a `C^n` local diffeomorphism at `x`, `n ≠ 0`, in the preferred
extended charts has invertible derivative at the chart image of `x`, when the source model is
boundaryless: this is `isInvertible_fderivWithin_writtenInExtChartAt`, read on the whole model
space. -/
theorem _root_.IsLocalDiffeomorphAt.isInvertible_fderiv_writtenInExtChartAt
    {I : ModelWithCorners 𝕂 E H} [I.Boundaryless] {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
    {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) :
    (fderiv 𝕂 (writtenInExtChartAt I J x f) (extChartAt I x x)).IsInvertible := by
  have h := isInvertible_fderivWithin_writtenInExtChartAt (hf.isInvertible_mfderiv hn)
  rwa [I.range_eq_univ, fderivWithin_univ] at h

section Charts

variable (I : ModelWithCorners 𝕂 E H) (n : WithTop ℕ∞) [IsManifold I n M]

/-- The extended chart at `x`, restricted to the interior of its target and regarded as a partial
diffeomorphism from `M` to the model space `E`. -/
def extChartPartialDiffeomorph (x : M) : PartialDiffeomorph I 𝓘(𝕂, E) M E n := by
  let chart := extChartAt I x
  let V := interior chart.target
  have hsource : IsOpen (chart.source ∩ chart ⁻¹' V) := by
    simpa only [chart, V] using
      isOpen_extChartAt_preimage' (I := I) x isOpen_interior
  let himage := PartialEquiv.IsImage.of_preimage_eq
    (e := chart) (s := chart ⁻¹' V) (t := V) rfl
  let ce := himage.restr
  have htarget : ce.target = V := by
    -- `ce` is exactly the restriction supplied by `himage`; expose it to use the named target
    -- equation instead of unfolding the `PartialEquiv` constructor.
    change himage.restr.target = V
    rw [PartialEquiv.IsImage.restr_target]
    exact inter_eq_right.2 interior_subset
  exact {
    toPartialEquiv := ce
    open_source := hsource
    open_target := htarget ▸ isOpen_interior
    contMDiffOn_toFun := by
      apply (contMDiffOn_extChartAt (I := I) (n := n) (x := x)).mono
      intro y hy
      simpa only [chart, extChartAt_source] using hy.1
    contMDiffOn_invFun :=
      (contMDiffOn_extChartAt_symm (I := I) x).mono fun _ hy => interior_subset hy.2
  }

private theorem extChartPartialDiffeomorph_toPartialEquiv (x : M) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv =
      (PartialEquiv.IsImage.of_preimage_eq
        (e := extChartAt I x)
        (s := (extChartAt I x) ⁻¹' interior (extChartAt I x).target)
        (t := interior (extChartAt I x).target) rfl).restr := (rfl)

/-- The source of the restricted extended chart consists of points in the original chart source
whose chart coordinates lie in the interior of the chart target. -/
theorem extChartPartialDiffeomorph_source (x : M) :
    (extChartPartialDiffeomorph I n x).source =
      (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_source]

/-- On a boundaryless model, the restricted extended chart has the source of the extended chart. -/
@[simp]
theorem extChartPartialDiffeomorph_source_of_boundaryless [I.Boundaryless] (x : M) :
    (extChartPartialDiffeomorph I n x).source = (extChartAt I x).source := by
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target x).interior_eq, inter_eq_left]
  exact (extChartAt I x).source_subset_preimage_target

/-- The center of the restricted extended chart belongs to its source exactly when it is an
interior point of the manifold. -/
@[simp]
theorem mem_extChartPartialDiffeomorph_source (x : M) :
    x ∈ (extChartPartialDiffeomorph I n x).source ↔ I.IsInteriorPoint x := by
  rw [extChartPartialDiffeomorph_source, mem_inter_iff, mem_preimage]
  simp only [mem_extChartAt_source, true_and]
  exact (ModelWithCorners.isInteriorPoint_iff (I := I)).symm

/-- On a boundaryless manifold every point lies in the source of its restricted extended chart. -/
@[simp high]
theorem mem_extChartPartialDiffeomorph_source_self [BoundarylessManifold I M] (x : M) :
    x ∈ (extChartPartialDiffeomorph I n x).source :=
  (mem_extChartPartialDiffeomorph_source I n x).2 BoundarylessManifold.isInteriorPoint

/-- The target of the restricted extended chart is the interior of the original chart target. -/
@[simp]
theorem extChartPartialDiffeomorph_target (x : M) :
    (extChartPartialDiffeomorph I n x).target = interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_target,
    inter_eq_right.2 interior_subset]

/-- On a boundaryless model, the restricted extended chart has the target of the extended chart.
This takes priority over `extChartPartialDiffeomorph_target`, so that `simp` puts the target in the
same form as `extChartPartialDiffeomorph_source_of_boundaryless` puts the source. -/
@[simp high]
theorem extChartPartialDiffeomorph_target_of_boundaryless [I.Boundaryless] (x : M) :
    (extChartPartialDiffeomorph I n x).target = (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_target, (isOpen_extChartAt_target x).interior_eq]

/-- The forward function of the restricted extended chart agrees with the original extended
chart. -/
@[simp]
theorem coe_extChartPartialDiffeomorph (x : M) :
    ⇑(extChartPartialDiffeomorph I n x) = extChartAt I x := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_apply]

/-- The inverse of the restricted extended chart agrees pointwise with the inverse extended
chart. -/
@[simp]
theorem extChartPartialDiffeomorph_symm_apply (x : M) (y : E) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv.symm y = (extChartAt I x).symm y := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_symm_apply]

variable {n} in
/-- A point lies in the source of a partial diffeomorphism `Θ` of the model space read through the
restricted extended chart at `x` exactly when it lies in the source of that chart, its coordinate
lies in the source of `Θ`, and the image of the coordinate under `Θ` lies in the interior of the
chart target. -/
theorem mem_extChartPartialDiffeomorph_trans_trans_symm_source (x : M)
    (Θ : PartialDiffeomorph 𝓘(𝕂, E) 𝓘(𝕂, E) E E n) {y : M} :
    y ∈ (((extChartPartialDiffeomorph I n x).trans Θ).trans
        (extChartPartialDiffeomorph I n x).symm).source ↔
      y ∈ (extChartPartialDiffeomorph I n x).source ∧ extChartAt I x y ∈ Θ.source ∧
        Θ (extChartAt I x y) ∈ interior (extChartAt I x).target := by
  simp only [PartialDiffeomorph.trans_source, PartialDiffeomorph.coe_trans,
    PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
    extChartPartialDiffeomorph_target, coe_extChartPartialDiffeomorph, mem_inter_iff, mem_preimage,
    Function.comp_apply, and_assoc]

variable {n} in
/-- A partial diffeomorphism `Θ` of the model space read through the restricted extended chart at
`x` sends `y` to the inverse chart applied to `Θ` of the coordinate of `y`. -/
theorem extChartPartialDiffeomorph_trans_trans_symm_apply (x : M)
    (Θ : PartialDiffeomorph 𝓘(𝕂, E) 𝓘(𝕂, E) E E n) (y : M) :
    (((extChartPartialDiffeomorph I n x).trans Θ).trans
        (extChartPartialDiffeomorph I n x).symm) y =
      (extChartAt I x).symm (Θ (extChartAt I x y)) := by
  rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_trans, Function.comp_apply,
    Function.comp_apply, coe_extChartPartialDiffeomorph,
    ← extChartPartialDiffeomorph_symm_apply I n x, ← PartialDiffeomorph.symm_toPartialEquiv]

/-- A diffeomorphism from the model space onto a normed space `F`, composed with the extended chart
at `x₀` restricted to the preimage of an open set `V₀` inside the interior of the chart target, is a
`C^n` partial diffeomorphism with source the restricted chart source, and its differential at a
point of the source is the differential of the diffeomorphism after that of the extended chart. -/
theorem exists_partialDiffeomorph_comp_extChartAt (x₀ : M) {V₀ : Set E} (hV₀ : IsOpen V₀)
    (hV₀W : V₀ ⊆ interior (extChartAt I x₀).target) (hn : 1 ≤ n)
    (Φ : E ≃ₘ^n⟮𝓘(𝕂, E), 𝓘(𝕂, F)⟯ F) :
    ∃ chart : PartialDiffeomorph I 𝓘(𝕂, F) M F n,
      chart.source = (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' V₀ ∧
        (∀ y, chart y = Φ (extChartAt I x₀ y)) ∧
        ∀ x ∈ chart.source, ∀ u : TangentSpace I x, mvfderiv I chart x u =
          fderiv 𝕂 Φ (extChartAt I x₀ x) (mvfderiv I (extChartAt I x₀) x u) := by
  let e₀ := extChartPartialDiffeomorph I n x₀
  let S : Set M := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' V₀
  have hS_open : IsOpen S := isOpen_extChartAt_preimage' (I := I) x₀ hV₀
  have hS_sub : S ⊆ e₀.source := by
    rw [extChartPartialDiffeomorph_source]
    exact inter_subset_inter_right _ (preimage_mono hV₀W)
  let chart : PartialDiffeomorph I 𝓘(𝕂, F) M F n :=
    (e₀.restrOpen S hS_open).trans Φ.toPartialDiffeomorph
  have hchart_src : chart.source = S := by
    simp [chart, inter_eq_right.2 hS_sub]
  have hchart_coe (y : M) : chart y = Φ (extChartAt I x₀ y) := by
    simp [chart, e₀]
  refine ⟨chart, hchart_src, hchart_coe, fun x hx u ↦ ?_⟩
  have hx_chart : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using (hchart_src ▸ hx : x ∈ S).1
  have : IsManifold I 1 M := IsManifold.of_le hn
  have hcomp : ⇑chart = ⇑Φ ∘ ⇑(extChartAt I x₀) := funext hchart_coe
  rw [hcomp,
    mvfderiv_comp_apply_of_differentiableAt (Φ.differentiable (zero_lt_one.trans_le hn).ne' _)
      (mdifferentiableAt_extChartAt hx_chart)]

end Charts

section ChartLift

variable {I : ModelWithCorners 𝕂 E H}

/-- A coordinate change `φ` of the model vector space, `C^m` with `C^m` inverse and defined at the
chart image of an interior point `x`, gives a chart `e` of the `C^m` maximal atlas around `x` that
reads as `φ ∘ extChartAt I x` up to the translation by `extChartAt I x x - φ (extChartAt I x x)`,
which fixes `extChartAt I x x`. So at every point `y` of its domain, `I (e y)` is the translate of
`φ (extChartAt I x y)`, and the differential of `I ∘ e` is the differential of `φ` composed with
that of the extended chart. -/
theorem exists_mem_maximalAtlas_mfderiv_eq {m : WithTop ℕ∞} (hm : 1 ≤ m) [IsManifold I m M]
    {x : M} (hx : I.IsInteriorPoint x) {φ : OpenPartialHomeomorph E E}
    (hxφ : extChartAt I x x ∈ φ.source) (hφ : ∀ z ∈ φ.source, ContDiffAt 𝕂 m φ z)
    (hφs : ∀ z ∈ φ.target, ContDiffAt 𝕂 m φ.symm z) :
    ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas I m M ∧ x ∈ e.source ∧
      ∀ y ∈ e.source, (y ∈ (extChartAt I x).source ∧ range I ∈ 𝓝 (extChartAt I x y)) ∧
        extChartAt I x y ∈ φ.source ∧
        I (e y) = φ (extChartAt I x y) + (extChartAt I x x - φ (extChartAt I x x)) ∧
        mfderiv I 𝓘(𝕂, E) (I ∘ e) y =
          (fderiv 𝕂 φ (extChartAt I x y)).comp (mfderiv I 𝓘(𝕂, E) (extChartAt I x) y) := by
  have : IsManifold I 1 M := .of_le hm
  set e₀ := extChartAt I x with he₀
  -- The extended chart at `x`, restricted to the interior of its target, where the model range is
  -- a neighbourhood of every point.
  set Φ := extChartPartialDiffeomorph I m x
  have hΦ {y : M} (hy : y ∈ Φ.source) : y ∈ e₀.source ∧ range I ∈ 𝓝 (e₀ y) := by
    rw [extChartPartialDiffeomorph_source] at hy
    exact ⟨hy.1,
      mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x) hy.2)⟩
  have hxΦ : x ∈ Φ.source := (mem_extChartPartialDiffeomorph_source I m x).2 hx
  -- Translate `φ` so that it fixes `e₀ x`.
  have hφA : φ ∈ IsManifold.maximalAtlas 𝓘(𝕂, E) m E := by
    have h := trans_mem_maximalAtlas_of_contDiffAt
      ((contDiffGroupoid m 𝓘(𝕂, E)).id_mem_maximalAtlas) hφ hφs
    rwa [OpenPartialHomeomorph.refl_trans] at h
  set T := (Homeomorph.addRight (e₀ x - φ (e₀ x))).toOpenPartialHomeomorph
  set σ := φ.trans T
  have hσ : (σ : E → E) = fun z ↦ φ z + (e₀ x - φ (e₀ x)) := rfl
  have hσA : σ ∈ IsManifold.maximalAtlas 𝓘(𝕂, E) m E :=
    trans_mem_maximalAtlas_of_contDiffAt hφA (fun _ _ ↦ contDiffAt_id.add contDiffAt_const)
      fun _ _ ↦ contDiffAt_id.add contDiffAt_const
  have hσx : σ (e₀ x) = e₀ x := by
    rw [hσ]
    exact add_sub_cancel _ _
  -- Read the new coordinates through the interior chart of the model.
  set e := (Φ.toOpenPartialHomeomorph.trans σ).trans I.interiorChart.symm
  have hes (y : M) : y ∈ e.source ↔
      (y ∈ Φ.source ∧ e₀ y ∈ φ.source) ∧ σ (e₀ y) ∈ interior (range I) := by
    simp [e, σ, T, Φ, he₀]
  have heq {y : M} (hy : y ∈ e.source) : I (e y) = σ (e₀ y) := by
    have h := I.right_inv (interior_subset ((hes y).1 hy).2)
    simpa [e, Φ, he₀] using h
  refine ⟨e, Φ.trans_trans_interiorChart_symm_mem_maximalAtlas hσA,
    (hes x).2 ⟨⟨hxΦ, hxφ⟩, by rwa [hσx]⟩, fun y hy ↦ ?_⟩
  obtain ⟨⟨hyΦ, hyφ⟩, -⟩ := (hes y).1 hy
  refine ⟨hΦ hyΦ, hyφ, heq hy, ?_⟩
  have hσd : DifferentiableAt 𝕂 σ (e₀ y) := by
    rw [hσ]
    exact ((hφ _ hyφ).differentiableAt (zero_lt_one.trans_le hm).ne').add_const _
  -- `I ∘ e` is `σ ∘ e₀` near `y`, so its differential follows from the chain rule.
  have hev : I ∘ e =ᶠ[𝓝 y] σ ∘ e₀ :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hy) fun y' hy' ↦ heq hy'
  rw [hev.mfderiv_eq, mfderiv_comp y hσd.mdifferentiableAt
      (mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact (hΦ hyΦ).1)),
    mfderiv_eq_fderiv, hσ, fderiv_add_const]
  -- The tangent spaces of `E` are `E` by definition, so the remaining casts are identities.
  rfl

end ChartLift

/-- An open partial homeomorphism between model spaces which is `C^n` in both directions is a
partial diffeomorphism. This is the model-space case of
`OpenPartialHomeomorph.toPartialDiffeomorphOfContMDiffOn`. -/
def PartialDiffeomorph.ofOpenPartialHomeomorph {n : WithTop ℕ∞} (Θ : OpenPartialHomeomorph E F)
    (hΘ : ContDiffOn 𝕂 n Θ Θ.source) (hΘsymm : ContDiffOn 𝕂 n Θ.symm Θ.target) :
    PartialDiffeomorph 𝓘(𝕂, E) 𝓘(𝕂, F) E F n :=
  Θ.toPartialDiffeomorphOfContMDiffOn (contMDiffOn_iff_contDiffOn.2 hΘ)
    (contMDiffOn_iff_contDiffOn.2 hΘsymm)

/-- The partial equivalence underlying `PartialDiffeomorph.ofOpenPartialHomeomorph Θ hΘ hΘsymm` is
that of `Θ`. -/
@[simp]
theorem PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv {n : WithTop ℕ∞}
    (Θ : OpenPartialHomeomorph E F) (hΘ : ContDiffOn 𝕂 n Θ Θ.source)
    (hΘsymm : ContDiffOn 𝕂 n Θ.symm Θ.target) :
    (PartialDiffeomorph.ofOpenPartialHomeomorph Θ hΘ hΘsymm).toPartialEquiv =
      Θ.toPartialEquiv :=
  Θ.toPartialDiffeomorphOfContMDiffOn_toPartialEquiv _ _

section InverseLaws

variable {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
  (Φ : PartialDiffeomorph I J M N n)

/-! The inverse `Φ.symm` of a partial diffeomorphism is the inverse of its underlying partial
equivalence (`PartialDiffeomorph.symm_toPartialEquiv`). The next lemmas state its left and right
inverse laws for `Φ.symm`, for use in `rw` and `simp only` without passing through
`Φ.toPartialEquiv`; in term position the inherited fields `Φ.left_inv`, `Φ.map_target` and
`Φ.right_inv` already apply. They are not `@[simp]`: `simp` already proves them by rewriting
`Φ.symm` with `PartialDiffeomorph.symm_toPartialEquiv` and applying `PartialEquiv.left_inv` and
`PartialEquiv.right_inv`. -/

/-- The inverse of a partial diffeomorphism undoes it on its source. -/
theorem _root_.PartialDiffeomorph.symm_apply_apply {x : M} (hx : x ∈ Φ.source) :
    Φ.symm (Φ x) = x :=
  Φ.left_inv hx

/-- A partial diffeomorphism undoes its inverse on its target. -/
theorem _root_.PartialDiffeomorph.apply_symm_apply {y : N} (hy : y ∈ Φ.target) :
    Φ (Φ.symm y) = y :=
  Φ.right_inv hy

/-- A partial diffeomorphism is continuous at every point of its source. -/
theorem _root_.PartialDiffeomorph.continuousAt {x : M} (hx : x ∈ Φ.source) : ContinuousAt Φ x :=
  Φ.toOpenPartialHomeomorph.continuousAt hx

end InverseLaws

section EqOn

variable {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}

/-- A map agreeing with a partial diffeomorphism on its source is a `C^n` local diffeomorphism at
every point of that source. -/
theorem isLocalDiffeomorphAt_of_eqOn {Φ : PartialDiffeomorph I J M N n} {f : M → N} {x : M}
    (hx : x ∈ Φ.source) (hf : EqOn f Φ Φ.source) : IsLocalDiffeomorphAt I J n f x :=
  ⟨Φ, hx, hf⟩

/-- A chart in the `C^n` maximal atlas, as a partial diffeomorphism to the model space `H`. Compare
`OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas`, which extends the chart to `E`. -/
def _root_.OpenPartialHomeomorph.toPartialDiffeomorph (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I n M) : PartialDiffeomorph I I M H n :=
  { e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }

/-- A maximal-atlas chart, as a partial diffeomorphism, is the chart. -/
theorem _root_.OpenPartialHomeomorph.coe_toPartialDiffeomorph (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I n M) : ⇑(e.toPartialDiffeomorph he) = e :=
  (rfl)

/-- The inverse of a maximal-atlas chart, as a partial diffeomorphism, is the inverse chart. -/
theorem _root_.OpenPartialHomeomorph.coe_toPartialDiffeomorph_symm (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I n M) : ⇑(e.toPartialDiffeomorph he).symm = e.symm :=
  (rfl)

/-- A maximal-atlas chart, as a partial diffeomorphism, has the partial equivalence of the chart. -/
@[simp]
theorem _root_.OpenPartialHomeomorph.toPartialDiffeomorph_toPartialEquiv
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M) :
    (e.toPartialDiffeomorph he).toPartialEquiv = e.toPartialEquiv :=
  (rfl)

/-- A chart in the `C^n` maximal atlas is a local diffeomorphism at every point of its source. -/
theorem _root_.OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M) {x : M}
    (hx : x ∈ e.source) : IsLocalDiffeomorphAt I I n e x :=
  isLocalDiffeomorphAt_of_eqOn (Φ := e.toPartialDiffeomorph he) hx fun _ _ => rfl

/-- The inverse of a chart in the `C^n` maximal atlas is a local diffeomorphism at every point of
its target. -/
theorem _root_.OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M) {y : H}
    (hy : y ∈ e.target) : IsLocalDiffeomorphAt I I n e.symm y :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (e.toPartialDiffeomorph he).symm) hy
    fun _ _ => rfl

/-- **A chart near an interior point.** For a chart `e` of the `C^n` maximal atlas, `n ≠ 0`, whose
source contains an interior point `x`, the extended chart `I ∘ e` is a partial diffeomorphism to the
model vector space near `x`. The model may have boundary or corners. -/
theorem _root_.OpenPartialHomeomorph.exists_partialDiffeomorph_coe_eq_comp
    (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M) (hn : n ≠ 0) {x : M}
    (hx : x ∈ e.source) (hxI : I.IsInteriorPoint x) :
    ∃ Φ : PartialDiffeomorph I 𝓘(𝕂, E) M E n,
      x ∈ Φ.source ∧ Φ.source ⊆ e.source ∧ ⇑Φ = I ∘ e := by
  let Φ := (e.toPartialDiffeomorph he).trans (extChartPartialDiffeomorph I n (e x))
  have hsrc : Φ.source = e.source ∩ e ⁻¹' (extChartPartialDiffeomorph I n (e x)).source := by
    simp only [Φ, PartialDiffeomorph.trans_source,
      OpenPartialHomeomorph.toPartialDiffeomorph_toPartialEquiv,
      OpenPartialHomeomorph.coe_toPartialEquiv]
  refine ⟨Φ, hsrc ▸ ⟨hx, (mem_extChartPartialDiffeomorph_source I n (e x)).2
    (((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx).isInteriorPoint_iff hn).mp hxI)⟩,
    hsrc ▸ inter_subset_left, ?_⟩
  unfold Φ
  rw [PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph, extChartAt_self_eq,
    OpenPartialHomeomorph.coe_toPartialDiffeomorph]

/-- **The maximal atlas consists of the local diffeomorphisms to the model.** An open partial
homeomorphism to the model space lies in the `C^n` maximal atlas exactly when it is a `C^n` local
diffeomorphism at every point of its source. -/
theorem _root_.IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt [IsManifold I n M]
    (e : OpenPartialHomeomorph M H) :
    e ∈ IsManifold.maximalAtlas I n M ↔ ∀ x ∈ e.source, IsLocalDiffeomorphAt I I n e x := by
  refine ⟨fun he _ hx ↦ e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx, fun h ↦ ?_⟩
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨fun x hx ↦ (h x hx).contMDiffAt.contMDiffWithinAt, ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact fun z _ ↦ isEmptyElim (e.symm z)
  -- On the target, the inverse of `e` agrees with its inverse on the injective open source.
  have hinv := IsLocalDiffeomorphOn.contMDiffOn_invFunOn (fun x ↦ h x x.property) e.open_source
      e.injOn
  rw [e.image_source_eq_target] at hinv
  refine hinv.congr fun z hz ↦ ?_
  conv_rhs => rw [← e.right_inv hz]
  exact (e.injOn.leftInvOn_invFunOn (e.map_target hz)).symm

/-- A partial diffeomorphism `Φ : M → N'` followed by a chart `e` of the maximal `C^n` atlas of
`N'` is a chart of the maximal `C^n` atlas of `M`. -/
theorem _root_.PartialDiffeomorph.trans_mem_maximalAtlas {N' : Type*} [TopologicalSpace N']
    [ChartedSpace H N'] [IsManifold I n M] (Φ : PartialDiffeomorph I I M N' n)
    {e : OpenPartialHomeomorph N' H} (he : e ∈ IsManifold.maximalAtlas I n N') :
    Φ.toOpenPartialHomeomorph.trans e ∈ IsManifold.maximalAtlas I n M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨(contMDiffOn_of_mem_maximalAtlas he).comp (Φ.contMDiffOn_toFun.mono inter_subset_left)
      fun _ hx ↦ hx.2,
    Φ.contMDiffOn_invFun.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
      fun _ hy ↦ hy.2⟩

/-- A chart `e` of the maximal `C^n` atlas of `N'` at `f x` pulls back along a `C^n` local
diffeomorphism `f` at `x` to a chart of the maximal `C^n` atlas of `M` at `x`, which agrees with
`e ∘ f` near `x`. -/
theorem _root_.IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eventuallyEq {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I n M] {f : M → N'}
    {x : M} (hf : IsLocalDiffeomorphAt I I n f x) {e : OpenPartialHomeomorph N' H}
    (he : e ∈ IsManifold.maximalAtlas I n N') (hfx : f x ∈ e.source) :
    ∃ e' ∈ IsManifold.maximalAtlas I n M, x ∈ e'.source ∧ ⇑e' =ᶠ[𝓝 x] e ∘ f := by
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  refine ⟨Φ.toOpenPartialHomeomorph.trans e, Φ.trans_mem_maximalAtlas he,
    ⟨hxΦ, by simpa [← hfΦ hxΦ] using hfx⟩, ?_⟩
  filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
  simp [hfΦ hy]

/-- A chart `c` of the maximal `C^n` atlas of `N'` at `f x` pulls back along a `C^n` local
diffeomorphism `f` at `x` to a chart `e` of the maximal `C^n` atlas of `M` at `x` with the same
extended coordinates at `x`: near `e.extend I x`, `f ∘ (e.extend I).symm` agrees with
`(c.extend I).symm`. -/
theorem _root_.IsLocalDiffeomorphAt.exists_mem_maximalAtlas_extend_eventuallyEq {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I n M] {f : M → N'}
    {x : M} (hf : IsLocalDiffeomorphAt I I n f x) {c : OpenPartialHomeomorph N' H}
    (hc : c ∈ IsManifold.maximalAtlas I n N') (hfx : f x ∈ c.source) :
    ∃ e ∈ IsManifold.maximalAtlas I n M, x ∈ e.source ∧ e.extend I x = c.extend I (f x) ∧
      f ∘ (e.extend I).symm =ᶠ[𝓝 (e.extend I x)] (c.extend I).symm := by
  obtain ⟨e, he, hx, heq⟩ := hf.exists_mem_maximalAtlas_eventuallyEq hc hfx
  -- On a neighbourhood of `x`, the extended chart `e` is the extended chart `c` after `f`.
  have hext : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ f y ∈ c.source ∧ e.extend I y = c.extend I (f y) := by
    filter_upwards [heq, e.open_source.mem_nhds hx,
      hf.contMDiffAt.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hfx)]
      with y hy hye hyc
    exact ⟨hye, hyc, by simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, hy]⟩
  refine ⟨e, he, hx, hext.self_of_nhds.2.2, ?_⟩
  -- In the model space `H`, the coordinate expression of `f` in `e` and `c` is the identity.
  have hH : ∀ᶠ h in 𝓝 (e x), f (e.symm h) = c.symm h := by
    rw [← e.map_nhds_eq hx, Filter.eventually_map]
    filter_upwards [hext] with y ⟨hye, hyc, hy⟩
    have hy' : e y = c (f y) :=
      I.injective (by simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply] using hy)
    rw [e.left_inv hye, hy', c.left_inv hyc]
  -- Transport this along the continuous map `I.symm`, which is how the extended charts invert.
  have hI : Filter.Tendsto I.symm (𝓝 (e.extend I x)) (𝓝 (e x)) := by
    simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, I.left_inv] using
      I.continuous_symm.continuousAt (x := e.extend I x) |>.tendsto
  filter_upwards [hI.eventually hH] with w hw
  simpa only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply] using hw

/-- **Being a local diffeomorphism at a point is an open condition.** A `C^n` local diffeomorphism
at `x` is a `C^n` local diffeomorphism at every nearby point. -/
theorem _root_.IsLocalDiffeomorphAt.eventually {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt I J n f y := by
  -- The partial diffeomorphism witnessing the property at `x` witnesses it on its open source.
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
  exact isLocalDiffeomorphAt_of_eqOn hy hfΦ

/-- **A local diffeomorphism is locally injective.** A `C^n` local diffeomorphism at `x` is
injective on a neighbourhood of `x`. -/
theorem _root_.IsLocalDiffeomorphAt.exists_mem_nhds_injOn {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) : ∃ t ∈ 𝓝 x, InjOn f t :=
  ⟨_, hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target,
    Set.LeftInvOn.injOn hf.localInverse_eqOn_left⟩

/-- **A local diffeomorphism injective on a compact set is injective near it.** A map into a
Hausdorff manifold which is injective on a compact set `K` and a `C^n` local diffeomorphism at every
point of `K` is injective, and a `C^n` local diffeomorphism, on an open neighbourhood of `K`. -/
theorem _root_.Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn [T2Space N] {f : M → N}
    {K : Set M} (hinj : InjOn f K) (hK : IsCompact K)
    (hf : ∀ x ∈ K, IsLocalDiffeomorphAt I J n f x) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f U ∧ IsLocalDiffeomorphOn I J n f U := by
  obtain ⟨t, ht, hinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun x hx ↦ (hf x hx).contMDiffAt.continuousAt) fun x hx ↦ (hf x hx).exists_mem_nhds_injOn
  have hloc : ∀ᶠ y in 𝓝ˢ K, IsLocalDiffeomorphAt I J n f y :=
    eventually_nhdsSet_iff_forall.mpr fun x hx ↦ (hf x hx).eventually
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.mp (Filter.inter_mem ht hloc)
  exact ⟨U, hUo, hKU, hinj.mono fun y hy ↦ (hU hy).1, fun y ↦ (hU y.property).2⟩

/-- **Cancelling a local diffeomorphism on the right.** If `e` is a `C^n` local diffeomorphism at
`x` and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then `f` is a `C^n` local diffeomorphism at
`e x`: near `e x` it is `f ∘ e` composed with a local inverse of `e`. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_right {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (he : IsLocalDiffeomorphAt I J n e x) :
    IsLocalDiffeomorphAt J K n f (e x) := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  have hx : he.localInverse (e x) = x := he.localInverse_left_inv he.localInverse_mem_target
  refine ⟨he.localInverse.trans Ψ, by simp [he.localInverse_mem_source, hx, hxΨ], fun y hy ↦ ?_⟩
  simpa [he.localInverse_right_inv hy.1] using hfeΨ hy.2

/-- **Composing with a local diffeomorphism on the right.** If `e` is a `C^n` local diffeomorphism
at `x`, then `f ∘ e` is a `C^n` local diffeomorphism at `x` exactly when `f` is one at `e x`. -/
theorem _root_.IsLocalDiffeomorphAt.comp_iff_right {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G']
    {K : ModelWithCorners 𝕂 F' G'} {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
    {e : M → N} {f : N → P} {x : M} (he : IsLocalDiffeomorphAt I J n e x) :
    IsLocalDiffeomorphAt I K n (f ∘ e) x ↔ IsLocalDiffeomorphAt J K n f (e x) :=
  ⟨fun hfe ↦ hfe.of_comp_right he, fun hf ↦ he.comp (hg := hf)⟩

/-- **Cancelling a local diffeomorphism on the left.** If `f` is a `C^n` local diffeomorphism at
`e x`, the map `e` is continuous at `x`, and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then
`e` is a `C^n` local diffeomorphism at `x`: near `x` it is `f ∘ e` followed by a local inverse of
`f`. Continuity of `e` cannot be dropped, since it is what keeps `e` near `x` inside the domain of
that local inverse. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_left {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (hf : IsLocalDiffeomorphAt J K n f (e x))
    (he : ContinuousAt e x) : IsLocalDiffeomorphAt I J n e x := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  -- shrink the source of `Ψ` to an open set which `e` maps into the domain of the local inverse
  obtain ⟨t, hte, ht, hxt⟩ := mem_nhds_iff.1 <|
    he.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)
  refine ⟨(Ψ.restrOpen t ht).trans hf.localInverse, ?_, fun y hy ↦ ?_⟩
  · simp [hxΨ, hxt, ← hfeΨ hxΨ, hf.localInverse_mem_source]
  · obtain ⟨⟨hyΨ, hyt⟩, -⟩ : (y ∈ Ψ.source ∧ y ∈ t) ∧ _ := by simpa using hy
    simp [← hfeΨ hyΨ, hf.localInverse_left_inv (hte hyt)]

/-- The extended chart at `x` is a `C^n` local diffeomorphism to the model vector space at every
point of its source whose chart image lies in the interior of the chart target. -/
theorem isLocalDiffeomorphAt_extChartAt [IsManifold I n M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hy' : extChartAt I x y ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt I 𝓘(𝕂, E) n (extChartAt I x) y :=
  isLocalDiffeomorphAt_of_eqOn (by rw [extChartPartialDiffeomorph_source]; exact ⟨hy, hy'⟩)
    fun _ _ ↦ by simp

/-- On a boundaryless manifold, the extended chart at `x` is a `C^n` local diffeomorphism to the
model vector space at `x`. -/
theorem isLocalDiffeomorphAt_extChartAt_self [IsManifold I n M] [I.Boundaryless] (x : M) :
    IsLocalDiffeomorphAt I 𝓘(𝕂, E) n (extChartAt I x) x :=
  isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source x) (by
    rw [(isOpen_extChartAt_target x).interior_eq]
    exact mem_extChartAt_target x)

/-- The inverse of the extended chart at `x` is a `C^n` local diffeomorphism from the model vector
space at every point of the interior of the chart target. -/
theorem isLocalDiffeomorphAt_extChartAt_symm [IsManifold I n M] {x : M} {z : E}
    (hz : z ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) I n (extChartAt I x).symm z :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (extChartPartialDiffeomorph I n x).symm) (by simpa using hz)
    fun _ _ ↦ by simp

/-- **Local diffeomorphisms are detected in extended charts.** A map `f` continuous at an interior
point `x` with interior image `f x`, whose representative in the extended charts at `x` and `f x` is
a `C^n` local diffeomorphism at the chart image of `x`, is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_writtenInExtChartAt [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hIx : I.IsInteriorPoint x) (hJfx : J.IsInteriorPoint (f x))
    (hf : ContinuousAt f x)
    (hw : IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n (writtenInExtChartAt I J x f)
      (extChartAt I x x)) :
    IsLocalDiffeomorphAt I J n f x := by
  -- Cancel the inverse chart on the right, then the chart at `f x` on the left.
  -- By definition, `writtenInExtChartAt I J x f` is
  -- `(extChartAt J (f x) ∘ f) ∘ (extChartAt I x).symm`.
  have h := hw.of_comp_right (f := extChartAt J (f x) ∘ f) (e := (extChartAt I x).symm)
    (isLocalDiffeomorphAt_extChartAt_symm ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx))
  rw [extChartAt_to_inv] at h
  exact h.of_comp_left (isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source (f x))
    ((ModelWithCorners.isInteriorPoint_iff (I := J)).mp hJfx)) hf

end EqOn

section CompSymm

variable {I : ModelWithCorners 𝕂 E H} {P V W : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P]
  [NormedAddCommGroup V] [NormedSpace 𝕂 V] [NormedAddCommGroup W] [NormedSpace 𝕂 W]

/-- **A map read through a partial diffeomorphism is smooth.** Let `φ` be a `C^m` partial
diffeomorphism from `M` to a normed space `V`, with `n ≤ m`, and let `K : P × M → W` be `C^n` on
`U × φ.source` for an open subset `U` of a normed space `P`. Then `(p, y) ↦ K(p, φ⁻¹ y)`, the map
`K` read in the chart `φ`, is `C^n` on `U × φ.target`. -/
theorem _root_.PartialDiffeomorph.contDiffOn_comp_symm_of_contMDiffOn {m : WithTop ℕ∞}
    (φ : PartialDiffeomorph I 𝓘(𝕂, V) M V m) {K : P → M → W} {U : Set P} {n : ℕ∞}
    (hU : IsOpen U) (hK : ContMDiffOn (𝓘(𝕂, P).prod I) 𝓘(𝕂, W) n (Function.uncurry K)
      (U ×ˢ φ.source))
    (hnm : (n : WithTop ℕ∞) ≤ m) :
    ContDiffOn 𝕂 n (fun q : P × V ↦ K q.1 (φ.symm q.2)) (U ×ˢ φ.target) := by
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  refine ContDiffAt.contDiffWithinAt ?_
  -- The point `z` and the chart inverse `φ⁻¹` are `C^n` into `P × M`.
  have hsymm : ContMDiffAt 𝓘(𝕂, V) I n φ.symm y :=
    (φ.symm.contMDiffOn.of_le hnm).contMDiffAt (φ.open_target.mem_nhds hy)
  have hpair : ContMDiffAt 𝓘(𝕂, P × V) (𝓘(𝕂, P).prod I) n
      (fun q : P × V ↦ (q.1, φ.symm q.2)) (z, y) :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      (hsymm.comp (z, y) contDiff_snd.contMDiff.contMDiffAt)
  have hK' := hK.contMDiffAt ((hU.prod φ.open_source).mem_nhds (mk_mem_prod hz (φ.map_target hy)))
  exact contMDiffAt_iff_contDiffAt.1 (hK'.comp (z, y) hpair)

end CompSymm

section ChartBound

variable {I : ModelWithCorners 𝕂 E H} [IsManifold I 1 M] [I.Boundaryless] {f : M → F} {x : M}

/-- **Bounds on the differential read in a chart do not depend on the chart.** On a boundaryless
manifold, if `f` is `C¹` at `x` and `e` is a chart of the `C¹` maximal atlas whose source contains
`x`, then near `x` the ordinary Fréchet derivative of the coordinate expression of `f` in `e` has
norm at most a fixed multiple of that of its coordinate expression in the preferred extended chart
at `x`. This is the special case of
`PartialDiffeomorph.exists_norm_fderiv_comp_symm_le_mul_norm_fderiv_comp_extChartAt_symm` for the
extended chart `e.toPartialDiffeomorphOfMemMaximalAtlas he`. -/
theorem exists_norm_fderiv_comp_extend_symm_le_mul_norm_fderiv_comp_extChartAt_symm
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (hx : x ∈ e.source) (hf : ContMDiffAt I 𝓘(𝕂, F) 1 f x) :
    ∃ K > 0, ∀ᶠ y in 𝓝 x, ‖fderiv 𝕂 (f ∘ (e.extend I).symm) (e.extend I y)‖ ≤
      K * ‖fderiv 𝕂 (f ∘ (extChartAt I x).symm) (extChartAt I x y)‖ := by
  -- The extended chart, as a partial diffeomorphism, has the same inverse and forward map.
  simpa only [OpenPartialHomeomorph.coe_toPartialDiffeomorphOfMemMaximalAtlas_symm,
    OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply,
    OpenPartialHomeomorph.extend_coe, Function.comp_apply] using
    PartialDiffeomorph.exists_norm_fderiv_comp_symm_le_mul_norm_fderiv_comp_extChartAt_symm
      (e.toPartialDiffeomorphOfMemMaximalAtlas he) one_ne_zero
      (by rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source]) hf

end ChartBound

end General

section InverseFunctionTheorem

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [CompleteSpace E] {I : ModelWithCorners 𝕂 E H}
  {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
  [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The inverse function theorem in a Banach space**, as a local diffeomorphism. If `g` is `C^n`
on an open set `t` with `1 ≤ n`, `a` belongs to `t`, and the derivative at `a` is a continuous
linear equivalence, then `g` is a `C^n` local diffeomorphism at `a`. -/
theorem isLocalDiffeomorphAt_of_fderiv_eq {g : E → F} {t : Set E} {a : E}
    (hg : ContDiffOn 𝕂 n g t) (ht : IsOpen t) (ha : a ∈ t) (hn : 1 ≤ n) {e : E ≃L[𝕂] F}
    (he : (e : E →L[𝕂] F) = fderiv 𝕂 g a) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n g a := by
  obtain ⟨Θ, rfl, hΘmem, hΘsub, hΘsymm⟩ := ContDiffOn.exists_openPartialHomeomorph hg ht ha hn he
  exact Θ.isLocalDiffeomorphAt_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 (hg.mono hΘsub))
    (contMDiffOn_iff_contDiffOn.2 hΘsymm) hΘmem

/-- **The inverse function theorem for manifolds.** If `f` is `C^n` on an open set `s` with
`1 ≤ n`, `x` belongs to `s` and is an interior point, and the differential at `x` is a
continuous linear equivalence, then `f` is a `C^n` local diffeomorphism at `x`.

Mathlib's `Mathlib/Geometry/Manifold/LocalDiffeomorph.lean` lists this implication as a TODO. -/
theorem isLocalDiffeomorphAt_of_mfderiv_eq (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n)
    {e : TangentSpace I x ≃L[𝕂] TangentSpace J (f x)}
    (he : (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) = mfderiv I J f x) :
    IsLocalDiffeomorphAt I J n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hmdiff : MDifferentiableAt I J f x :=
    (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn0
  -- A surjective differential at an interior point has interior image.
  have hJfx : J.IsInteriorPoint (f x) :=
    hmdiff.isInteriorPoint_of_surjective_mfderiv (he ▸ e.surjective) hIx
  refine isLocalDiffeomorphAt_of_writtenInExtChartAt hIx hJfx hmdiff.continuousAt ?_
  -- The chart representative of `f` is `C^n` on an open neighbourhood `t` of `extChartAt I x x`,
  -- and its derivative there is `mfderiv I J f x`, that is `e`.
  obtain ⟨t, ht, hxt, -, hgt, hderiv⟩ :=
    hf.exists_contDiffOn_writtenInExtChartAt (hs.mem_nhds hx) hIx
  exact isLocalDiffeomorphAt_of_fderiv_eq hgt ht hxt hn (he.trans hderiv.symm)

/-- For a map which is `C^n` on an open set, with `1 ≤ n`, being a `C^n` local diffeomorphism at an
interior point is exactly invertibility of the differential there. -/
theorem isLocalDiffeomorphAt_iff_exists_mfderiv_eq (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n) :
    IsLocalDiffeomorphAt I J n f x ↔
      ∃ e : TangentSpace I x ≃L[𝕂] TangentSpace J (f x),
        (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) = mfderiv I J f x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  refine ⟨fun h => ⟨h.mfderivToContinuousLinearEquiv hn0, rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  exact isLocalDiffeomorphAt_of_mfderiv_eq hf hs hx hIx hn he

/-- **The inverse function theorem for manifolds**, injective form: between manifolds of the same
finite dimension, a map which is `C^n` on an open set, with `1 ≤ n`, and has injective differential
at an interior point `x` of that set is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_injective_mfderiv [FiniteDimensional 𝕂 E]
    [FiniteDimensional 𝕂 F] (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s)
    (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n) (hinj : Function.Injective (mfderiv I J f x))
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 F) :
    IsLocalDiffeomorphAt I J n f x := by
  -- The tangent spaces are the model spaces by definition.
  have : FiniteDimensional 𝕂 (TangentSpace I x) := inferInstanceAs (FiniteDimensional 𝕂 E)
  have : FiniteDimensional 𝕂 (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional 𝕂 F)
  exact isLocalDiffeomorphAt_of_mfderiv_eq hf hs hx hIx hn
    (e := (LinearMap.linearEquivOfInjective (mfderiv I J f x).toLinearMap hinj
      hdim).toContinuousLinearEquiv)
    (ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hdim w)

/-- A `C^m` map (`1 ≤ m`) from a manifold modeled on `ℝ` to a manifold modeled on a
one-dimensional real space is a `C^m` local diffeomorphism if at each point `x` its derivative is
`t ↦ t • v x` for a nonzero tangent vector `v x`. -/
theorem isLocalDiffeomorph_of_hasMFDerivAt_smulRight
    {F' H' P M' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
    {J' : ModelWithCorners ℝ F' H'} [TopologicalSpace P] [ChartedSpace ℝ P]
    [TopologicalSpace M'] [ChartedSpace H' M'] {m : WithTop ℕ∞}
    [IsManifold 𝓘(ℝ) m P] [IsManifold J' m M'] {f : P → M'}
    {v : (x : P) → TangentSpace J' (f x)}
    (hf : ContMDiff 𝓘(ℝ) J' m f) (hm : 1 ≤ m) (hdim : Module.finrank ℝ F' = 1)
    (hv : ∀ x, v x ≠ 0)
    (hderiv : ∀ x, HasMFDerivAt 𝓘(ℝ) J' f x ((1 : ℝ →L[ℝ] ℝ).smulRight (v x))) :
    IsLocalDiffeomorph 𝓘(ℝ) J' m f := by
  let : FiniteDimensional ℝ F' := .of_finrank_eq_succ hdim
  intro x
  apply isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint hm _ ((Module.finrank_self ℝ).trans hdim.symm)
  rw [(hderiv x).mfderiv]
  exact smul_left_injective ℝ (hv x)

/-- **Descending a local diffeomorphism.** If `Φ ∘ Ψ = κ` on an open set `s` containing an interior
point `x`, where `Ψ` is a `C^n` local diffeomorphism at `x` and `κ` is `C^n` on `s` (`1 ≤ n`) with
injective differential at `x` between spaces of the same finite dimension, then `Φ` is a `C^n` local
diffeomorphism at `Ψ x`. -/
theorem isLocalDiffeomorphAt_of_eqOn_comp [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 F]
    {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [TopologicalSpace H']
    {J' : ModelWithCorners 𝕂 E' H'} [TopologicalSpace N'] [ChartedSpace H' N']
    {Ψ : M → N'} {Φ : N' → N} {κ : M → N} (hs : IsOpen s) (hx : x ∈ s)
    (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n) (hΦΨ : EqOn (Φ ∘ Ψ) κ s)
    (hκ : ContMDiffOn I J n κ s) (hinj : Function.Injective (mfderiv I J κ x))
    (hdim : Module.finrank 𝕂 E = Module.finrank 𝕂 F) (hΨ : IsLocalDiffeomorphAt I J' n Ψ x) :
    IsLocalDiffeomorphAt J' J n Φ (Ψ x) := by
  refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorphAt_of_injective_mfderiv
    (hκ.congr hΦΨ) hs hx hIx hn ?_ hdim) hΨ
  rwa [(Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hΦΨ).mfderiv_eq]

variable [BoundarylessManifold I M]

/-- **The inverse function theorem for manifolds**, global form: a `C^n` map (`1 ≤ n`) from a
boundaryless source manifold, all of whose differentials are continuous linear equivalences, is a
`C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_of_mfderiv_eq (hf : ContMDiff I J n f) (hn : 1 ≤ n)
    (he : ∀ y : M, ∃ e : TangentSpace I y ≃L[𝕂] TangentSpace J (f y),
      (e : TangentSpace I y →L[𝕂] TangentSpace J (f y)) = mfderiv I J f y) :
    IsLocalDiffeomorph I J n f := fun y => by
  obtain ⟨e, hey⟩ := he y
  exact isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) hf.contMDiffOn isOpen_univ (mem_univ y)
    BoundarylessManifold.isInteriorPoint hn hey

end InverseFunctionTheorem

section ChartSlice

open Function

variable {𝕂 : Type*} [RCLike 𝕂] {E H F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] [FiniteDimensional 𝕂 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕂 E H}
  [NormedAddCommGroup F] [NormedSpace 𝕂 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕂 F G} [J.Boundaryless] {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J n X]

/-- **Slices transverse to a kernel.** Let `f : X → M` be `C^n` (`1 ≤ n`) on an open neighbourhood
`V` of `p`, where `X` has a boundaryless model on `F` and `M` is modelled on a finite-dimensional
space `E`. Let `L : E →L[𝕂] F` be such that `df_p ∘ L : E → T_{f p} M` is injective, and let `φ` be
the chart at `p`. Then the restriction of `f` to the slice through `p` in the direction of `L`, the
map `v ↦ f (φ⁻¹(φ p + L v))` from `E` to `M`, is a `C^n` local diffeomorphism at `0`. The slice has
the dimension of `M`, and `E` must be finite-dimensional: a continuous linear map of `E` into itself
which is injective and not onto is not a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_comp_extChartAt_symm_add {f : X → M} {V : Set X} (hn : 1 ≤ n)
    (hV : IsOpen V) (hf : ContMDiffOn J I n f V) {p : X} (hpV : p ∈ V) {L : E →L[𝕂] F}
    (hfL : Injective ((mfderiv J I f p).comp L)) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) I n
      (fun v ↦ f ((extChartAt J p).symm (extChartAt J p p + L v))) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕂 E
  let ψ : E → X := fun v ↦ (extChartAt J p).symm (extChartAt J p p + L v)
  have hψ : ContMDiffOn 𝓘(𝕂, E) J n ψ _ := contMDiffOn_extChartAt_symm_add p L
  have hψ' : HasMFDerivAt 𝓘(𝕂, E) J ψ 0 L := hasMFDerivAt_extChartAt_symm_add p L
  have hψ0 : ψ 0 = p := by simp [ψ]
  -- The slice parameters sent into `V`, on which `f ∘ ψ` is `C^n`.
  have hD := hψ.continuousOn.isOpen_inter_preimage (isOpen_setOf_extChartAt_add_mem_target p L) hV
  have h0D : (0 : E) ∈ {v : E | extChartAt J p p + L v ∈ (extChartAt J p).target} ∩ ψ ⁻¹' V :=
    ⟨zero_mem_setOf_extChartAt_add_mem_target p L, mem_preimage.2 (hψ0.symm ▸ hpV)⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (hf.comp (hψ.mono inter_subset_left) fun _ hv ↦ hv.2) hD h0D
    BoundarylessManifold.isInteriorPoint hn ?_ rfl
  have hcomp : mfderiv 𝓘(𝕂, E) I (f ∘ ψ) 0 = (mfderiv J I f p).comp L := by
    have hfp := (hf.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (zero_lt_one.trans_le hn).ne'
    rw [mfderiv_comp_of_eq hfp hψ'.mdifferentiableAt hψ0, hψ'.mfderiv, hψ0]
    -- The two sides differ only in writing `TangentSpace J p` for its definition `F`.
    rfl
  -- The goal is about the lambda `fun v ↦ f (ψ v)`, which is `f ∘ ψ` by `Function.comp_def`.
  rwa [← comp_def f ψ, hcomp]

end ChartSlice

end TauCeti
