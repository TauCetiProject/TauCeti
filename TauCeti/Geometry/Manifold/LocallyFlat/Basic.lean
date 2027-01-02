/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.OpenPartialHomeomorph.Box

/-!
# Locally flat embeddings

Topological manifolds admit embeddings that no smooth embedding can imitate: the Alexander horned
sphere is a topologically embedded `2`-sphere in `S³` bounding a non-simply-connected region, and a
wild arc in `ℝ³` is knotted although its domain is an interval. Theorems about topological
manifolds therefore quantify over *locally flat* embeddings, those that in suitable ambient charts
look like the standard coordinate slice.

This file introduces that notion and the structural API it is used through. The definition is built
in three layers.

* `TauCeti.IsSliceChart φ S A` says that a single chart `φ` of the ambient space flattens the set
  `A` onto the model slice `S`, in the sense that `φ '' (φ.source ∩ A) = φ.target ∩ S`.
* `TauCeti.IsSliceEmbedding S f` says that `f` is a topological embedding admitting a slice chart
  for `Set.range f` around every point of its image. Here `S` is an arbitrary subset of an
  arbitrary model space, so this is *not* local flatness; it is the transport layer on which the
  closure properties are proved, and it is stated relatively so that they can be.
* `TauCeti.IsLocallyFlat F F' f` is local flatness proper: it is `IsSliceEmbedding` for the
  *standard coordinate slice* `F × {0}` of the model space `F × F'`, so ambient charts take values
  in `F × F'` and carry the image of `f` exactly onto the vanishing locus of the last `F'`
  coordinates. With `F = ℝⁿ` and `F' = ℝᵏ` this is the textbook `ℝⁿ × {0} ⊆ ℝⁿ⁺ᵏ`.

Codimension is not baked in: it is the choice of the complementary model `F'`, so codimension `0`
(`F'` a subsingleton, where local flatness is openness of the embedding), codimension `1` (where
collaring lives) and codimension `2` (where knotting lives) are all instances of the one predicate,
which is the point.

Local flatness is a local condition, so the load-bearing content is not the definition but its
closure properties: restriction to an open subset of the domain, locality, invariance under
homeomorphisms and open embeddings on either side, invariance under a change of model space,
composition and products. Those are proved here, together with two results that pin the notion
down: in codimension zero local flatness is exactly openness of the embedding, and a locally flat
embedding has locally closed image as soon as the origin of the complementary model is closed (on
the relative layer, as soon as the model slice is locally closed).

The coordinate-slice condition is the local hypothesis in collaring and annulus theorems, and
locally flat embedded discs are the objects used to define topological sliceness.

## Main definitions

* `TauCeti.IsSliceChart`: an ambient chart flattening a set onto a model slice.
* `TauCeti.IsSliceChart.subtypeChart`: the chart on a flattened set induced by a zero-slice chart,
  with values in the tangential model.
* `TauCeti.linearSliceChart`, `TauCeti.linearSliceChartedSpace`: the charts and the charted space
  on a subset induced by a family of zero-slice charts, one around each point of the subset.
* `TauCeti.IsSliceEmbedding`: an embedding flattened onto a given model slice by ambient charts.
* `TauCeti.IsLocallyFlat`: a locally flat embedding, the case of the standard coordinate slice.

## Main results

* `TauCeti.isSliceChart_iff`: a chart is a slice chart iff, on its source, membership in the set is
  read off as membership of the coordinates in the slice.
* `TauCeti.IsSliceChart.exists_mem_nhds_disjoint`: a point of the source of a slice chart for a
  closed slice, outside the flattened set, has a neighbourhood missing the set.
* `TauCeti.IsSliceChart.exists_sub_eq_smul` and `TauCeti.IsSliceChart.injOn_comp`: the chart
  coordinates of a set flattened onto a line differ by multiples of a vector of the line, so a
  linear form nonzero on the line is injective on the set, read in the chart.
* `TauCeti.IsSliceChart.exists_target_eq`: a slice chart can be shrunk to have any prescribed open
  subset of its target as its target.
* `TauCeti.IsSliceChart.preimage_of_eqOn_add`: if `ρ ∘ f ∘ φ⁻¹ = a + b` with `a` valued in a
  submodule `W` and `b` in a submodule `Z` disjoint from it, and `ρ` flattens `B` onto `Z`, then
  `φ` flattens `f⁻¹ B` onto the zeros of `a`.
* `TauCeti.IsSliceChart.map_apply_eq_zero_iff`: if a chart `φ` flattens `A` onto a submodule `L`
  and `q` is a linear map with kernel `L`, then `A` is the zero set of `q ∘ φ` on the source of `φ`.
* `TauCeti.isSliceChart_singleton`: a chart flattens each point of its source onto its
  coordinates.
* `TauCeti.isSliceChart_univ_top` and `TauCeti.isSliceChart_singleton_bot`: a chart flattens its
  whole space onto the top submodule of the model, and a point it sends to `0` onto the bottom one.
* `TauCeti.isLocallyFlat_iff_isSliceEmbedding`, `TauCeti.isLocallyFlat_iff` and
  `TauCeti.IsLocallyFlat.exists_isSliceChart`: the defining flattening charts, as the slice
  embedding for the standard slice, in pointwise form, and as an eliminator.
* `TauCeti.IsLocallyFlat.restrict` and `TauCeti.IsLocallyFlat.of_forall_exists_isOpen`: for a
  topological embedding, local flatness is a local property of the domain.
* `TauCeti.IsLocallyFlat.isOpenEmbedding_comp`, `TauCeti.IsLocallyFlat.of_isOpenEmbedding_comp`,
  `TauCeti.IsLocallyFlat.codRestrict`, `TauCeti.IsLocallyFlat.homeomorph_comp`,
  `TauCeti.IsLocallyFlat.comp_isOpenEmbedding`, `TauCeti.IsLocallyFlat.comp_homeomorph`: invariance
  under open embeddings and homeomorphisms of the ambient space and of the domain.
* `TauCeti.IsSliceEmbedding.transHomeomorph`: invariance under a homeomorphic change of model
  space, and `TauCeti.IsLocallyFlat.transHomeomorph`, its form for the complementary model of a
  locally flat embedding.
* `TauCeti.IsLocallyFlat.transIsOpenEmbedding`: an open embedding of the tangential model into
  another space carries local flatness along.
* `TauCeti.IsLocallyFlat.comp`: a composite of locally flat embeddings is locally flat, the
  complementary models multiplying.
* `TauCeti.IsLocallyFlat.prodMap`: a product of locally flat embeddings is locally flat.
* `TauCeti.IsLocallyFlat.prodMap_of_isOpenEmbedding`: the product of a locally flat embedding with
  an open embedding is locally flat, with the same complementary model.
* `TauCeti.IsLocallyFlat.isOpenEmbedding`, `Topology.IsOpenEmbedding.isLocallyFlat` and
  `TauCeti.isLocallyFlat_iff_isOpenEmbedding`: in codimension zero, locally flat means open; the
  forward direction needs no chart on the ambient space, the converse a chart on `F`.
* `TauCeti.IsLocallyFlat.isLocallyClosed_range`: a locally flat image is locally closed, as soon as
  the origin of the complementary model is closed.
* `TauCeti.isLocallyFlat_prodMkLeft`: over a domain charted on `F`, the standard model
  `x ↦ (x, 0)` is locally flat.
* `TauCeti.isLocallyFlat_graph`: the graph of a continuous map is locally flat.
* `TauCeti.exists_isSliceChart_of_inter_eq_inter_range`: a set which, near a point, is the graph of
  a continuous map over the first coordinate of a homeomorphism `M ≃ₜ F × F'` is flattened by a
  chart around that point.
* `TauCeti.IsLocallyFlat.exists_isOpenEmbedding_prod`: a locally flat embedding with seminormed
  complementary model has local product neighbourhoods.

## Implementation notes

The relative predicate `IsSliceEmbedding` is deliberately *not* the definition of local flatness,
and is not a substitute for it: its slice is an arbitrary subset of an arbitrary space, so taking
the model space to be `M` itself, the slice to be `Set.range f` and the chart to be
`OpenPartialHomeomorph.refl M` makes every embedding, wild ones included, a slice embedding. It is
the layer on which transport is proved, because the closure properties genuinely need a slice that
varies (a product of standard slices is a standard slice only after a permutation of coordinates,
which is where `IsSliceEmbedding.transHomeomorph` is used). Local flatness is
`IsLocallyFlat F F' f`, which fixes the slice to be the standard one, and that predicate does have
teeth: `TauCeti.isLocallyFlat_iff_isOpenEmbedding` shows that in codimension zero, over a space
charted on `F`, it is equivalent to openness of the embedding. When the origin of the
complementary model is closed, `TauCeti.IsLocallyFlat.isLocallyClosed_range` rules out images
that fail to be locally closed. Local closedness is only a necessary condition: a compact wild
embedding in a Hausdorff space, such as the Alexander horned sphere, already has closed image, so
this condition alone does not distinguish wildness.

No membership in a prescribed atlas is required of the flattening chart: an
`OpenPartialHomeomorph M (F × F')` is automatically a chart of the maximal topological atlas of a
topological manifold `M` modelled on `F × F'`, so demanding atlas membership would be redundant
there and would needlessly restrict the definition on ambient spaces that are not manifolds. The
model-space data enters exactly as it does for `ChartedSpace`, through the codomain of the charts.

A slice chart is only asked to flatten the set *relative to its own target*, that is
`φ '' (φ.source ∩ A) = φ.target ∩ S` rather than `φ.target = F` together with
`φ '' (φ.source ∩ A) = S`. The relative form is the one that is genuinely local, hence the one
closed under restriction; the textbook form is not, since shrinking the source shrinks the target.
For the standard model, a chart in the relative sense can be shrunk to a ball around the point and
rescaled onto `(ℝᵐ, ℝⁿ)`, recovering the textbook form, but that comparison needs the linear
structure and is not formalised here.

For a composite `N ↪ M ↪ P` of locally flat embeddings, the chart of `M` flattening the inner
embedding and the chart of `P` flattening the outer one are chosen independently and need not
agree, but they can be made to. The outer chart restricts along `g` to a chart of `M`, read off
from the chart that `TauCeti.IsSliceChart.subtypeChart` induces on `range g`. Composing the outer
chart with the coordinate change from this restriction to the inner chart, times the identity of
the outer complementary model, gives a chart of `P` that reads the intermediate coordinates off the
inner chart along `g`. Such a compatible pair of charts around each point flattens the composite,
given that `g ∘ f` is an embedding and `g` is injective. So `TauCeti.IsLocallyFlat.comp` needs no
hypothesis beyond the local flatness of the two factors, and the complementary models multiply.
Composition is stated only for the standard slice, since the construction refers to the splitting
`F × F'` of the intermediate model, which the relative layer does not have. When the outer map is an
open embedding the complementary model does not change: that case is
`TauCeti.IsLocallyFlat.isOpenEmbedding_comp`, together with its converse.

## References

* R. Daverman and G. Venema, *Embeddings in Manifolds*, AMS Graduate Studies in Mathematics 106
  (2009), Chapter 1, for local flatness and wild embeddings.
* M. Brown, *Locally flat imbeddings of topological manifolds*, Annals of Mathematics 75 (1962),
  331–341, for the collaring theorem that local flatness was isolated to prove.
-/

public section

namespace TauCeti

open Metric Set Topology

variable {M N N' P F F' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  [TopologicalSpace P] [TopologicalSpace F] [TopologicalSpace F']

/-- `IsSliceChart φ S A` says that the ambient chart `φ` flattens the set `A` onto the model slice
`S`: the chart carries the part of `A` it sees exactly onto the part of `S` in its target. -/
def IsSliceChart (φ : OpenPartialHomeomorph M F) (S : Set F) (A : Set M) : Prop :=
  φ '' (φ.source ∩ A) = φ.target ∩ S

variable {φ : OpenPartialHomeomorph M F} {S : Set F} {A : Set M}

/-- A chart is a slice chart for `A` exactly when, on its source, membership in `A` can be read off
as membership of the coordinates in the slice. This pointwise form is how the predicate is used. -/
theorem isSliceChart_iff :
    IsSliceChart φ S A ↔ ∀ y ∈ φ.source, (y ∈ A ↔ φ y ∈ S) := by
  constructor
  · intro h y hy
    constructor
    · intro hyA
      exact (h ▸ mem_image_of_mem _ ⟨hy, hyA⟩ : φ y ∈ φ.target ∩ S).2
    · intro hyS
      have hmem : φ y ∈ φ.target ∩ S := ⟨φ.map_source hy, hyS⟩
      rw [← h] at hmem
      obtain ⟨z, hz, hzy⟩ := hmem
      exact φ.injOn hz.1 hy hzy ▸ hz.2
  · intro h
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyA⟩, rfl⟩
      exact ⟨φ.map_source hy, (h y hy).1 hyA⟩
    · rintro z ⟨hz, hzS⟩
      refine ⟨φ.symm z, ⟨φ.map_target hz, ?_⟩, φ.right_inv hz⟩
      rw [h _ (φ.map_target hz), φ.right_inv hz]
      exact hzS

namespace IsSliceChart

/-- On the source of a slice chart, membership in the flattened set is membership of the
coordinates in the model slice. This is the pointwise form of `TauCeti.isSliceChart_iff` in the
shape proofs use it, as an elimination rule at a single point. -/
theorem mem_iff (h : IsSliceChart φ S A) {y : M} (hy : y ∈ φ.source) : y ∈ A ↔ φ y ∈ S :=
  isSliceChart_iff.1 h y hy

/-- A point of the source of a slice chart that lies outside the flattened set has a neighbourhood
missing the set: the neighbourhood is where the chart misses the closed model slice. -/
theorem exists_mem_nhds_disjoint (h : IsSliceChart φ S A) (hS : IsClosed S) {y : M}
    (hy : y ∈ φ.source) (hyA : y ∉ A) : ∃ U ∈ 𝓝 y, Disjoint U A := by
  have hU : IsOpen (φ.source ∩ φ ⁻¹' Sᶜ) :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source hS.isOpen_compl
  have hyU : y ∈ φ.source ∩ φ ⁻¹' Sᶜ := ⟨hy, fun hyS => hyA ((h.mem_iff hy).2 hyS)⟩
  exact ⟨_, hU.mem_nhds hyU, Set.disjoint_left.2 fun z hz hzA => hz.2 ((h.mem_iff hz.1).1 hzA)⟩

section ZeroSlice

variable {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Y'] [Zero Y'] {e : OpenPartialHomeomorph X (Y × Y')} {s : Set X}

/-- The ambient inverse of a point on the zero slice belongs to the set flattened by a zero-slice
chart. -/
theorem symm_mk_zero_mem
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s)
    {y : Y} (hy : (y, (0 : Y')) ∈ e.target) : e.symm (y, 0) ∈ s :=
  (h.mem_iff (e.map_target hy)).2 (by rw [e.right_inv hy]; simp)

/-- On the flattened set, a zero-slice chart is recovered by reinserting the zero transverse
coordinate after taking the first projection. -/
theorem mk_fst_zero_eq
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s)
    {x : X} (hx : x ∈ e.source) (hxs : x ∈ s) : ((e x).1, (0 : Y')) = e x := by
  have hz := (h.mem_iff hx).1 hxs
  rw [Set.mem_prod, Set.mem_singleton_iff] at hz
  exact Prod.ext rfl hz.2.symm

/-- Restrict an ambient zero-slice chart to the flattened set and retain its tangential
coordinate. -/
noncomputable def subtypeChart
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s] :
    OpenPartialHomeomorph s Y :=
  e.subtypeCoord s inferInstance (fun y : Y => (y, (0 : Y'))) Prod.fst h.symm_mk_zero_mem
    h.mk_fst_zero_eq (fun _ _ => rfl) (continuous_id.prodMk continuous_const)
    continuous_fst.continuousOn

/-- The source of a zero-slice subtype chart is the part of the subtype in the ambient source. -/
@[simp]
theorem subtypeChart_source
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s] :
    h.subtypeChart.source = Subtype.val ⁻¹' e.source := by
  unfold subtypeChart
  apply OpenPartialHomeomorph.subtypeCoord_source

/-- The target of a zero-slice subtype chart consists of the tangential coordinates whose
zero-slice points lie in the ambient target. -/
@[simp]
theorem subtypeChart_target
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s] :
    h.subtypeChart.target = (fun y : Y => (y, (0 : Y'))) ⁻¹' e.target := by
  unfold subtypeChart
  apply OpenPartialHomeomorph.subtypeCoord_target

/-- A zero-slice subtype chart reads the first coordinate of the ambient chart. -/
@[simp]
theorem subtypeChart_apply
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s] (x : s) :
    h.subtypeChart x = (e x.val).1 := by
  unfold subtypeChart
  apply OpenPartialHomeomorph.subtypeCoord_apply

/-- On its source, a subtype chart recovers the ambient coordinates by reinserting the zero
transverse coordinate. -/
theorem subtypeChart_mk_zero_eq
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s]
    {x : s} (hx : x ∈ h.subtypeChart.source) :
    (h.subtypeChart x, (0 : Y')) = e x :=
  OpenPartialHomeomorph.subtypeCoord_parametrization_apply _ _ _ _ _ _ _ _ _ _ hx

/-- On its target, the inverse of a zero-slice subtype chart is the ambient inverse evaluated on
the zero slice. -/
@[simp]
theorem coe_subtypeChart_symm_apply
    (h : IsSliceChart e ((univ : Set Y) ×ˢ ({0} : Set Y')) s) [Nonempty s]
    {y : Y} (hy : (y, (0 : Y')) ∈ e.target) :
    (h.subtypeChart.symm y : X) = e.symm (y, 0) := by
  unfold subtypeChart
  apply OpenPartialHomeomorph.coe_subtypeCoord_symm_apply
  exact hy

end ZeroSlice

/-- On the source of a slice chart, the flattened set is cut out by the slice. -/
theorem source_inter_eq (h : IsSliceChart φ S A) : φ.source ∩ A = φ.source ∩ φ ⁻¹' S :=
  Set.ext fun _ => and_congr_right fun hy => h.mem_iff hy

/-- A slice chart can be shrunk so that its target becomes a prescribed open subset of the old
target, without changing the map. -/
theorem exists_target_eq (h : IsSliceChart φ S A) {T : Set F} (hT : IsOpen T)
    (hTφ : T ⊆ φ.target) :
    ∃ ψ : OpenPartialHomeomorph M F, ⇑ψ = ⇑φ ∧ ψ.source = φ.source ∩ φ ⁻¹' T ∧ ψ.target = T ∧
      IsSliceChart ψ S A := by
  have hsrc : (φ.symm.restrOpen T hT).symm.source = φ.source ∩ φ ⁻¹' T := by
    rw [OpenPartialHomeomorph.symm_source]
    simp [OpenPartialHomeomorph.restrOpen_toPartialEquiv]
  refine ⟨(φ.symm.restrOpen T hT).symm, ?_, hsrc, ?_,
    isSliceChart_iff.mpr fun _ hy => h.mem_iff (hsrc.subset hy).1⟩
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm, OpenPartialHomeomorph.symm_symm]
  · rw [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.symm_source, inter_eq_right.mpr hTφ]

/-- Restricting a slice chart to an open set restricts the flattened set to the same open set. -/
theorem restrOpen (h : IsSliceChart φ S A) {V : Set M} (hV : IsOpen V) :
    IsSliceChart (φ.restrOpen V hV) S (A ∩ V) := by
  refine isSliceChart_iff.2 fun y hy => ?_
  rw [OpenPartialHomeomorph.restrOpen_source] at hy
  simp only [OpenPartialHomeomorph.coe_restrOpen, mem_inter_iff, hy.2, and_true]
  exact h.mem_iff hy.1

/-- Conversely, a chart flattening `A ∩ V` for an open `V` restricts to a chart flattening `A`. -/
theorem of_inter {V : Set M} (h : IsSliceChart φ S (A ∩ V)) (hV : IsOpen V) :
    IsSliceChart (φ.restrOpen V hV) S A := by
  refine isSliceChart_iff.2 fun y hy => ?_
  rw [OpenPartialHomeomorph.restrOpen_source] at hy
  simp only [OpenPartialHomeomorph.coe_restrOpen]
  rw [← h.mem_iff hy.1, mem_inter_iff, and_iff_left hy.2]

/-- Slice charts pull back along any chart of a second ambient space. This is the single
transport lemma behind invariance under open embeddings and homeomorphisms. -/
theorem comp (h : IsSliceChart φ S A) (e : OpenPartialHomeomorph P M) :
    IsSliceChart (e.trans φ) S (e.source ∩ e ⁻¹' A) := by
  refine isSliceChart_iff.2 fun p hp => ?_
  rw [OpenPartialHomeomorph.trans_source] at hp
  rw [OpenPartialHomeomorph.trans_apply, ← h.mem_iff hp.2, mem_inter_iff, mem_preimage,
    and_iff_right hp.1]

/-- Composing a slice chart with a homeomorphism of the model space transports the slice. -/
theorem transHomeomorph (h : IsSliceChart φ S A) (e : F ≃ₜ F') :
    IsSliceChart (φ.trans e.toOpenPartialHomeomorph) (e '' S) A := by
  refine isSliceChart_iff.2 fun y hy => ?_
  rw [OpenPartialHomeomorph.trans_source] at hy
  rw [OpenPartialHomeomorph.trans_apply, h.mem_iff hy.1]
  simp

/-- The product of two slice charts is a slice chart for the product slice. -/
theorem prod {ψ : OpenPartialHomeomorph N F'} {S' : Set F'} {B : Set N}
    (h : IsSliceChart φ S A) (h' : IsSliceChart ψ S' B) :
    IsSliceChart (φ.prod ψ) (S ×ˢ S') (A ×ˢ B) := by
  refine isSliceChart_iff.2 fun p hp => ?_
  rw [OpenPartialHomeomorph.prod_source] at hp
  rw [OpenPartialHomeomorph.prod_apply, mem_prod, mem_prod, h.mem_iff hp.1, h'.mem_iff hp.2]

/-- **Slice charts of preimages.** Let `ρ` be a slice chart of `B` onto a submodule `Z` of its
model space, and let `W` be a submodule disjoint from `Z`. If `f` maps the source of a chart `φ`
into that of `ρ`, and `ρ ∘ f ∘ φ⁻¹ = a + b` on the target of `φ` for maps `a` into `W` and `b`
into `Z`, then `φ` is a slice chart of `f⁻¹ B` onto the zeros of `a`. -/
theorem preimage_of_eqOn_add {R : Type*} [Ring R] [AddCommGroup F'] [Module R F']
    {W Z : Submodule R F'} {ρ : OpenPartialHomeomorph N F'} {B : Set N}
    (h : IsSliceChart ρ (Z : Set F') B) (hWZ : Disjoint W Z) {f : M → N}
    (hf : MapsTo f φ.source ρ.source) {a : F → W} {b : F → Z}
    (heq : EqOn (ρ ∘ f ∘ φ.symm) (fun v ↦ (a v : F') + b v) φ.target) :
    IsSliceChart φ {v | a v = 0} (f ⁻¹' B) := by
  refine isSliceChart_iff.2 fun y hy ↦ ?_
  have hy' := heq (φ.map_source hy)
  rw [Function.comp_apply, Function.comp_apply, φ.left_inv hy] at hy'
  rw [mem_preimage, h.mem_iff (hf hy), hy', SetLike.mem_coe, add_mem_cancel_right (b _).property,
    mem_ofPred_eq, ← ZeroMemClass.coe_eq_zero]
  exact ⟨Submodule.disjoint_def.1 hWZ _ (a _).property, fun h0 ↦ h0 ▸ Z.zero_mem⟩

/-- If the chart `φ` flattens `A` onto `L` and `q` is a linear map of kernel `L`, then `A` is the
zero set of `q ∘ φ` on the source of `φ`. -/
theorem map_apply_eq_zero_iff {R G : Type*} [Semiring R] [AddCommMonoid F] [Module R F]
    [AddCommMonoid G] [Module R G] {L : Submodule R F} (h : IsSliceChart φ (L : Set F) A)
    {q : F →ₗ[R] G} (hker : q.ker = L) {y : M} (hy : y ∈ φ.source) : q (φ y) = 0 ↔ y ∈ A := by
  rw [← LinearMap.mem_ker, hker, ← SetLike.mem_coe, ← h.mem_iff hy]

section Parametrization

open Filter

variable {𝕜 : Type*} [Ring 𝕜] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
  {L : Submodule 𝕜 F}

/-- The parametrization `z ↦ φ.symm (φ x + z)` of a set `A` flattened by the chart `φ` onto a
linear subspace `L` takes values in `A` for small parameters, for `x ∈ A`. -/
theorem eventually_symm_add_mem {φ : OpenPartialHomeomorph M F} {A : Set M} {x : M}
    (hφ : IsSliceChart φ (L : Set F) A) (hxφ : x ∈ φ.source) (hxA : x ∈ A) :
    ∀ᶠ z : L in 𝓝 0, φ.symm (φ x + (z : F)) ∈ A := by
  have hxL : φ x ∈ L := (isSliceChart_iff.1 hφ x hxφ).1 hxA
  have hcont : Continuous fun z : L ↦ φ x + (z : F) := continuous_const.add continuous_subtypeVal
  have hxt : φ.target ∈ 𝓝 (φ x + ((0 : L) : F)) := by
    simpa using φ.open_target.mem_nhds (φ.map_source hxφ)
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hxt] with z hz
  exact (isSliceChart_iff.1 hφ _ (φ.map_target hz)).2
    (by rw [φ.right_inv hz]; exact L.add_mem hxL z.property)

/-- The parametrization `z ↦ φ.symm (φ x + z)` of a set `A` flattened by the chart `φ` onto a
linear subspace `L` reaches every point of `A` near `x` from arbitrarily small parameters. -/
theorem eventually_exists_symm_add_eq {φ : OpenPartialHomeomorph M F} {A : Set M} {x : M}
    (hφ : IsSliceChart φ (L : Set F) A) (hxφ : x ∈ φ.source) (hxA : x ∈ A) :
    ∀ V ∈ 𝓝 (0 : L), ∀ᶠ w in 𝓝 x, w ∈ A → ∃ z ∈ V, φ.symm (φ x + (z : F)) = w := by
  have hxL : φ x ∈ L := (isSliceChart_iff.1 hφ x hxφ).1 hxA
  intro V hV
  obtain ⟨V', hV', hV'V⟩ := (mem_nhds_subtype _ _ _).1 hV
  have hlim : Tendsto (fun w ↦ φ w - φ x) (𝓝 x) (𝓝 0) := by
    have h := ((φ.continuousAt hxφ).tendsto).sub_const (φ x)
    rwa [sub_self] at h
  filter_upwards [hlim (by simpa using hV'), φ.open_source.mem_nhds hxφ] with w hwV hwφ hwA
  have hwL : φ w ∈ L := (isSliceChart_iff.1 hφ w hwφ).1 hwA
  refine ⟨⟨φ w - φ x, L.sub_mem hwL hxL⟩, hV'V hwV, ?_⟩
  simp [φ.left_inv hwφ]

end Parametrization

section Line

variable {K : Type*} [DivisionRing K] [AddCommGroup F] [Module K F] {L : Submodule K F} {u : F}

/-- **A curve flattened onto a line.** If the chart `φ` flattens `A` onto a line `L` containing a
nonzero vector `u`, the coordinates of two points of `A` in the source of `φ` differ by a multiple
of `u`. -/
theorem exists_sub_eq_smul (hφ : IsSliceChart φ (L : Set F) A) (hL : Module.finrank K L = 1)
    (huL : u ∈ L) (hu0 : u ≠ 0) {w w' : M} (hw : w ∈ φ.source ∩ A) (hw' : w' ∈ φ.source ∩ A) :
    ∃ c : K, φ w - φ w' = c • u := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, huL⟩ : L) (by simpa using hu0)).1 hL
    ⟨_, L.sub_mem ((hφ.mem_iff hw.1).1 hw.2) ((hφ.mem_iff hw'.1).1 hw'.2)⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **A linear form nonzero on the line is injective along the curve.** If the chart `φ` flattens
`A` onto a line `L`, a linear form `ℓ` that does not vanish on `L` is injective on the points of `A`
in the source of `φ`, read in `φ`. -/
theorem injOn_comp (hφ : IsSliceChart φ (L : Set F) A)
    (hL : Module.finrank K L = 1) {ℓ : F →ₗ[K] K} (huL : u ∈ L) (hℓu : ℓ u ≠ 0) :
    InjOn (ℓ ∘ φ) (φ.source ∩ A) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hℓu (map_zero ℓ)
  intro w hw w' hw' hww'
  obtain ⟨c, hc⟩ := hφ.exists_sub_eq_smul hL huL hu0 hw hw'
  have hc0 : c = 0 := by
    have h := congrArg ℓ hc
    rw [Function.comp_apply, Function.comp_apply] at hww'
    rw [map_smul, map_sub, sub_eq_zero.2 hww', smul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hℓu
  rw [hc0, zero_smul, sub_eq_zero] at hc
  exact φ.injOn hw.1 hw'.1 hc

end Line

end IsSliceChart

section ChartedSpace

variable {G : Type*} [TopologicalSpace G] [Zero G] {s : Set M}
  (e : s → OpenPartialHomeomorph M (F × G))
  (he : ∀ x, IsSliceChart (e x) ((univ : Set F) ×ˢ ({0} : Set G)) s)

/-- The induced chart at a point of the subset. The base point shows that the subset is nonempty,
so no nonemptiness assumption is needed. Outside the chart target the partial inverse takes a
point of the subset chosen by `Classical.choice`, which need not be the base point. -/
noncomputable def linearSliceChart (x : s) : OpenPartialHomeomorph s F :=
  letI : Nonempty s := ⟨x⟩
  (he x).subtypeChart

/-- The induced chart source is the part of the subset in the ambient source. -/
@[simp]
theorem linearSliceChart_source (x : s) :
    (linearSliceChart e he x).source = Subtype.val ⁻¹' (e x).source := by
  let : Nonempty s := ⟨x⟩
  unfold linearSliceChart
  apply IsSliceChart.subtypeChart_source

/-- The induced chart target is the zero-slice part of the ambient target. -/
@[simp]
theorem linearSliceChart_target (x : s) :
    (linearSliceChart e he x).target = (fun v : F ↦ (v, (0 : G))) ⁻¹' (e x).target := by
  let : Nonempty s := ⟨x⟩
  unfold linearSliceChart
  apply IsSliceChart.subtypeChart_target

/-- The induced chart reads the tangential coordinate of the ambient chart. -/
@[simp]
theorem linearSliceChart_apply (x y : s) :
    linearSliceChart e he x y = (e x y).1 := by
  let : Nonempty s := ⟨x⟩
  unfold linearSliceChart
  apply IsSliceChart.subtypeChart_apply

/-- On its source, the induced chart recovers the ambient coordinates by reinserting the zero
transverse coordinate. -/
theorem linearSliceChart_mk_zero_eq (x : s) {y : s} (hy : y ∈ (linearSliceChart e he x).source) :
    (linearSliceChart e he x y, (0 : G)) = e x y := by
  let : Nonempty s := ⟨x⟩
  unfold linearSliceChart at hy ⊢
  exact (he x).subtypeChart_mk_zero_eq hy

/-- On the target, the induced inverse is the ambient inverse evaluated on the zero slice. -/
@[simp]
theorem coe_linearSliceChart_symm_apply (x : s) {v : F}
    (hv : (v, (0 : G)) ∈ (e x).target) :
    ((linearSliceChart e he x).symm v : M) = (e x).symm (v, 0) := by
  let : Nonempty s := ⟨x⟩
  unfold linearSliceChart
  apply IsSliceChart.coe_subtypeChart_symm_apply
  exact hv

/-- A covering family of ambient linear-slice charts gives a charted-space structure on the
subset, with its original topology and atlas exactly the induced charts. -/
@[instance_reducible]
noncomputable def linearSliceChartedSpace (hcover : ∀ x : s, (x : M) ∈ (e x).source) :
    ChartedSpace F s where
  atlas := range (linearSliceChart e he)
  chartAt := linearSliceChart e he
  mem_chart_source x := by rw [linearSliceChart_source]; exact hcover x
  chart_mem_atlas := mem_range_self

/-- The atlas consists exactly of the induced linear-slice charts. -/
@[simp]
theorem linearSliceChartedSpace_atlas (hcover : ∀ x : s, (x : M) ∈ (e x).source) :
    @atlas F _ s _ (linearSliceChartedSpace e he hcover) = range (linearSliceChart e he) := (rfl)

/-- The chosen chart at a point is its induced linear-slice chart. -/
@[simp]
theorem linearSliceChartedSpace_chartAt (hcover : ∀ x : s, (x : M) ∈ (e x).source) (x : s) :
    @chartAt F _ s _ (linearSliceChartedSpace e he hcover) x = linearSliceChart e he x := (rfl)

end ChartedSpace

/-- A set flattened near each of its points onto the single point `0` of the model is discrete:
a chart is injective on its source, so it sees no other point of the set. -/
theorem isDiscrete_of_forall_exists_isSliceChart_zero [Zero F]
    (h : ∀ y ∈ A, ∃ φ : OpenPartialHomeomorph M F, y ∈ φ.source ∧ IsSliceChart φ {0} A) :
    IsDiscrete A := by
  refine isDiscrete_iff_discreteTopology.2 (discreteTopology_of_noAccPts fun y hy hacc ↦ ?_)
  obtain ⟨φ, hyφ, hφ⟩ := h y hy
  obtain ⟨z, ⟨hz, hzA⟩, hzy⟩ := accPt_iff_nhds.1 hacc φ.source (φ.open_source.mem_nhds hyφ)
  exact hzy (φ.injOn hz hyφ (((hφ.mem_iff hz).1 hzA).trans ((hφ.mem_iff hyφ).1 hy).symm))

/-- A chart is a slice chart for the full model space exactly when everything it sees lies in the
set: this is the codimension-zero case. -/
@[simp]
theorem isSliceChart_univ_iff : IsSliceChart φ (univ : Set F) A ↔ φ.source ⊆ A := by
  simp [isSliceChart_iff, subset_def]

/-- A chart is a slice chart of each point of its source onto the coordinates of that point, since
it is injective on its source. -/
theorem isSliceChart_singleton {p : M} (hp : p ∈ φ.source) : IsSliceChart φ {φ p} {p} :=
  isSliceChart_iff.2 fun _ hy ↦ by
    rw [mem_singleton_iff, mem_singleton_iff]
    exact (φ.injOn.eq_iff hy hp).symm

section Submodule

variable {R : Type*} [Semiring R] [AddCommMonoid F] [Module R F]

/-- A chart is a slice chart of its whole space onto the top submodule of the model. -/
theorem isSliceChart_univ_top : IsSliceChart φ (⊤ : Submodule R F) univ := by
  rw [Submodule.top_coe, isSliceChart_univ_iff]
  exact subset_univ _

/-- A chart is a slice chart of a point of its source that it sends to `0` onto the bottom
submodule of the model. -/
theorem isSliceChart_singleton_bot {p : M} (hp : p ∈ φ.source) (hφ0 : φ p = 0) :
    IsSliceChart φ (⊥ : Submodule R F) {p} := by
  rw [Submodule.bot_coe, ← hφ0]
  exact isSliceChart_singleton hp

end Submodule

/-- A topological embedding `f : N → M` is a *slice embedding* for the model slice `S ⊆ F` if
around every point of its image there is a chart of `M` with values in the model space `F` carrying
the image of `f` onto `S`.

This is a relative notion: `S` is arbitrary, so it is not local flatness, which is the case of the
standard slice, `TauCeti.IsLocallyFlat`. It is the layer the transport lemmas are proved on, since
they move the slice around. -/
structure IsSliceEmbedding (S : Set F) (f : N → M) : Prop where
  /-- A slice embedding is in particular a topological embedding. -/
  isEmbedding : IsEmbedding f
  /-- Around every point of the image there is a chart flattening the image onto the slice. -/
  exists_isSliceChart : ∀ x : N, ∃ φ : OpenPartialHomeomorph M F,
    f x ∈ φ.source ∧ IsSliceChart φ S (range f)

variable (F F') in
/-- A topological embedding `f : N → M` is *locally flat* with model `F × F'` if around every point
of its image there is a chart of `M` with values in `F × F'` carrying the image of `f` onto the
standard coordinate slice `F × {0}`.

For `M` a topological manifold modelled on `F × F'` and `N` one modelled on `F` this is the usual
condition that `f` looks like `ℝⁿ × {0} ⊆ ℝⁿ⁺ᵏ` in ambient charts; the codimension is the choice of
the complementary model `F'`, and is not otherwise constrained. -/
def IsLocallyFlat [Zero F'] (f : N → M) : Prop :=
  IsSliceEmbedding ((univ : Set F) ×ˢ ({0} : Set F')) f

variable {f : N → M}

namespace IsSliceEmbedding

/-- A slice embedding is continuous. -/
theorem continuous (h : IsSliceEmbedding S f) : Continuous f :=
  h.isEmbedding.continuous

/-- A slice embedding is injective. -/
theorem injective (h : IsSliceEmbedding S f) : Function.Injective f :=
  h.isEmbedding.injective

/-- Being a slice embedding is inherited by the restriction to an open subset of the domain. -/
theorem restrict (h : IsSliceEmbedding S f) {U : Set N} (hU : IsOpen U) :
    IsSliceEmbedding S (f ∘ ((↑) : U → N)) := by
  obtain ⟨V, hV, rfl⟩ := h.isEmbedding.isInducing.isOpen_iff.1 hU
  have hrange : range (f ∘ ((↑) : (f ⁻¹' V) → N)) = range f ∩ V := by
    rw [range_comp, Subtype.range_coe, image_preimage_eq_inter_range, inter_comm]
  refine ⟨h.isEmbedding.comp IsEmbedding.subtypeVal, fun x => ?_⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  refine ⟨φ.restrOpen V hV, ?_, ?_⟩
  · exact ⟨hφx, x.property⟩
  · rw [hrange]
    exact hφ.restrOpen hV

/-- For a topological embedding `f`, being a slice embedding is a local property of the domain: if
every point of `N` has an open neighbourhood on which the restriction of `f` is a slice embedding,
then `f` is one. The embedding hypothesis does not follow from the local ones, since a map can be
injective near every point without being injective. -/
theorem of_forall_exists_isOpen (hf : IsEmbedding f)
    (h : ∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsSliceEmbedding S (f ∘ ((↑) : U → N))) :
    IsSliceEmbedding S f := by
  refine ⟨hf, fun x => ?_⟩
  obtain ⟨U, hU, hxU, hflat⟩ := h x
  obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hU
  obtain ⟨φ, hφx, hφ⟩ := hflat.exists_isSliceChart ⟨x, hxU⟩
  rw [range_comp, Subtype.range_coe, image_preimage_eq_inter_range, inter_comm] at hφ
  exact ⟨φ.restrOpen V hV, ⟨hφx, hxU⟩, hφ.of_inter hV⟩

/-- Being a slice embedding is invariant under precomposition with a homeomorphism of the
domain. -/
theorem comp_homeomorph (h : IsSliceEmbedding S f) (e : N' ≃ₜ N) : IsSliceEmbedding S (f ∘ e) := by
  refine ⟨h.isEmbedding.comp e.isEmbedding, fun x => ?_⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart (e x)
  exact ⟨φ, hφx, by rwa [range_comp, e.surjective.range_eq, image_univ]⟩

/-- Being a slice embedding is invariant under precomposition with an open embedding of the domain:
such a precomposition is a restriction to an open subset, read through the homeomorphism onto its
range. -/
theorem comp_isOpenEmbedding {e : N' → N} (h : IsSliceEmbedding S f) (he : IsOpenEmbedding e) :
    IsSliceEmbedding S (f ∘ e) := by
  have h' := (h.restrict he.isOpen_range).comp_homeomorph he.isEmbedding.toHomeomorph
  simpa [Function.comp_def] using h'

/-- Pushing a slice embedding forward along an open embedding of the ambient space keeps it a slice
embedding. Taking `g` the inclusion of an open subset, this is the statement that a slice embedding
into an open subset is one into the whole space. -/
theorem isOpenEmbedding_comp {g : M → P} (h : IsSliceEmbedding S f) (hg : IsOpenEmbedding g) :
    IsSliceEmbedding S (g ∘ f) := by
  refine ⟨hg.isEmbedding.comp h.isEmbedding, fun x => ?_⟩
  have : Nonempty M := ⟨f x⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  set e := (hg.toOpenPartialHomeomorph g).symm with he
  have hsource : e.source = range g := by simp [he]
  have hsymm : ∀ y : M, e (g y) = y := fun y => hg.toOpenPartialHomeomorph_left_inv g
  have hset : e.source ∩ e ⁻¹' range f = range (g ∘ f) := by
    ext p
    simp only [hsource, mem_inter_iff, mem_preimage, range_comp]
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact mem_image_of_mem g (by rwa [hsymm] at hy)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_range_self y, by rwa [hsymm]⟩
  refine ⟨e.trans φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hsource ▸ mem_range_self (f x),
      by simpa only [mem_preimage, Function.comp_apply, hsymm] using hφx⟩
  · simpa only [hset] using hφ.comp e

/-- Conversely, an embedding that becomes a slice embedding after an open embedding of the ambient
space was already one. Taking `g` the inclusion of an open subset, this corestricts a slice
embedding to an open neighbourhood of its image. -/
theorem of_isOpenEmbedding_comp {g : M → P} (hg : IsOpenEmbedding g)
    (h : IsSliceEmbedding S (g ∘ f)) : IsSliceEmbedding S f := by
  refine ⟨hg.isEmbedding.of_comp_iff.1 h.isEmbedding, fun x => ?_⟩
  have : Nonempty M := ⟨f x⟩
  obtain ⟨ψ, hψx, hψ⟩ := h.exists_isSliceChart x
  set e := hg.toOpenPartialHomeomorph g with he
  have hsource : e.source = univ := by simp [he]
  have happly : ∀ y : M, e y = g y := fun y => congrFun (hg.toOpenPartialHomeomorph_apply g) y
  have hset : e.source ∩ e ⁻¹' range (g ∘ f) = range f := by
    ext y
    simp only [hsource, univ_inter, mem_preimage, happly, range_comp,
      hg.injective.mem_set_image]
  refine ⟨e.trans ψ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hsource ▸ mem_univ _,
      by simpa only [mem_preimage, happly, Function.comp_apply] using hψx⟩
  · simpa only [hset] using hψ.comp e

/-- Corestriction: a slice embedding whose image lies in an open subset `V` of the ambient space is
a slice embedding as a map into `V`. -/
theorem codRestrict (h : IsSliceEmbedding S f) {V : Set M} (hV : IsOpen V) (hf : ∀ x, f x ∈ V) :
    IsSliceEmbedding S (fun x => (⟨f x, hf x⟩ : V)) :=
  of_isOpenEmbedding_comp hV.isOpenEmbedding_subtypeVal h

/-- Being a slice embedding is invariant under a homeomorphism of the ambient space. -/
theorem homeomorph_comp (h : IsSliceEmbedding S f) (e : M ≃ₜ P) : IsSliceEmbedding S (e ∘ f) :=
  h.isOpenEmbedding_comp e.isOpenEmbedding

/-- Being a slice embedding only depends on the model space up to homeomorphism, the slice being
transported along. -/
theorem transHomeomorph (h : IsSliceEmbedding S f) (e : F ≃ₜ F') : IsSliceEmbedding (e '' S) f := by
  refine ⟨h.isEmbedding, fun x => ?_⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  refine ⟨φ.trans e.toOpenPartialHomeomorph, ?_, hφ.transHomeomorph e⟩
  rw [OpenPartialHomeomorph.trans_source]
  simpa using hφx

/-- A product of slice embeddings is a slice embedding for the product slice: a product of slice
charts is a slice chart. -/
theorem prodMap {S' : Set F'} {g : N' → P} (h : IsSliceEmbedding S f) (h' : IsSliceEmbedding S' g) :
    IsSliceEmbedding (S ×ˢ S') (Prod.map f g) := by
  refine ⟨h.isEmbedding.prodMap h'.isEmbedding, fun x => ?_⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x.1
  obtain ⟨ψ, hψx, hψ⟩ := h'.exists_isSliceChart x.2
  refine ⟨φ.prod ψ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.prod_source]
    exact ⟨hφx, hψx⟩
  · rw [range_prodMap]
    exact hφ.prod hψ

/-- A slice embedding for the full model space is an open embedding. -/
theorem isOpenEmbedding (h : IsSliceEmbedding (univ : Set F) f) : IsOpenEmbedding f := by
  refine ⟨h.isEmbedding, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  exact Filter.mem_of_superset (φ.open_source.mem_nhds hφx) (isSliceChart_univ_iff.1 hφ)

/-- The image of a slice embedding is locally closed whenever the model slice is locally closed.
Thus an embedding whose image fails local closedness cannot be a slice embedding for such a
model slice. -/
theorem isLocallyClosed_range (h : IsSliceEmbedding S f) (hS : IsLocallyClosed S) :
    IsLocallyClosed (range f) := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  refine isLocallyClosed_iff_isLocallyClosedAt.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr ?_
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  -- Shrink the chart to the part of its source where the open half of the slice already holds;
  -- there the image is cut out by the closed half alone.
  set W := φ.source ∩ φ ⁻¹' U
  have hW : IsOpen W := φ.isOpen_inter_preimage hU
  have hxW : f x ∈ W := ⟨hφx, ((hφ.mem_iff hφx).1 (mem_range_self x)).1⟩
  refine ⟨W, hW.mem_nhds hxW, ?_⟩
  -- `U ↓∩ s` is notation for `Subtype.val ⁻¹' s`, so the goal is literally about that preimage.
  have hpre : ((Subtype.val : W → M) ⁻¹' range f) = (fun y : W => φ ↑y) ⁻¹' Z :=
    Set.ext fun y => (hφ.mem_iff y.property.1).trans (and_iff_right y.property.2)
  rw [hpre]
  exact hZ.preimage (φ.continuousOn.mono inter_subset_left).domRestrict

end IsSliceEmbedding

/-- An open embedding into a space charted on `F` is a slice embedding for the full model space. -/
theorem isSliceEmbedding_univ_of_isOpenEmbedding [ChartedSpace F M] (h : IsOpenEmbedding f) :
    IsSliceEmbedding (univ : Set F) f := by
  refine ⟨h.isEmbedding, fun x => ?_⟩
  refine ⟨(chartAt F (f x)).restrOpen (range f) h.isOpen_range,
    ⟨mem_chart_source F (f x), mem_range_self x⟩, ?_⟩
  exact isSliceChart_univ_iff.2 fun _ hy => hy.2

/-- Codimension zero: a map into a space charted on `F` is a slice embedding for the whole model
space exactly when it is an open embedding. -/
theorem isSliceEmbedding_univ_iff [ChartedSpace F M] :
    IsSliceEmbedding (univ : Set F) f ↔ IsOpenEmbedding f :=
  ⟨IsSliceEmbedding.isOpenEmbedding, isSliceEmbedding_univ_of_isOpenEmbedding⟩

section StandardSlice

variable [Zero F']

namespace IsLocallyFlat

/-- A locally flat embedding is in particular a topological embedding. -/
theorem isEmbedding (h : IsLocallyFlat F F' f) : IsEmbedding f :=
  IsSliceEmbedding.isEmbedding h

/-- The defining charts of a locally flat embedding: around every point of the image there is a
chart of the ambient space, with values in `F × F'`, carrying the image onto the standard
coordinate slice. This is the eliminator consumers use to get hold of a flattening chart. -/
theorem exists_isSliceChart (h : IsLocallyFlat F F' f) (x : N) :
    ∃ φ : OpenPartialHomeomorph M (F × F'), f x ∈ φ.source ∧
      IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set F')) (range f) :=
  IsSliceEmbedding.exists_isSliceChart h x

/-- A locally flat embedding is continuous. -/
theorem continuous (h : IsLocallyFlat F F' f) : Continuous f :=
  h.isEmbedding.continuous

/-- A locally flat embedding is injective. -/
theorem injective (h : IsLocallyFlat F F' f) : Function.Injective f :=
  h.isEmbedding.injective

/-- Local flatness is inherited by the restriction to an open subset of the domain. -/
theorem restrict (h : IsLocallyFlat F F' f) {U : Set N} (hU : IsOpen U) :
    IsLocallyFlat F F' (f ∘ ((↑) : U → N)) :=
  IsSliceEmbedding.restrict h hU

/-- For a topological embedding `f`, local flatness is a local property of the domain: if every
point of `N` has an open neighbourhood on which the restriction of `f` is locally flat, then `f` is
locally flat. The embedding hypothesis does not follow from the local ones, since a map can be
injective near every point without being injective. -/
theorem of_forall_exists_isOpen (hf : IsEmbedding f)
    (h : ∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsLocallyFlat F F' (f ∘ ((↑) : U → N))) :
    IsLocallyFlat F F' f :=
  IsSliceEmbedding.of_forall_exists_isOpen hf h

/-- Local flatness is invariant under precomposition with a homeomorphism of the domain. -/
theorem comp_homeomorph (h : IsLocallyFlat F F' f) (e : N' ≃ₜ N) : IsLocallyFlat F F' (f ∘ e) :=
  IsSliceEmbedding.comp_homeomorph h e

/-- Local flatness is invariant under precomposition with an open embedding of the domain. -/
theorem comp_isOpenEmbedding {e : N' → N} (h : IsLocallyFlat F F' f) (he : IsOpenEmbedding e) :
    IsLocallyFlat F F' (f ∘ e) :=
  IsSliceEmbedding.comp_isOpenEmbedding h he

/-- Pushing a locally flat embedding forward along an open embedding of the ambient space keeps it
locally flat. Taking `g` the inclusion of an open subset, this is the statement that a locally flat
embedding into an open subset is locally flat into the whole space. -/
theorem isOpenEmbedding_comp {g : M → P} (h : IsLocallyFlat F F' f) (hg : IsOpenEmbedding g) :
    IsLocallyFlat F F' (g ∘ f) :=
  IsSliceEmbedding.isOpenEmbedding_comp h hg

/-- Conversely, an embedding that becomes locally flat after an open embedding of the ambient space
was already locally flat. -/
theorem of_isOpenEmbedding_comp {g : M → P} (hg : IsOpenEmbedding g)
    (h : IsLocallyFlat F F' (g ∘ f)) : IsLocallyFlat F F' f :=
  IsSliceEmbedding.of_isOpenEmbedding_comp hg h

/-- Corestriction: a locally flat embedding whose image lies in an open subset `V` of the ambient
space is locally flat as a map into `V`. -/
theorem codRestrict (h : IsLocallyFlat F F' f) {V : Set M} (hV : IsOpen V) (hf : ∀ x, f x ∈ V) :
    IsLocallyFlat F F' (fun x => (⟨f x, hf x⟩ : V)) :=
  IsSliceEmbedding.codRestrict h hV hf

/-- Local flatness is invariant under a homeomorphism of the ambient space. -/
theorem homeomorph_comp (h : IsLocallyFlat F F' f) (e : M ≃ₜ P) : IsLocallyFlat F F' (e ∘ f) :=
  IsSliceEmbedding.homeomorph_comp h e

/-- Local flatness only depends on the complementary model up to a homeomorphism fixing the
origin. -/
theorem transHomeomorph {F'' : Type*} [TopologicalSpace F''] [Zero F''] (h : IsLocallyFlat F F' f)
    (e : F' ≃ₜ F'') (he : e 0 = 0) : IsLocallyFlat F F'' f := by
  have hS : (Homeomorph.refl F).prodCongr e '' ((univ : Set F) ×ˢ ({0} : Set F')) =
      (univ : Set F) ×ˢ ({0} : Set F'') := by
    ext ⟨a, b⟩
    simp [he, eq_comm]
  have h' := IsSliceEmbedding.transHomeomorph h ((Homeomorph.refl F).prodCongr e)
  rwa [hS] at h'

/-- Local flatness is preserved by an open embedding `e : F → G` of the tangential model into
another space: the flattening charts, composed with `e × id`, take values in `G × F'` and still
carry the image onto the standard slice. For instance a locally flat embedding modelled on `ℝⁿ` is
one modelled on a half-space, which contains a copy of `ℝⁿ` as an open subset. -/
theorem transIsOpenEmbedding {G : Type*} [TopologicalSpace G] (h : IsLocallyFlat F F' f)
    {e : F → G} (he : IsOpenEmbedding e) : IsLocallyFlat G F' f := by
  refine ⟨h.isEmbedding, fun x => ?_⟩
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  have : Nonempty (F × F') := ⟨φ (f x)⟩
  have he' : IsOpenEmbedding (Prod.map e (id : F' → F')) := he.prodMap .id
  refine ⟨φ.trans (he'.toOpenPartialHomeomorph _), by simpa using hφx,
    isSliceChart_iff.2 fun y hy => ?_⟩
  rw [OpenPartialHomeomorph.trans_source] at hy
  rw [OpenPartialHomeomorph.trans_apply, hφ.mem_iff hy.1,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  simp

/-- The flattening step of `TauCeti.IsLocallyFlat.comp`. Assume that `g ∘ f` is an embedding, that
`g` is injective, and that around each point `x` of the domain there is a compatible pair of charts:
a chart `ψ` of `P` at `g (f x)` and a flattening chart `φ` of `M` for `f` such that `ψ` reads the
intermediate coordinates off `φ` along `g`, in the sense `ψ (g y) = (φ y, 0)` for `y` in the source
of `φ` with `g y` in the source of `ψ`, such that `ψ` sees no more of `range g` than `φ` charts, and
such that on its source `ψ` detects `range g` from the vanishing of the outer coordinate. Then
that same `ψ` flattens `g ∘ f`, whose complementary model is the product of the two complementary
models. Only the stated half of the
flattening of `range g` by `ψ` is assumed: the other half follows from the agreement
`ψ (g y) = (φ y, 0)` and the inclusion `ψ.source ∩ range g ⊆ g '' φ.source`. Likewise
`f x ∈ φ.source` is not assumed, since that inclusion and injectivity of `g` already give it. -/
private theorem of_compatible_isSliceChart {G' : Type*} [TopologicalSpace G'] [Zero G'] {g : M → P}
    (hgf : IsEmbedding (g ∘ f)) (hg : Function.Injective g)
    (hcompat : ∀ x : N, ∃ ψ : OpenPartialHomeomorph P ((F × F') × G'),
      ∃ φ : OpenPartialHomeomorph M (F × F'), g (f x) ∈ ψ.source ∧
        (∀ p ∈ ψ.source, (ψ p).2 = 0 → p ∈ range g) ∧
        IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set F')) (range f) ∧
        ψ.source ∩ range g ⊆ g '' φ.source ∧
        ∀ y ∈ φ.source, g y ∈ ψ.source → ψ (g y) = (φ y, 0)) :
    IsLocallyFlat F (F' × G') (g ∘ f) := by
  -- In the model `(F × F') × G'` of `P` the composite is flattened onto the iterated slice; the
  -- standard slice of `F × (F' × G')` is that one after reassociating the coordinates.
  have key : IsSliceEmbedding (((univ : Set F) ×ˢ ({0} : Set F')) ×ˢ ({0} : Set G')) (g ∘ f) := by
    refine ⟨hgf, fun x => ?_⟩
    obtain ⟨ψ, φ, hψx, hψ, hφ, hsub, hagree⟩ := hcompat x
    refine ⟨ψ, hψx, isSliceChart_iff.2 fun p hp => ?_⟩
    constructor
    · intro hpf
      obtain ⟨y, hy, rfl⟩ := hsub ⟨hp, range_comp_subset_range f g hpf⟩
      obtain ⟨x', hx'⟩ := hpf
      rw [Function.comp_apply] at hx'
      rw [hagree y hy hp]
      exact ⟨(hφ.mem_iff hy).1 ⟨x', hg hx'⟩, rfl⟩
    · intro hps
      obtain ⟨y, hy, rfl⟩ := hsub ⟨hp, hψ p hp hps.2⟩
      rw [hagree y hy hp] at hps
      obtain ⟨x', hx'⟩ := (hφ.mem_iff hy).2 hps.1
      exact ⟨x', by rw [Function.comp_apply, hx']⟩
  have himage : Homeomorph.prodAssoc F F' G' ''
      (((univ : Set F) ×ˢ ({0} : Set F')) ×ˢ ({0} : Set G')) =
      (univ : Set F) ×ˢ ({0} : Set (F' × G')) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext ⟨a, b, c⟩
    simp [Homeomorph.prodAssoc, Prod.ext_iff]
  have hcomp := key.transHomeomorph (Homeomorph.prodAssoc F F' G')
  rw [himage] at hcomp
  exact hcomp

/-- **Composition of locally flat embeddings**: if `f : N → M` is locally flat with model `F × F'`
and `g : M → P` is locally flat with model `(F × F') × G'`, then `g ∘ f` is locally flat with model
`F × (F' × G')`, the complementary models multiplying. No compatibility between the flattening
charts of `f` and `g` is assumed. -/
theorem comp {G' : Type*} [TopologicalSpace G'] [Zero G'] {g : M → P}
    (hg : IsLocallyFlat (F × F') G' g) (hf : IsLocallyFlat F F' f) :
    IsLocallyFlat F (F' × G') (g ∘ f) := by
  refine of_compatible_isSliceChart (hg.isEmbedding.comp hf.isEmbedding) hg.injective fun x => ?_
  obtain ⟨ψ, hψx, hψ⟩ := hg.exists_isSliceChart (f x)
  obtain ⟨φ, hφx, hφ⟩ := hf.exists_isSliceChart x
  -- `θ` is the chart of `M` induced by `ψ` along `g`, reading the tangential coordinate of `ψ`.
  have : Nonempty (range g) := ⟨⟨g (f x), mem_range_self _⟩⟩
  let θ := hg.isEmbedding.toHomeomorph.transOpenPartialHomeomorph hψ.subtypeChart
  have hθs : ∀ y, y ∈ θ.source ↔ g y ∈ ψ.source := fun y => by simp [θ]
  have hθ : ∀ y ∈ θ.source, (θ y, (0 : G')) = ψ (g y) := fun y hy => by
    simpa [θ] using hψ.mk_fst_zero_eq ((hθs y).1 hy) (mem_range_self y)
  -- `Ψ` changes the tangential coordinates of `ψ` from those of `θ` to those of `φ`.
  let Ψ := ψ.trans ((θ.symm.trans φ).prod (OpenPartialHomeomorph.refl G'))
  have hΨs : ∀ p ∈ Ψ.source, p ∈ ψ.source := fun p hp => by
    rw [OpenPartialHomeomorph.trans_source] at hp
    exact hp.1
  have hΨ : ∀ y ∈ θ.source, g y ∈ Ψ.source ↔ y ∈ φ.source := fun y hy => by
    simp [Ψ, (hθs y).1 hy, ← hθ y hy, θ.map_source hy, θ.left_inv hy]
  refine ⟨Ψ, φ.restrOpen θ.source θ.open_source, (hΨ _ ((hθs _).2 hψx)).2 hφx,
    fun p hp hp2 => (hψ.mem_iff (hΨs p hp)).2 ⟨mem_univ _, by simpa [Ψ] using hp2⟩,
    isSliceChart_iff.2 fun y hy => hφ.mem_iff hy.1, ?_, ?_⟩
  · rintro p ⟨hp, y, rfl⟩
    have hy : y ∈ θ.source := (hθs y).2 (hΨs _ hp)
    exact ⟨y, ⟨(hΨ y hy).1 hp, hy⟩, rfl⟩
  · rintro y ⟨-, hy⟩ -
    simp [Ψ, ← hθ y hy, θ.left_inv hy]

/-- A product of locally flat embeddings is locally flat, the models multiplying: the product of
two standard slices is the standard slice of the product, after the permutation of coordinates
exchanging the two middle factors. -/
theorem prodMap {G G' : Type*} [TopologicalSpace G] [TopologicalSpace G'] [Zero G'] {g : N' → P}
    (h : IsLocallyFlat F F' f) (h' : IsLocallyFlat G G' g) :
    IsLocallyFlat (F × G) (F' × G') (Prod.map f g) := by
  have himage : Homeomorph.prodProdProdComm F F' G G' ''
      (((univ : Set F) ×ˢ ({0} : Set F')) ×ˢ ((univ : Set G) ×ˢ ({0} : Set G'))) =
      (univ : Set (F × G)) ×ˢ ({0} : Set (F' × G')) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext ⟨⟨a, c⟩, b, d⟩
    simp [Homeomorph.prodProdProdComm, Prod.ext_iff]
  have hprod := (IsSliceEmbedding.prodMap h h').transHomeomorph
    (Homeomorph.prodProdProdComm F F' G G')
  rw [himage] at hprod
  exact hprod

/-- The product of a locally flat embedding with an open embedding into a space charted on `G` is
locally flat, with the same complementary model: the product of a flattening chart with a chart of
the open image is a flattening chart, once the new factor is moved into the tangential model. -/
theorem prodMap_of_isOpenEmbedding {G P : Type*} [TopologicalSpace G] [TopologicalSpace P]
    [ChartedSpace G P] {g : N' → P} (h : IsLocallyFlat F F' f) (hg : IsOpenEmbedding g) :
    IsLocallyFlat (F × G) F' (Prod.map f g) := by
  let e : (F × F') × G ≃ₜ (F × G) × F' :=
    (Homeomorph.prodAssoc F F' G).trans
      (((Homeomorph.refl F).prodCongr (Homeomorph.prodComm F' G)).trans
        (Homeomorph.prodAssoc F G F').symm)
  have himage : e '' (((univ : Set F) ×ˢ ({0} : Set F')) ×ˢ (univ : Set G)) =
      (univ : Set (F × G)) ×ˢ ({0} : Set F') := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext ⟨⟨a, c⟩, b⟩
    simp [e, Homeomorph.prodAssoc, Homeomorph.prodComm, Homeomorph.prodCongr]
  have hprod := (IsSliceEmbedding.prodMap h
    (isSliceEmbedding_univ_of_isOpenEmbedding hg)).transHomeomorph e
  rw [himage] at hprod
  exact hprod

/-- The image of a locally flat embedding is locally closed as soon as the origin of the
complementary model is closed, since the standard slice is then closed. This necessary condition
does not distinguish locally flat embeddings from wild embeddings with closed image. -/
theorem isLocallyClosed_range (h : IsLocallyFlat F F' f) (h0 : IsClosed ({0} : Set F')) :
    IsLocallyClosed (range f) :=
  IsSliceEmbedding.isLocallyClosed_range h (isClosed_univ.prod h0).isLocallyClosed

end IsLocallyFlat

/-- Local flatness is exactly being a slice embedding for the standard coordinate slice
`F × {0}` of `F × F'`. This is the characterisation to use downstream, where the definition of
`TauCeti.IsLocallyFlat` is not unfolded. -/
theorem isLocallyFlat_iff_isSliceEmbedding :
    IsLocallyFlat F F' f ↔ IsSliceEmbedding ((univ : Set F) ×ˢ ({0} : Set F')) f :=
  Iff.rfl

/-- Local flatness spelled out pointwise: `f` is a topological embedding, and around every point of
its image there is an ambient chart in which the image is exactly the vanishing locus of the
complementary coordinates. -/
theorem isLocallyFlat_iff :
    IsLocallyFlat F F' f ↔ IsEmbedding f ∧ ∀ x : N, ∃ φ : OpenPartialHomeomorph M (F × F'),
      f x ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ range f ↔ (φ y).2 = 0 := by
  have key : ∀ φ : OpenPartialHomeomorph M (F × F'),
      IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set F')) (range f) ↔
        ∀ y ∈ φ.source, y ∈ range f ↔ (φ y).2 = 0 := fun φ => by
    rw [isSliceChart_iff]
    simp
  exact ⟨fun h => ⟨h.isEmbedding,
      fun x => (h.exists_isSliceChart x).imp fun φ hφ => ⟨hφ.1, (key φ).1 hφ.2⟩⟩,
    fun h => ⟨h.1, fun x => (h.2 x).imp fun φ hφ => ⟨hφ.1, (key φ).2 hφ.2⟩⟩⟩

/-- Codimension zero, with no chart on the ambient space: a locally flat map with a trivial
complementary model is an open embedding. Its converse over a space charted on `F` is
`Topology.IsOpenEmbedding.isLocallyFlat`, and the two together are
`TauCeti.isLocallyFlat_iff_isOpenEmbedding`. -/
theorem IsLocallyFlat.isOpenEmbedding [Subsingleton F'] (h : IsLocallyFlat F F' f) :
    IsOpenEmbedding f := by
  rw [isLocallyFlat_iff_isSliceEmbedding, show ({0} : Set F') = univ from
    eq_univ_of_forall fun _ => Subsingleton.elim _ _, univ_prod_univ] at h
  exact h.isOpenEmbedding

/-- **Open embeddings are locally flat in codimension zero.** An open embedding into a space
charted on `F` is locally flat with tangential model `F` and a trivial complementary model `F'`:
the charts of the ambient space, restricted to the image, are slice charts once `F` is identified
with `F × F'`. With `TauCeti.IsLocallyFlat.isOpenEmbedding` this characterizes local flatness in
codimension zero over such a space, see `TauCeti.isLocallyFlat_iff_isOpenEmbedding`. -/
theorem _root_.Topology.IsOpenEmbedding.isLocallyFlat [Subsingleton F'] [ChartedSpace F M]
    (h : IsOpenEmbedding f) : IsLocallyFlat F F' f := by
  let : Unique F' := uniqueOfSubsingleton 0
  have hslice := (isSliceEmbedding_univ_of_isOpenEmbedding h).transHomeomorph
    (Homeomorph.prodUnique F F').symm
  rw [image_univ_of_surjective (Homeomorph.surjective _)] at hslice
  rwa [isLocallyFlat_iff_isSliceEmbedding, show ({0} : Set F') = univ from
    eq_univ_of_forall fun _ => Subsingleton.elim _ _, univ_prod_univ]

/-- Codimension zero: with a trivial complementary model, over a space charted on `F`, locally flat
is exactly open embedding. In particular local flatness is strictly stronger than embedding: not
every embedding is locally flat. -/
theorem isLocallyFlat_iff_isOpenEmbedding [Subsingleton F'] [ChartedSpace F M] :
    IsLocallyFlat F F' f ↔ IsOpenEmbedding f :=
  ⟨IsLocallyFlat.isOpenEmbedding, IsOpenEmbedding.isLocallyFlat⟩

/-- The standard local model: over a space `N` charted on `F`, the inclusion of `N` as the slice
`N × {0}` of `N × F'` is locally flat, its flattening charts being the charts of `N` times the
identity. With `N = F = ℝⁿ` and `F' = ℝᵏ` this is the coordinate slice `ℝⁿ × {0} ⊆ ℝⁿ⁺ᵏ` that local
flatness is modelled on. -/
theorem isLocallyFlat_prodMkLeft [ChartedSpace F N] :
    IsLocallyFlat F F' (fun x : N => (x, (0 : F'))) := by
  refine ⟨isEmbedding_prodMkLeft 0, fun x => ⟨(chartAt F x).prod (OpenPartialHomeomorph.refl F'),
    ⟨mem_chart_source F x, mem_univ _⟩, isSliceChart_iff.2 fun p _ => ?_⟩⟩
  simp [Prod.ext_iff, eq_comm]

end StandardSlice

/-! ### Graphs -/

section Graph

/-- The graph of a continuous map from a space `E` charted on `H` to a topological additive group
is locally flat, with tangential model `H` and complementary model `F`. With `H = E` this is the
graph of a map out of a topological space with the space itself as tangential model. -/
theorem isLocallyFlat_graph
    {E F H : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace H] [AddGroup F]
    [IsTopologicalAddGroup F] [ChartedSpace H E] (f : E → F) (hf : Continuous f) :
    IsLocallyFlat H F (fun x : E => (x, f x)) := by
  let shear : E × F ≃ₜ E × F :=
    { toFun := fun p => (p.1, p.2 + f p.1)
      invFun := fun p => (p.1, p.2 - f p.1)
      left_inv := by
        intro p
        simp
      right_inv := by
        intro p
        simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst)) }
  have h := (isLocallyFlat_prodMkLeft (N := E) (F := H) (F' := F)).homeomorph_comp shear
  convert h using 1
  ext x
  · rfl
  · dsimp [Function.comp_apply, shear]
    simp only [zero_add]

/-- If `f` is continuous on an open set `s`, its graph parametrized by `s` is locally flat in the
ambient product `E × F`, with complementary model `F`. This is the local graph form used when a
map is described on an open coordinate domain. -/
theorem _root_.ContinuousOn.isLocallyFlat_graph_of_isOpen
    {E F : Type*} [TopologicalSpace E]
    [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {f : E → F} {s : Set E} (hf : ContinuousOn f s) (hs : IsOpen s) :
    IsLocallyFlat s F (fun x : s => ((x.val, f x.val) : E × F)) := by
  have hcont : Continuous (s.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hgraph : IsLocallyFlat s F (fun x : s => (x, s.domRestrict f x)) := by
    apply TauCeti.isLocallyFlat_graph
    exact hcont
  have hopen : Topology.IsOpenEmbedding (Prod.map (Subtype.val : s → E) (id : F → F)) :=
    hs.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  exact hgraph.isOpenEmbedding_comp hopen

/-- A continuous map is locally flat when an ambient homeomorphism presents its image as a graph.
The section equation `(Φ (f x)).1 = x` identifies `f` with the graph of the second coordinate of
`Φ ∘ f`, and the conclusion gives local flatness with complementary model `F` and tangential
model any `H` in which `E` is charted. -/
theorem _root_.Continuous.isLocallyFlat_of_homeomorph_graph
    {E M F H : Type*} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace F]
    [TopologicalSpace H] [AddGroup F] [IsTopologicalAddGroup F] [ChartedSpace H E]
    {f : E → M} (hf : Continuous f) (Φ : M ≃ₜ E × F)
    (hΦ : ∀ x, (Φ (f x)).1 = x) :
    IsLocallyFlat H F f := by
  let g : E → F := fun x => (Φ (f x)).2
  have hg : Continuous g := by
    apply continuous_snd.comp
    exact Φ.continuous.comp hf
  have hgraph : IsLocallyFlat H F (fun x => (x, g x)) :=
    TauCeti.isLocallyFlat_graph g hg
  have htransport := hgraph.homeomorph_comp Φ.symm
  convert htransport using 1
  funext x
  apply Φ.injective
  rw [Function.comp_apply, Φ.apply_symm_apply]
  exact Prod.ext (hΦ x) rfl

variable [AddGroup F'] [IsTopologicalAddGroup F']

/-- **A graph is flat.** Let `Φ` identify `M` with `F × F'`, and let `g : F → M` be a continuous
section of the first coordinate of `Φ`, so that `Φ ∘ g` is the graph of the continuous map
`s ↦ (Φ (g s)).2`. If on an open set `U` the set `A` agrees with the range of `g`, then shearing
`Φ` by that map, and restricting to `U`, gives a chart with source `U` flattening `A` onto the
standard slice `F × {0}`. -/
theorem exists_isSliceChart_of_inter_eq_inter_range (Φ : M ≃ₜ F × F') {g : F → M}
    (hg : Continuous g) (hΦg : ∀ s, (Φ (g s)).1 = s) {U A : Set M} (hU : IsOpen U)
    (hA : U ∩ A = U ∩ range g) :
    ∃ φ : OpenPartialHomeomorph M (F × F'), φ.source = U ∧
      IsSliceChart φ ((univ : Set F) ×ˢ ({0} : Set F')) A := by
  set k : F → F' := fun s => (Φ (g s)).2
  have hk : Continuous k := continuous_snd.comp (Φ.continuous.comp hg)
  let shear : F × F' ≃ₜ F × F' :=
    { toFun := fun q => (q.1, q.2 - k q.1)
      invFun := fun q => (q.1, q.2 + k q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(Φ.trans shear).toOpenPartialHomeomorph.restrOpen U hU, by simp, ?_⟩
  refine isSliceChart_iff.2 fun y hy => ?_
  replace hy : y ∈ U := by simpa using hy
  have hyA : y ∈ A ↔ y ∈ range g := by
    simpa [hy] using congrArg (y ∈ ·) hA
  -- `y` lies on the graph exactly when it is the point of the graph over its first coordinate.
  have hgraph : y ∈ range g ↔ (Φ y).2 = k (Φ y).1 := by
    constructor
    · rintro ⟨s, rfl⟩
      simp [k, hΦg]
    · intro he
      refine ⟨(Φ y).1, Φ.injective (Prod.ext (hΦg _) he.symm)⟩
  simp [hyA, hgraph, shear, sub_eq_zero]

end Graph

/-!
### Local product neighbourhoods

A flattening chart is already a local trivialisation once its target has been shrunk to a box, so
a locally flat embedding has local product neighbourhoods in any codimension.
-/

section ProductNeighborhood

variable {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ G] in
/-- The zero slice of a slice chart whose target is a box `u ×ˢ ball 0 r` has, as image of `u`
under the chart inverse, the part of `A` lying in the chart source. -/
private theorem range_symm_zero_eq_inter {ψ : OpenPartialHomeomorph M (F × G)} {A : Set M}
    {u : Set F} {r : ℝ} (hr : 0 < r) (hψt : ψ.target = u ×ˢ ball (0 : G) r)
    (hψ : IsSliceChart ψ ((univ : Set F) ×ˢ ({0} : Set G)) A) :
    range (fun v : u => ψ.symm ((v : F), (0 : G))) = ψ.source ∩ A := by
  ext m
  constructor
  · rintro ⟨v, rfl⟩
    have hmem : ((v : F), (0 : G)) ∈ ψ.target := by
      rw [hψt]; exact ⟨v.property, mem_ball_self hr⟩
    exact ⟨ψ.map_target hmem, hψ.symm_mk_zero_mem hmem⟩
  · rintro ⟨hms, hmr⟩
    have h1 : (ψ m).1 ∈ u := by
      have hmt := ψ.map_source hms
      rw [hψt] at hmt
      exact hmt.1
    refine ⟨⟨(ψ m).1, h1⟩, ?_⟩
    simpa only [hψ.mk_fst_zero_eq hms hmr] using ψ.left_inv hms

/-- For a topological embedding `f` and a slice chart `ψ` for `range f` whose target is a box
`u ×ˢ ball 0 r`, the product of the part of the domain lying under the chart with the complementary
model embeds openly into the ambient space, by a map that restricts to `f` on the zero slice. This
is the geometric content of the local product statement; the general case reduces to it by
shrinking the chart. -/
private theorem exists_isOpenEmbedding_prod_of_target_eq_prod {ψ : OpenPartialHomeomorph M (F × G)}
    {u : Set F} {r : ℝ} (hr : 0 < r) (hψt : ψ.target = u ×ˢ ball (0 : G) r)
    (hψ : IsSliceChart ψ ((univ : Set F) ×ˢ ({0} : Set G)) (range f)) (hf : IsEmbedding f) :
    ∃ b : (f ⁻¹' ψ.source) × G → M,
      IsOpenEmbedding b ∧ ∀ y : (f ⁻¹' ψ.source), b (y, 0) = f y := by
  obtain ⟨σ, hσe, hσ0⟩ := OpenPartialHomeomorph.exists_isOpenEmbedding_prod_symm_zero hr hψt
  -- The zero slice of `σ` and the restriction of `f` are two embeddings with the same image.
  set e₁ : (f ⁻¹' ψ.source) → M := f ∘ ((↑) : (f ⁻¹' ψ.source) → N) with he₁
  set e₂ : u → M := fun v => σ (v, 0) with he₂
  have hr₁ : range e₁ = ψ.source ∩ range f := by
    rw [he₁, range_comp, Subtype.range_coe, image_preimage_eq_inter_range]
  have hr₂ : range e₂ = ψ.source ∩ range f := by
    rw [← range_symm_zero_eq_inter hr hψt hψ]
    exact congrArg range (funext hσ0)
  -- Two embeddings with the same image have homeomorphic domains, over the ambient space.
  have hb₁ : IsEmbedding e₁ := hf.comp IsEmbedding.subtypeVal
  have hb₂ : IsEmbedding e₂ := hσe.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hkey : ∀ z : range e₂, e₂ (hb₂.toHomeomorph.symm z) = (z : M) := fun z => by
    rw [← Topology.IsEmbedding.toHomeomorph_apply_coe hb₂]
    exact congrArg Subtype.val (hb₂.toHomeomorph.apply_symm_apply z)
  set η : (f ⁻¹' ψ.source) ≃ₜ u :=
    hb₁.toHomeomorph.trans ((Homeomorph.setCongr (hr₁.trans hr₂.symm)).trans hb₂.toHomeomorph.symm)
    with hη
  refine ⟨σ ∘ Prod.map η id, hσe.comp (η.isOpenEmbedding.prodMap IsOpenEmbedding.id), fun y => ?_⟩
  have hy : e₂ (η y) = e₁ y := by
    rw [hη, Homeomorph.trans_apply, Homeomorph.trans_apply, hkey, Homeomorph.setCongr_apply]
    exact Topology.IsEmbedding.toHomeomorph_apply_coe hb₁ y
  simpa [he₁, he₂] using hy

/-- A locally flat embedding has **local product neighbourhoods**: every point of the domain has
an open neighbourhood `U` such that an open subset of the ambient space is a product `U × G`, in
which the map is the zero slice.

The complementary model is only asked to be a real seminormed space, so this covers every
codimension. What is codimension-sensitive is patching these local products into a global one,
which is not proved here. -/
theorem IsLocallyFlat.exists_isOpenEmbedding_prod (h : IsLocallyFlat F G f) (x : N) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ b : U × G → M,
      IsOpenEmbedding b ∧ ∀ y : U, b (y, 0) = f y := by
  obtain ⟨φ, hφx, hφ⟩ := h.exists_isSliceChart x
  -- The chart reads `f x` on the zero slice.
  have hfx : φ (f x) = ((φ (f x)).1, (0 : G)) :=
    Prod.ext rfl ((hφ.mem_iff hφx).1 ⟨x, rfl⟩).2
  -- Shrink the chart until its target is a box.
  obtain ⟨u, w, hu, hw, hxu, h0w, huw⟩ :=
    isOpen_prod_iff.1 φ.open_target _ _ (hfx ▸ φ.map_source hφx)
  obtain ⟨r, hr, hrw⟩ := Metric.isOpen_iff.1 hw 0 h0w
  obtain ⟨ψ, -, hψs, hψt, hψ⟩ :=
    hφ.exists_target_eq (hu.prod isOpen_ball) fun z hz => huw ⟨hz.1, hrw hz.2⟩
  have hψx : f x ∈ ψ.source := by
    rw [hψs]
    exact ⟨hφx, by rw [mem_preimage, hfx]; exact ⟨hxu, mem_ball_self hr⟩⟩
  exact ⟨f ⁻¹' ψ.source, ψ.open_source.preimage h.continuous, hψx,
    exists_isOpenEmbedding_prod_of_target_eq_prod hr hψt hψ h.isEmbedding⟩

end ProductNeighborhood

end TauCeti
