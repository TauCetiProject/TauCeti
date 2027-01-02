/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Category.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Realization of simplicial maps

A simplicial vertex map extends affinely over each closed simplex to a continuous map of weak
realizations. Coordinates of vertices with the same image are added, so injectivity of the vertex
map is unnecessary. Identity and composition are preserved, and mutually inverse simplicial maps
induce a homeomorphism. These maps transport simplicial local models and their relabelings to the
polyhedra used in triangulations and piecewise-linear charts.

For a vertex map `f`, the barycentric coordinate at a target vertex `b` is the sum of the
source coordinates over vertices sent to `b`. On each face, the induced map is the affine
extension of `f` into the simplex on the image vertex set; `realizationMap_comp_faceInclusion`
characterizes this restriction. It maps the closed simplex on a face onto the closed simplex on the
image vertices, bijectively if the vertex map is injective on the face
(`PreAbstractSimplicialComplex.SimplicialMap.bijOn_realizationMap`), so on every closed simplex if
the simplicial map is non-degenerate. The induced map is injective exactly when the vertex map is.
`AbstractSimplicialComplex.linearExtension_realizationMap` expresses naturality of barycentric
extension under these maps.

## Main definitions

* `AbstractSimplicialComplex.StandardSimplex.map`: affine pushforward on a closed simplex.
* `AbstractSimplicialComplex.StandardSimplex.comap`: the inverse affine pullback for an injective
  vertex map, used to identify polyhedra under relabeling.
* `PreAbstractSimplicialComplex.SimplicialMap.realizationMap`: the induced continuous map.
* `PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph`: the homeomorphism induced by
  mutually inverse simplicial maps; in barycentric coordinates it is precomposition with the
  inverse vertex map (`PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_val`).
* `TauCeti.OrderedSimplicialComplexCat.realization`: geometric realization as a functor to
  `TopCat`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex.StandardSimplex

variable {α β : Type*} [DecidableEq β] {σ : Finset α}

/-- Push barycentric coordinates forward along a vertex map, adding weights when vertices are
identified. The resulting point lies in the simplex on the image vertex set. -/
def map (x : StandardSimplex σ) (f : α → β) : StandardSimplex (σ.image f) :=
  -- Mathlib's `Finsupp.lmapDomain` and `LinearMap.image_convexHull` give the simplex image.
  ⟨Finsupp.mapDomain f x.val, by
    classical
    have h := mem_image_of_mem (Finsupp.lmapDomain ℝ ℝ f) x.property
    rw [(Finsupp.lmapDomain ℝ ℝ f).image_convexHull] at h
    simpa only [Finset.coe_image, image_image, Function.comp_def,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using h⟩

/-- The affine simplex map pushes forward its finitely supported coordinate vector. -/
@[simp]
theorem map_val (x : StandardSimplex σ) (f : α → β) :
    (StandardSimplex.map x f : β →₀ ℝ) = Finsupp.mapDomain f x.val := (rfl)

/-- A target barycentric coordinate is the sum of the source coordinates mapping to it. -/
theorem map_apply (x : StandardSimplex σ) (f : α → β) (b : β) :
    (StandardSimplex.map x f : β →₀ ℝ) b = ∑ a ∈ σ, if f a = b then x.val a else 0 := by
  classical
  rw [map_val, Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset x.val
    (StandardSimplex.support_subset x)]
  all_goals simp [Finsupp.single_apply, eq_comm]

/-- Affine pushforward between closed simplices is continuous for their coordinate topologies. -/
theorem continuous_map (f : α → β) :
    Continuous (fun x : StandardSimplex σ => StandardSimplex.map x f) := by
  classical
  -- The finite-face comparison transports Mathlib's `Convexity.StdSimplex.continuous_map`.
  let g : σ → σ.image f := fun a => ⟨f a, Finset.mem_image_of_mem f a.property⟩
  have h : Continuous (fun x : StandardSimplex σ =>
      (Finset.standardSimplexHomeomorph (σ.image f)).symm
        ((Finset.standardSimplexHomeomorph σ x).map g)) :=
    (Finset.standardSimplexHomeomorph (σ.image f)).symm.continuous.comp
      ((Convexity.StdSimplex.continuous_map ℝ g).comp
        (Finset.standardSimplexHomeomorph σ).continuous)
  convert h using 1
  funext x
  apply Subtype.ext
  rw [map_val, Finset.standardSimplexHomeomorph_symm_val, Convexity.StdSimplex.weights_map,
    ← Finsupp.mapDomain_comp]
  have hg : (Subtype.val : σ.image f → β) ∘ g = f ∘ (Subtype.val : σ → α) := rfl
  rw [hg, Finsupp.mapDomain_comp, ← Finset.standardSimplexHomeomorph_symm_val,
    Homeomorph.symm_apply_apply]

/-- The affine map from the closed simplex on `σ` to the closed simplex on its image under a vertex
map is surjective, also when vertices are identified. -/
theorem map_surjective (f : α → β) :
    Function.Surjective fun x : StandardSimplex σ => StandardSimplex.map x f := by
  classical
  intro y
  have hy : y.val ∈ (Finsupp.lmapDomain ℝ ℝ f) ''
      convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    rw [LinearMap.image_convexHull]
    simpa only [Finset.coe_image, image_image, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] using y.property
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext ((map_val _ f).trans hxy)⟩

/-- The affine map from the closed simplex on `σ` to the closed simplex on its image is injective if
the vertex map is injective on `σ`. -/
theorem map_injective {f : α → β} (hf : InjOn f σ) :
    Function.Injective fun x : StandardSimplex σ => StandardSimplex.map x f := fun x y hxy =>
  Subtype.ext <| Finsupp.mapDomain_injOn (σ : Set α) hf
    (Finset.coe_subset.2 (support_subset x)) (Finset.coe_subset.2 (support_subset y))
    (by simpa only [map_val] using congrArg Subtype.val hxy)

/-- Pull barycentric coordinates back along an injective vertex map. This is the inverse of
its affine pushforward on the simplex spanned by its image. -/
def comap {f : α ↪ β} (x : StandardSimplex (σ.image f)) : StandardSimplex σ :=
  ⟨Finsupp.comapDomain f x.val f.injective.injOn, by
    classical
    have h := mem_image_of_mem (Finsupp.lcomapDomain (R := ℝ) (M := ℝ) f f.injective) x.property
    rw [(Finsupp.lcomapDomain f f.injective).image_convexHull] at h
    simpa only [Finset.coe_image, image_image, Function.comp_def,
      Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single] using h⟩

/-- Pullback of a simplex point pulls back its finitely supported coordinate vector. -/
@[simp]
theorem comap_val {f : α ↪ β} (x : StandardSimplex (σ.image f)) :
    (comap (f := f) x : α →₀ ℝ) = Finsupp.comapDomain f x.val f.injective.injOn := (rfl)

/-- Pulling coordinates back after pushing them forward recovers a simplex point. -/
@[simp]
theorem comap_map (x : StandardSimplex σ) (f : α ↪ β) : comap (map x f) = x := by
  apply Subtype.ext
  rw [comap_val, map_val]
  exact Finsupp.comapDomain_mapDomain f f.injective _

/-- Pushing coordinates forward after pulling them back recovers an image-simplex point. -/
@[simp]
theorem map_comap {f : α ↪ β} (x : StandardSimplex (σ.image f)) : map (comap (f := f) x) f = x := by
  apply Subtype.ext
  rw [map_val, comap_val]
  exact Finsupp.mapDomain_comapDomain f f.injective x.val fun b hb => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (support_subset x hb)
    exact mem_range_self a

/-- **Reindexing along an injective vertex map.** A combination of vectors over the image simplex
with barycentric coordinates `x` is the combination over the original simplex with the pulled back
coordinates. -/
theorem sum_image_smul_eq_sum_comap_smul {N : Type*} [AddCommMonoid N] [Module ℝ N] {f : α ↪ β}
    (x : StandardSimplex (σ.image f)) (F : β → N) :
    ∑ a : σ.image f, x.val a • F a = ∑ a : σ, (comap (f := f) x).val a • F (f a) := by
  rw [Finset.sum_coe_sort (σ.image f) fun a => x.val a • F a,
    Finset.sum_image fun a _ a' _ haa' => f.injective haa',
    ← Finset.sum_coe_sort σ fun a => x.val (f a) • F (f a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comap_val, Finsupp.comapDomain_apply]

/-- Affine pullback between coordinate simplices is continuous, including on empty simplices. -/
theorem continuous_comap (f : α ↪ β) :
    Continuous (fun x : StandardSimplex (σ.image f) => comap (f := f) x) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro a
  have hc : Continuous (fun x : StandardSimplex (σ.image f) => (x.val : β → ℝ)) :=
    continuous_induced_dom
  simpa only [Function.comp_def, comap_val, Finsupp.comapDomain_apply] using
    (continuous_apply (f a)).comp hc

/-- Pulling coordinates back along an injective vertex map carries a segment in a closed simplex
to the segment between the pulled back endpoints. -/
@[simp]
theorem comap_lineMap {f : α ↪ β} (b x : StandardSimplex (σ.image f)) (t : unitInterval) :
    comap (f := f) (lineMap b x t) = lineMap (comap (f := f) b) (comap (f := f) x) t := by
  apply Subtype.ext
  ext a
  simp [AffineMap.lineMap_apply_module]

/-- Pushing coordinates forward along a vertex map carries a segment in a closed simplex to the
segment between the pushed forward endpoints. -/
@[simp]
theorem map_lineMap (b x : StandardSimplex σ) (f : α → β) (t : unitInterval) :
    map (lineMap b x t) f = lineMap (map b f) (map x f) t := by
  apply Subtype.ext
  simp only [map_val, coe_lineMap, AffineMap.lineMap_apply_module, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul]

end AbstractSimplicialComplex.StandardSimplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {P : AbstractSimplicialComplex γ}

/-- The continuous map of weak realizations induced by a simplicial map, affine on each face. -/
def realizationMap
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    C(Realization K, Realization L) where
  toFun x :=
    faceInclusion L ⟨(carrier K x).val.image f, f.map_face (carrier K x).property⟩
      (StandardSimplex.map ⟨x.val, mem_convexHull_carrier K x⟩ f)
  continuous_toFun := by
    -- Follow `AbstractSimplicialComplex.continuous_barycentricSubdivisionRealizationMap`:
    -- test continuity face by face in the weak topology.
    apply continuous_iff_faceInclusion.2
    intro σ
    convert (continuous_faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩).comp
      (StandardSimplex.continuous_map f (σ := σ.val)) using 1
    funext x
    apply Subtype.ext
    simp only [Function.comp_apply, faceInclusion_val, StandardSimplex.map_val]

/-- The induced map pushes forward barycentric coordinates, adding weights over each vertex
fiber. -/
@[simp]
theorem realizationMap_val
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (x : Realization K) :
    (f.realizationMap x : β →₀ ℝ) = Finsupp.mapDomain f x.val :=
  by simp only [realizationMap, ContinuousMap.coe_mk, faceInclusion_val, StandardSimplex.map_val]

/-- Restriction of the realization map to a face is its affine simplex map followed by the target
face inclusion. -/
theorem realizationMap_comp_faceInclusion
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (σ : Face K) :
    f.realizationMap ∘ faceInclusion K σ =
      faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩ ∘ fun x => StandardSimplex.map x f :=
  by
    funext x
    apply Subtype.ext
    simp only [Function.comp_apply, realizationMap_val, faceInclusion_val, StandardSimplex.map_val]

/-- The realization of a simplicial map sends the closed simplex on `σ` onto the closed simplex on
the image vertices. -/
theorem image_realizationMap_range_faceInclusion
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (σ : Face K) :
    f.realizationMap '' range (faceInclusion K σ) =
      range (faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩) := by
  rw [← range_comp, realizationMap_comp_faceInclusion, range_comp,
    (StandardSimplex.map_surjective f).range_eq, image_univ]

/-- **A simplicial map is bijective on the closed simplices whose vertices it separates.** If a
simplicial map is injective on the vertices of a face `σ`, its realization restricts to a bijection
from the closed simplex on `σ` onto the closed simplex on the image vertices. For a non-degenerate
map this holds for every `σ`. -/
theorem bijOn_realizationMap
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (σ : Face K) (hf : InjOn f (σ.val : Set α)) :
    BijOn f.realizationMap (range (faceInclusion K σ))
      (range (faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩)) := by
  rw [← image_realizationMap_range_faceInclusion]
  refine InjOn.bijOn_image ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have h := realizationMap_comp_faceInclusion f σ
  have hxy' := (congrFun h x).symm.trans (hxy.trans (congrFun h y))
  exact congrArg _ (StandardSimplex.map_injective hf
    ((isClosedEmbedding_faceInclusion L _).injective hxy'))

/-- A simplicial map sends each realization vertex to the realization of its image vertex. -/
@[simp]
theorem realizationMap_vertex
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (a : α) : f.realizationMap (vertex K a) = vertex L (f a) := by
  apply Subtype.ext
  simp only [realizationMap_val, vertex_val, Finsupp.mapDomain_single]

/-- Realization preserves the identity simplicial map. -/
@[simp]
theorem realizationMap_id [DecidableEq α] :
    (id K.toPreAbstractSimplicialComplex).realizationMap = ContinuousMap.id (Realization K) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [realizationMap_val, coe_id, Finsupp.mapDomain_id, ContinuousMap.id_apply]

/-- Realization preserves composition of simplicial maps. -/
@[simp]
theorem realizationMap_comp
    (g : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (g.comp f).realizationMap = g.realizationMap.comp f.realizationMap := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [realizationMap_val, coe_comp, Finsupp.mapDomain_comp, ContinuousMap.comp_apply]

/-- Relabelling along a vertex map `e` that factors as `s ∘ f`, for a simplicial map `s`, realizes
as relabelling along `f` followed by the realization of `s`. -/
theorem realizationMap_ofMapLE_of_eq_comp {f : α → β} {e : α → γ}
    (s : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    (he : e = s ∘ f)
    (h' : K.toPreAbstractSimplicialComplex.map e ≤ P.toPreAbstractSimplicialComplex) :
    ⇑(ofMapLE e h').realizationMap = s.realizationMap ∘ (ofMapLE f h).realizationMap := by
  subst he
  rw [show ofMapLE (s ∘ f) h' = s.comp (ofMapLE f h) from
      DFunLike.coe_injective (by rw [coe_ofMapLE, coe_comp, coe_ofMapLE]),
    realizationMap_comp, ContinuousMap.coe_comp]

/-- The simplicial realization of an inclusion agrees with the inclusion of polyhedra. -/
@[simp]
theorem realizationMap_inclusion [DecidableEq α] {L : AbstractSimplicialComplex α} (h : K ≤ L) :
    ⇑(inclusion h).realizationMap = AbstractSimplicialComplex.realizationMap h := by
  funext x
  apply Subtype.ext
  simp only [realizationMap_val, coe_inclusion, Finsupp.mapDomain_id,
    AbstractSimplicialComplex.realizationMap_val]

/-- The realization map is injective exactly when its vertex map is injective. -/
theorem realizationMap_injective_iff
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    Function.Injective f.realizationMap ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    apply vertex_injective K
    apply h
    simp only [realizationMap_vertex, hab]
  · intro hf x y hxy
    apply Subtype.ext
    apply Finsupp.mapDomain_injective hf
    simpa only [realizationMap_val] using congrArg Subtype.val hxy

variable [DecidableEq α]

/-- Mutually inverse simplicial maps induce a homeomorphism of their weak realizations. -/
def realizationHomeomorph
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) :
    Realization K ≃ₜ Realization L where
  toFun := f.realizationMap
  invFun := g.realizationMap
  left_inv x := by
    have h := congrArg (fun m => m.realizationMap x) hgf
    simpa only [realizationMap_comp, ContinuousMap.comp_apply, realizationMap_id,
      ContinuousMap.id_apply] using h
  right_inv x := by
    have h := congrArg (fun m => m.realizationMap x) hfg
    simpa only [realizationMap_comp, ContinuousMap.comp_apply, realizationMap_id,
      ContinuousMap.id_apply] using h
  continuous_toFun := f.realizationMap.continuous
  continuous_invFun := g.realizationMap.continuous

/-- The forward map of the realization homeomorphism is the given simplicial realization map. -/
@[simp]
theorem realizationHomeomorph_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) (x : Realization K) :
    f.realizationHomeomorph g hgf hfg x = f.realizationMap x := (rfl)

/-- The inverse of the realization homeomorphism is the inverse simplicial realization map. It is
not a simp lemma: simp rewrites the inverse with `realizationHomeomorph_symm` and then applies
`realizationHomeomorph_apply`. -/
theorem realizationHomeomorph_symm_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) (x : Realization L) :
    (f.realizationHomeomorph g hgf hfg).symm x = g.realizationMap x := (rfl)

/-- The inverse of the realization homeomorphism is the realization homeomorphism of the inverse
simplicial maps. -/
@[simp]
theorem realizationHomeomorph_symm
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) :
    (f.realizationHomeomorph g hgf hfg).symm = g.realizationHomeomorph f hfg hgf := (rfl)

/-- In barycentric coordinates, the realization of a simplicial isomorphism is precomposition
with the inverse vertex map. -/
theorem realizationHomeomorph_val
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f = id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) (x : Realization K) :
    ((f.realizationHomeomorph g hgf hfg x).val : β → ℝ) =
      Pi.compRightL ℝ (fun _ : α ↦ ℝ) g (x.val : α → ℝ) := by
  ext b
  have hb : f (g b) = b := by simpa using DFunLike.congr_fun hfg b
  rw [realizationHomeomorph_apply, realizationMap_val, Pi.compRightL_apply]
  conv_lhs => rw [← hb]
  exact Finsupp.mapDomain_apply_of_injective
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.injective_of_comp_eq_id f g hgf) _ _

/-- The realization of a simplicial map with a simplicial right inverse is surjective. -/
theorem realizationMap_surjective
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g = id L.toPreAbstractSimplicialComplex) :
    Function.Surjective f.realizationMap := fun y ↦
  ⟨g.realizationMap y, by
    have h := realizationMap_comp f g
    rw [hfg, realizationMap_id] at h
    exact (DFunLike.congr_fun h y).symm⟩

end PreAbstractSimplicialComplex.SimplicialMap

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

open _root_.AbstractSimplicialComplex

/-- Realization carries the support of a point to the vertex image of its support. It fires
before `realizationMap_val` rewrites the realization to a `Finsupp.mapDomain`. -/
@[simp↓]
theorem support_realizationMap {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (x : Realization K) :
    (f.realizationMap x).val.support = x.val.support.image f := by
  rw [_root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  exact Finsupp.support_mapDomain_of_nonneg (fun i ↦ Realization.nonneg K x i) f

/-- A simplicial map whose realization is surjective transports sets defined by support predicates
whenever those predicates correspond under the vertex map. -/
theorem image_realizationMap_ofPred_support {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Surjective f.realizationMap)
    {P : Finset α → Prop} {Q : Finset β → Prop}
    (hPQ : ∀ s, P s ↔ Q (s.image f)) :
    f.realizationMap '' {x | P x.val.support} = {y | Q y.val.support} := by
  simpa only [Set.preimage_ofPred_eq, support_realizationMap, ← hPQ] using
    Set.image_preimage_eq {y : Realization L | Q y.val.support} hf

/-- Relabelling a complex along an injective vertex map is injective on realizations. -/
theorem realizationMap_ofMapLE_injective {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {f : α → β}
    (hf : Function.Injective f)
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex) :
    Function.Injective
      (_root_.PreAbstractSimplicialComplex.SimplicialMap.ofMapLE f h).realizationMap :=
  (_root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr <| by
    rwa [_root_.PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]

open _root_.PreAbstractSimplicialComplex

/-- A point of the realization of `L` lies in the image of the realization of a simplicial map
`f` from `K` exactly when its support is the image of a face of `K`. -/
-- Normalize to carrier membership before `Set.mem_range` expands the existential.
@[simp 1100]
theorem mem_range_realizationMap_iff {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {y : Realization L} :
    y ∈ Set.range f.realizationMap ↔ y.val.support ∈ K.toPreAbstractSimplicialComplex.map f := by
  classical
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    rw [support_realizationMap]
    exact ⟨_, support_mem K x, rfl⟩
  · obtain ⟨σ, hσ, hσy⟩ := mem_map_iff.mp hy
    -- Lift the point through the simplex on the witnessing face, also when vertices are identified.
    obtain ⟨x, hx⟩ := StandardSimplex.map_surjective f ⟨y.val,
      Realization.mem_convexHull_of_support_subset L y (σ := σ.image f) (by rw [hσy])⟩
    refine ⟨faceInclusion K ⟨σ, hσ⟩ x, Subtype.ext ?_⟩
    rw [SimplicialMap.realizationMap_val, faceInclusion_val]
    exact congrArg Subtype.val hx

/-- **Vertex-determined properties on images of simplicial maps.** Let `P` be a property of the
points of `|L|` whose pullback along the realization of a simplicial map `f` from `K` holds at a
point exactly when it holds at every vertex of its carrier. Then at every point of `|L|` whose
support is the image of a face of `K`, `P` holds exactly when it holds at every vertex of the
carrier. -/
theorem iff_forall_mem_support_of_support_mem_map {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {P : Realization L → Prop}
    (hP : ∀ x, P (f.realizationMap x) ↔ ∀ u ∈ x.val.support, P (f.realizationMap (vertex K u)))
    {y : Realization L} (hy : y.val.support ∈ K.toPreAbstractSimplicialComplex.map f) :
    P y ↔ ∀ v ∈ y.val.support, P (vertex L v) := by
  obtain ⟨x, rfl⟩ := (mem_range_realizationMap_iff f).mpr hy
  rw [hP, support_realizationMap, Finset.forall_mem_image]
  simp only [SimplicialMap.realizationMap_vertex]

/-- A point of the realization of `L` lies in the image of the simplicial map from `K` induced
by a vertex map `f` exactly when its support is the image of a face of `K`. -/
theorem mem_range_realizationMap_ofMapLE_iff {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {f : α → β}
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    {y : Realization L} :
    y ∈ Set.range (SimplicialMap.ofMapLE f h).realizationMap ↔
      y.val.support ∈ K.toPreAbstractSimplicialComplex.map f := by
  rw [mem_range_realizationMap_iff, SimplicialMap.coe_ofMapLE]

/-- A point of the realization of `L` lies in the image of the simplicial map from `K` induced
by a vertex map `f` as soon as it has a property `P` such that every closed simplex of `L`
containing a point with property `P` is the image of a face of `K`. -/
theorem mem_range_realizationMap_ofMapLE_of_forall_face {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {f : α → β}
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    {P : Realization L → Prop}
    (hP : ∀ σ : Face L, (∃ z, P (faceInclusion L σ z)) →
      σ.val ∈ K.toPreAbstractSimplicialComplex.map f)
    {y : Realization L} (hy : P y) : y ∈ Set.range (SimplicialMap.ofMapLE f h).realizationMap := by
  rw [mem_range_realizationMap_ofMapLE_iff]
  obtain ⟨z, hz⟩ := mem_range_faceInclusion_carrier L y
  have := hP (carrier L y) ⟨z, by rwa [hz]⟩
  rwa [carrier_val] at this

/-- The simplicial maps into `L` induced by vertex maps with disjoint ranges have disjoint
images. -/
theorem disjoint_range_realizationMap_ofMapLE {α α' β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {K' : AbstractSimplicialComplex α'}
    {L : AbstractSimplicialComplex β} {f : α → β} {f' : α' → β}
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    (h' : K'.toPreAbstractSimplicialComplex.map f' ≤ L.toPreAbstractSimplicialComplex)
    (hff' : Disjoint (Set.range f) (Set.range f')) :
    Disjoint (Set.range (SimplicialMap.ofMapLE f h).realizationMap)
      (Set.range (SimplicialMap.ofMapLE f' h').realizationMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨y', hyy'⟩
  -- A vertex of the carrier of `y'` is sent by `f'` to a vertex of the carrier of `j y`.
  obtain ⟨b, hb⟩ := support_nonempty K' y'
  have hs := congrArg (fun z => z.val.support) hyy'
  simp only [support_realizationMap, SimplicialMap.coe_ofMapLE] at hs
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hs ▸ Finset.mem_image_of_mem f' hb)
  exact hff'.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩ ha

/-- For an injective vertex map `f` relabelling `K` into `L`, a point of the closed simplex on the
image of a face `σ` of `K` is the image under the relabelling of the point of the closed simplex
of `σ` with the pulled back barycentric coordinates. -/
theorem realizationMap_ofMapLE_faceInclusion_comap {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {f : α ↪ β}
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    {σ : Finset α} (hσ : σ ∈ K) (z : StandardSimplex (σ.image f)) :
    (SimplicialMap.ofMapLE f h).realizationMap
        (faceInclusion K ⟨σ, hσ⟩ (StandardSimplex.comap (f := f) z)) =
      faceInclusion L ⟨σ.image f, h (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)⟩ z := by
  apply Subtype.ext
  rw [SimplicialMap.realizationMap_val, faceInclusion_val, faceInclusion_val,
    SimplicialMap.coe_ofMapLE, ← StandardSimplex.map_val, StandardSimplex.map_comap]

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace AbstractSimplicialComplex

variable {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E]
  {K : AbstractSimplicialComplex ι}

/-- Pulling a linear extension back along a simplicial realization map pulls back vertex data. -/
@[simp]
theorem linearExtension_realizationMap {κ : Type*} [DecidableEq κ]
    {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (p : κ → E) (x : Realization K) :
    L.linearExtension p (f.realizationMap x) = K.linearExtension (p ∘ f) x := by
  rw [linearExtension_apply, linearExtension_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    Finsupp.linearCombination_mapDomain]

end AbstractSimplicialComplex

namespace TauCeti.OrderedSimplicialComplexCat

open CategoryTheory _root_.AbstractSimplicialComplex

universe u

/-- Geometric realization as a functor from simplicial complexes with ordered vertices to
topological spaces. The vertex orders play no role. -/
@[expose]
def realization : OrderedSimplicialComplexCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Realization X.complex)
  map f := TopCat.ofHom f.hom.realizationMap
  map_id X := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The realization functor sends a complex to its weak realization. -/
@[simp]
theorem realization_obj (X : OrderedSimplicialComplexCat.{u}) :
    realization.obj X = TopCat.of (Realization X.complex) :=
  rfl

/-- The realization functor acts on a morphism by the realization of its simplicial map. -/
@[simp]
theorem realization_map {X Y : OrderedSimplicialComplexCat.{u}} (f : X ⟶ Y) :
    realization.map f = TopCat.ofHom f.hom.realizationMap :=
  rfl

end TauCeti.OrderedSimplicialComplexCat
