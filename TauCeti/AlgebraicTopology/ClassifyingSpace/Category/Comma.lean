/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Comma
public import TauCeti.Topology.Homotopy.MappingPath.Transport
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Prod
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# From comma categories to homotopy fibres

Let `F : C ⥤ D` be a functor and `d` an object of `D`. The comma category `CostructuredArrow F d`
has as objects the arrows `F c ⟶ d`, and `StructuredArrow d F` the arrows `d ⟶ F c`. Their
classifying spaces are compared with the homotopy fibre of `BF : BC → BD` over the vertex `[d]`,
the space `MappingPathFiber BF [d]` of pairs `(x, γ)` of a point `x` of `BC` and a path `γ` from
`BF x` to `[d]`.

The comparison sends an object `f : F c ⟶ d` to the vertex `[c]` with the edge path of `f`, and an
object `f : d ⟶ F c` to `[c]` with the reversed edge path of `f`. On the whole classifying space the
paths come from the tautological natural transformations `CostructuredArrow.ι d F` and
`StructuredArrow.ι d F`, through the homotopies which they induce. These are the maps of Quillen's
Theorem B, which gives conditions for them to be weak homotopy equivalences.

An arrow `u : d ⟶ d'` acts on the comma categories by composition, and on the homotopy fibres by
transport along its edge path. The comparisons commute with these actions, up to homotopies which
fix the point of `BC`: the action is covariant for `CostructuredArrow`, and contravariant, so by the
reversed edge path, for `StructuredArrow`. On the strict fibre of `F` over `d` both comparisons are
the inclusion by constant paths.

## Main definitions

* `CategoryTheory.NatTrans.homotopyFiberLift η`: for `η : G ⋙ F ⟶ (const J).obj d`, the lift of
  `BG : BJ → BC` to the homotopy fibre of `BF` over `[d]`.
* `CategoryTheory.NatTrans.homotopyFiberLiftSymm θ`: the lift for `θ : (const J).obj d ⟶ G ⋙ F`,
  with reversed paths.
* `CategoryTheory.Functor.costructuredArrowToHomotopyFiber F d` and
  `CategoryTheory.Functor.structuredArrowToHomotopyFiber F d`: the comparison maps.
* `CategoryTheory.Functor.classifyingSpaceFiberMap F d`: the map from the classifying space of the
  strict fibre of `F` over `d` to the fibre of `BF` over `[d]`.
* `TauCeti.CategoryTheory.classifyingSpace.toHomotopyFiber K F h`: for functors `K` and `F` in
  arbitrary universes whose composite is constant at `d`, the lift of `BK` to the homotopy fibre of
  `BF` over `[d]` by constant paths.

## Main results

* `CategoryTheory.Functor.proj_comp_costructuredArrowToHomotopyFiber` and
  `CategoryTheory.Functor.proj_comp_structuredArrowToHomotopyFiber`: the comparisons lie over the
  projections of the comma categories to `C`.
* `CategoryTheory.Functor.costructuredArrowToHomotopyFiber_comp_map_homotopicWith` and
  `CategoryTheory.Functor.structuredArrowToHomotopyFiber_comp_map_homotopicWith`: compatibility of
  base change with transport.
* `CategoryTheory.Functor.costructuredArrowToHomotopyFiber_comp_toCostructuredArrow` and
  `CategoryTheory.Functor.structuredArrowToHomotopyFiber_comp_toStructuredArrow`: the comparisons
  on the strict fibre. They are cases of
  `CategoryTheory.Functor.costructuredArrowToHomotopyFiber_classifyingSpaceMap_val` and
  `CategoryTheory.Functor.structuredArrowToHomotopyFiber_classifyingSpaceMap_val`, for functors
  whose values are identity arrows.
* `CategoryTheory.Functor.joined_costructuredArrowToHomotopyFiber_vertex_iff` and
  `CategoryTheory.Functor.joined_structuredArrowToHomotopyFiber_vertex_iff`: the path components of
  the images of vertices.
* `TauCeti.CategoryTheory.classifyingSpace.map_comp_toHomotopyFiber`: naturality of
  `toHomotopyFiber`. For the inclusion of the strict fibre it is the inclusion by constant paths
  (`TauCeti.CategoryTheory.classifyingSpace.map_id_comp_toHomotopyFiber_fiberInclusion`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, pp. 95--97.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Example 3.2.3 and 3.8.
-/

public section

open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace unitInterval

universe v₁ v₂ v₃ v₄ v₅ v₆ v u₁ u₂ u₃ u₄ u₅ u₆ u

namespace CategoryTheory.NatTrans

variable {J C D : Type u} [Category.{v} J] [Category.{v} C] [Category.{v} D]
  {G : J ⥤ C} {F : C ⥤ D} {d d' : D}

/-- A natural transformation `η` from `G ⋙ F` to the constant functor at `d` lifts `BG` to the
homotopy fibre of `BF` over the vertex of `d`: a point `p` goes to `BG p`, with the path that `p`
traces in the homotopy induced by `η`. -/
noncomputable def homotopyFiberLift (η : G ⋙ F ⟶ (Functor.const J).obj d) :
    MappingPathFiber.Lift F.classifyingSpaceMap.hom (vertex d) G.classifyingSpaceMap.hom :=
  (MappingPathFiber.liftEquivHomotopy _ _ _).symm
    (η.classifyingSpaceHomotopy.cast
      (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
      (Functor.classifyingSpaceMap_const d))

/-- The path of `η.homotopyFiberLift` at `p` is traced by `p` in the homotopy induced by `η`. -/
@[simp]
theorem path_homotopyFiberLift_apply (η : G ⋙ F ⟶ (Functor.const J).obj d)
    (p : classifyingSpace J) (t : I) :
    η.homotopyFiberLift.path p t = η.classifyingSpaceHomotopy (t, p) := by
  rw [← MappingPathFiber.liftEquivHomotopy_apply, homotopyFiberLift, Equiv.apply_symm_apply,
    ContinuousMap.Homotopy.cast_apply]

/-- A natural transformation `θ` from the constant functor at `d` to `G ⋙ F` lifts `BG` to the
homotopy fibre of `BF` over the vertex of `d`: a point `p` goes to `BG p`, with the reverse of the
path that `p` traces in the homotopy induced by `θ`. -/
noncomputable def homotopyFiberLiftSymm (θ : (Functor.const J).obj d ⟶ G ⋙ F) :
    MappingPathFiber.Lift F.classifyingSpaceMap.hom (vertex d) G.classifyingSpaceMap.hom :=
  (MappingPathFiber.liftEquivHomotopy _ _ _).symm
    (θ.classifyingSpaceHomotopy.symm.cast
      (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
      (Functor.classifyingSpaceMap_const d))

/-- The path of `θ.homotopyFiberLiftSymm` at `p` is traced backwards by `p` in the homotopy induced
by `θ`. -/
@[simp]
theorem path_homotopyFiberLiftSymm_apply (θ : (Functor.const J).obj d ⟶ G ⋙ F)
    (p : classifyingSpace J) (t : I) :
    θ.homotopyFiberLiftSymm.path p t = θ.classifyingSpaceHomotopy (σ t, p) := by
  rw [← MappingPathFiber.liftEquivHomotopy_apply, homotopyFiberLiftSymm, Equiv.apply_symm_apply,
    ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.symm_apply]

/-- Whiskering `η` with a functor `K` into the source precomposes its lift with `BK`. -/
theorem val_homotopyFiberLift_whiskerLeft {J' : Type u} [Category.{v} J'] (K : J' ⥤ J)
    (η : G ⋙ F ⟶ (Functor.const J).obj d) :
    (homotopyFiberLift (G := K ⋙ G) (F := F) (d := d) (Functor.whiskerLeft K η)).val =
      η.homotopyFiberLift.val.comp K.classifyingSpaceMap.hom := by
  refine ContinuousMap.ext fun p ↦ MappingPathFiber.ext _ _ ?_ fun t ↦ ?_
  · simp
  · simp only [MappingPathFiber.coe_toPath, ContinuousMap.comp_apply,
      ← MappingPathFiber.Lift.path_apply, path_homotopyFiberLift_apply]
    -- The two bracketings of the composite of `K`, `G` and `F`, and the constant functors at `d` on
    -- `J'` and `K ⋙ (const J).obj d`, are equal by definition.
    exact classifyingSpaceHomotopy_whiskerLeft_apply K η t p

/-- Whiskering `θ` with a functor `K` into the source precomposes its lift with `BK`. -/
theorem val_homotopyFiberLiftSymm_whiskerLeft {J' : Type u} [Category.{v} J'] (K : J' ⥤ J)
    (θ : (Functor.const J).obj d ⟶ G ⋙ F) :
    (homotopyFiberLiftSymm (G := K ⋙ G) (F := F) (d := d) (Functor.whiskerLeft K θ)).val =
      θ.homotopyFiberLiftSymm.val.comp K.classifyingSpaceMap.hom := by
  refine ContinuousMap.ext fun p ↦ MappingPathFiber.ext _ _ ?_ fun t ↦ ?_
  · simp
  · simp only [MappingPathFiber.coe_toPath, ContinuousMap.comp_apply,
      ← MappingPathFiber.Lift.path_apply, path_homotopyFiberLiftSymm_apply]
    -- The two bracketings of the composite of `K`, `G` and `F`, and the constant functors at `d` on
    -- `J'` and `K ⋙ (const J).obj d`, are equal by definition.
    exact classifyingSpaceHomotopy_whiskerLeft_apply K θ (σ t) p

/-- Composing `η` with an arrow `u : d ⟶ d'` transports its lift along the edge path of `u`, up to
homotopy over `BG`. -/
theorem homotopyFiberLift_comp_const_map_homotopic (η : G ⋙ F ⟶ (Functor.const J).obj d)
    (u : d ⟶ d') : (η ≫ (Functor.const J).map u).homotopyFiberLift.Homotopic
      (η.homotopyFiberLift.transport (edge u)) := by
  rw [MappingPathFiber.Lift.homotopic_iff]
  convert ((classifyingSpaceHomotopy_trans_homotopic η ((Functor.const J).map u)).symm.cast
    (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
    (Functor.classifyingSpaceMap_const d')) using 1
  · simp [homotopyFiberLift]
  · ext ⟨t, p⟩
    simp [ContinuousMap.Homotopy.trans_apply]

/-- Precomposing `θ` with an arrow `u : d ⟶ d'` transports its lift along the reversed edge path of
`u`, up to homotopy over `BG`. -/
theorem homotopyFiberLiftSymm_const_map_comp_homotopic (θ : (Functor.const J).obj d' ⟶ G ⋙ F)
    (u : d ⟶ d') : ((Functor.const J).map u ≫ θ).homotopyFiberLiftSymm.Homotopic
      (θ.homotopyFiberLiftSymm.transport (edge u).symm) := by
  rw [MappingPathFiber.Lift.homotopic_iff]
  convert ((classifyingSpaceHomotopy_trans_homotopic ((Functor.const J).map u) θ).symm.symm₂.cast
    (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
    (Functor.classifyingSpaceMap_const d)) using 1
  · simp [homotopyFiberLiftSymm]
  · ext ⟨t, p⟩
    simp [ContinuousMap.Homotopy.symm_trans, ContinuousMap.Homotopy.trans_apply]

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) (d : D) {d' : D}

/-! ### Arrows to an object -/

/-- **The comparison `B(F ↓ d) → hofib(BF, [d])`** for the comma category of arrows `F c ⟶ d`. It
sends the vertex of `f : F c ⟶ d` to the vertex of `c` with the edge path of `f`. -/
noncomputable def costructuredArrowToHomotopyFiber :
    C(classifyingSpace (CostructuredArrow F d),
      MappingPathFiber F.classifyingSpaceMap.hom (vertex d)) :=
  (CostructuredArrow.ι d F).homotopyFiberLift.val

/-- The comparison is the lift given by the tautological transformation from
`CostructuredArrow.proj F d ⋙ F` to the constant functor at `d`. -/
theorem costructuredArrowToHomotopyFiber_def :
    F.costructuredArrowToHomotopyFiber d = (CostructuredArrow.ι d F).homotopyFiberLift.val :=
  (rfl)

/-- The comparison `B(F ↓ d) → hofib(BF, [d])` lies over the projection of the comma category. -/
@[simp]
theorem proj_comp_costructuredArrowToHomotopyFiber :
    (MappingPathFiber.proj _ _).comp (F.costructuredArrowToHomotopyFiber d) =
      (CostructuredArrow.proj F d).classifyingSpaceMap.hom :=
  (CostructuredArrow.ι d F).homotopyFiberLift.property

/-- The point of `BC` underlying the image of `p` is its projection. -/
@[simp]
theorem costructuredArrowToHomotopyFiber_apply_val_fst
    (p : classifyingSpace (CostructuredArrow F d)) :
    (F.costructuredArrowToHomotopyFiber d p).val.1 =
      (CostructuredArrow.proj F d).classifyingSpaceMap p :=
  (CostructuredArrow.ι d F).homotopyFiberLift.apply_val_fst p

/-- The path of the image of `p` is traced by `p` in the homotopy induced by the tautological
transformation from `CostructuredArrow.proj F d ⋙ F` to the constant functor at `d`. -/
@[simp]
theorem costructuredArrowToHomotopyFiber_apply_val_snd_apply
    (p : classifyingSpace (CostructuredArrow F d)) (t : I) :
    (F.costructuredArrowToHomotopyFiber d p).val.2 t =
      (CostructuredArrow.ι d F).classifyingSpaceHomotopy (t, p) := by
  rw [← NatTrans.path_homotopyFiberLift_apply, MappingPathFiber.Lift.path_apply,
    costructuredArrowToHomotopyFiber]

/-- The comparison sends the vertex of an arrow `f : F c ⟶ d` to the vertex of `c` with the edge
path of `f`. -/
@[simp]
theorem costructuredArrowToHomotopyFiber_vertex (X : CostructuredArrow F d) :
    F.costructuredArrowToHomotopyFiber d (vertex X) =
      ⟨(vertex X.left, (edge X.hom).toContinuousMap),
        (edge X.hom).source.trans (F.classifyingSpaceMap_vertex X.left).symm,
        (edge X.hom).target⟩ := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_))
  · simp
  · simp

/-- **Base change is transport.** For an arrow `u : d ⟶ d'`, the comparison maps carry the functor
`(F ↓ d) ⥤ (F ↓ d')` given by composition with `u` to transport along the edge path of `u`, up to
homotopy over `BC`. -/
theorem costructuredArrowToHomotopyFiber_comp_map_homotopicWith (u : d ⟶ d') :
    ((F.costructuredArrowToHomotopyFiber d').comp
      (CostructuredArrow.map (S := F) u).classifyingSpaceMap.hom).HomotopicWith
        ((MappingPathFiber.transport F.classifyingSpaceMap.hom (edge u)).comp
          (F.costructuredArrowToHomotopyFiber d))
        fun g ↦ (MappingPathFiber.proj _ _).comp g =
          (CostructuredArrow.proj F d).classifyingSpaceMap.hom := by
  -- By definition, `CostructuredArrow.map u` followed by the projection to `C` is the projection,
  -- and a constant functor precomposed with `CostructuredArrow.map u` is constant.
  have hu : whiskerLeft (CostructuredArrow.map (S := F) u) (CostructuredArrow.ι d' F) =
      CostructuredArrow.ι d F ≫ (Functor.const _).map u := by
    ext X
    simp
  have h := MappingPathFiber.Lift.homotopic_def.1
    ((CostructuredArrow.ι d F).homotopyFiberLift_comp_const_map_homotopic u)
  rw [← hu, MappingPathFiber.Lift.val_transport, ← costructuredArrowToHomotopyFiber_def] at h
  convert h using 1
  exact ((CostructuredArrow.ι d' F).val_homotopyFiberLift_whiskerLeft _).symm

/-! ### Arrows from an object -/

/-- **The comparison `B(d ↓ F) → hofib(BF, [d])`** for the comma category of arrows `d ⟶ F c`. It
sends the vertex of `f : d ⟶ F c` to the vertex of `c` with the reversed edge path of `f`. -/
noncomputable def structuredArrowToHomotopyFiber :
    C(classifyingSpace (StructuredArrow d F),
      MappingPathFiber F.classifyingSpaceMap.hom (vertex d)) :=
  (StructuredArrow.ι d F).homotopyFiberLiftSymm.val

/-- The comparison is the lift given by the tautological transformation from the constant functor at
`d` to `StructuredArrow.proj d F ⋙ F`. -/
theorem structuredArrowToHomotopyFiber_def :
    F.structuredArrowToHomotopyFiber d = (StructuredArrow.ι d F).homotopyFiberLiftSymm.val :=
  (rfl)

/-- The comparison `B(d ↓ F) → hofib(BF, [d])` lies over the projection of the comma category. -/
@[simp]
theorem proj_comp_structuredArrowToHomotopyFiber :
    (MappingPathFiber.proj _ _).comp (F.structuredArrowToHomotopyFiber d) =
      (StructuredArrow.proj d F).classifyingSpaceMap.hom :=
  (StructuredArrow.ι d F).homotopyFiberLiftSymm.property

/-- The point of `BC` underlying the image of `p` is its projection. -/
@[simp]
theorem structuredArrowToHomotopyFiber_apply_val_fst (p : classifyingSpace (StructuredArrow d F)) :
    (F.structuredArrowToHomotopyFiber d p).val.1 =
      (StructuredArrow.proj d F).classifyingSpaceMap p :=
  (StructuredArrow.ι d F).homotopyFiberLiftSymm.apply_val_fst p

/-- The path of the image of `p` is traced backwards by `p` in the homotopy induced by the
tautological transformation from the constant functor at `d` to `StructuredArrow.proj d F ⋙ F`. -/
@[simp]
theorem structuredArrowToHomotopyFiber_apply_val_snd_apply
    (p : classifyingSpace (StructuredArrow d F)) (t : I) :
    (F.structuredArrowToHomotopyFiber d p).val.2 t =
      (StructuredArrow.ι d F).classifyingSpaceHomotopy (σ t, p) := by
  rw [← NatTrans.path_homotopyFiberLiftSymm_apply, MappingPathFiber.Lift.path_apply,
    structuredArrowToHomotopyFiber]

/-- The comparison sends the vertex of an arrow `f : d ⟶ F c` to the vertex of `c` with the reversed
edge path of `f`. -/
@[simp]
theorem structuredArrowToHomotopyFiber_vertex (X : StructuredArrow d F) :
    F.structuredArrowToHomotopyFiber d (vertex X) =
      ⟨(vertex X.right, (edge X.hom).symm.toContinuousMap),
        (edge X.hom).symm.source.trans (F.classifyingSpaceMap_vertex X.right).symm,
        (edge X.hom).symm.target⟩ := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_))
  · simp
  · simp

/-- **Base change is transport.** For an arrow `u : d ⟶ d'`, the comparison maps carry the functor
`(d' ↓ F) ⥤ (d ↓ F)` given by composition with `u` to transport along the reversed edge path of `u`,
up to homotopy over `BC`. -/
theorem structuredArrowToHomotopyFiber_comp_map_homotopicWith (u : d ⟶ d') :
    ((F.structuredArrowToHomotopyFiber d).comp
      (StructuredArrow.map (T := F) u).classifyingSpaceMap.hom).HomotopicWith
        ((MappingPathFiber.transport F.classifyingSpaceMap.hom (edge u).symm).comp
          (F.structuredArrowToHomotopyFiber d'))
        fun g ↦ (MappingPathFiber.proj _ _).comp g =
          (StructuredArrow.proj d' F).classifyingSpaceMap.hom := by
  -- By definition, `StructuredArrow.map u` followed by the projection to `C` is the projection, and
  -- a constant functor precomposed with `StructuredArrow.map u` is constant.
  have hu : whiskerLeft (StructuredArrow.map (T := F) u) (StructuredArrow.ι d F) =
      (Functor.const _).map u ≫ StructuredArrow.ι d' F := by
    ext X
    simp
  have h := MappingPathFiber.Lift.homotopic_def.1
    ((StructuredArrow.ι d' F).homotopyFiberLiftSymm_const_map_comp_homotopic u)
  rw [← hu, MappingPathFiber.Lift.val_transport, ← structuredArrowToHomotopyFiber_def] at h
  convert h using 1
  exact ((StructuredArrow.ι d F).val_homotopyFiberLiftSymm_whiskerLeft _).symm

/-! ### The strict fibre -/

/-- The map `BF` is constant at the vertex of `d` on the image of the classifying space of the
strict fibre of `F` over `d`. -/
@[simp]
theorem classifyingSpaceMap_classifyingSpaceMap_fiberInclusion {d : D}
    (p : classifyingSpace (Fiber F d)) :
    F.classifyingSpaceMap ((Fiber.fiberInclusion (p := F) (S := d)).classifyingSpaceMap p) =
      vertex d := by
  have h := congrArg (fun G ↦ G.classifyingSpaceMap p)
    (Fiber.fiberInclusion_comp_eq_const (p := F) (S := d))
  simpa using h

/-- The map from the classifying space of the strict fibre of `F` over `d` to the fibre of `BF` over
the vertex of `d`, induced by the inclusion of the strict fibre into `C`. -/
noncomputable def classifyingSpaceFiberMap :
    C(classifyingSpace (Fiber F d), F.classifyingSpaceMap.hom ⁻¹' {vertex d}) where
  toFun p := ⟨(Fiber.fiberInclusion (p := F) (S := d)).classifyingSpaceMap p,
    F.classifyingSpaceMap_classifyingSpaceMap_fiberInclusion p⟩
  continuous_toFun := by fun_prop

/-- The point of `BC` underlying a value of `F.classifyingSpaceFiberMap d`. -/
@[simp]
theorem coe_classifyingSpaceFiberMap (p : classifyingSpace (Fiber F d)) :
    (F.classifyingSpaceFiberMap d p : classifyingSpace C) =
      (Fiber.fiberInclusion (p := F) (S := d)).classifyingSpaceMap p :=
  (rfl)

/-- Let `K : J ⥤ CostructuredArrow F d` be a functor whose values are the identity arrows
`F c = d`. The composite of `BK` and of the comparison `B(F ↓ d) → hofib(BF, [d])` is given by
constant paths. -/
theorem costructuredArrowToHomotopyFiber_classifyingSpaceMap_val {J : Type (max u v)}
    [Category.{v} J] (K : J ⥤ CostructuredArrow F d)
    (h : (K ⋙ CostructuredArrow.proj F d) ⋙ F = (Functor.const J).obj d)
    (hK : whiskerLeft K (CostructuredArrow.ι d F) = eqToHom h) (p : classifyingSpace J) :
    (F.costructuredArrowToHomotopyFiber d (K.classifyingSpaceMap p)).val =
      ((K ⋙ CostructuredArrow.proj F d).classifyingSpaceMap p,
        ContinuousMap.const I (vertex d)) := by
  refine Prod.ext (by simp) (ContinuousMap.ext fun t ↦ ?_)
  rw [costructuredArrowToHomotopyFiber_apply_val_snd_apply]
  -- The two bracketings of the composite of `K`, the projection and `F` are equal by definition,
  -- and so are the constant functors `K ⋙ (Functor.const _).obj d` and `(Functor.const J).obj d`.
  refine (NatTrans.classifyingSpaceHomotopy_whiskerLeft_apply _ _ t p).symm.trans ?_
  rw [hK]
  refine (NatTrans.classifyingSpaceHomotopy_eqToHom_apply h t p).trans ?_
  rw [h]
  simp

/-- On the strict fibre of `F` over `d`, the comparison `B(F ↓ d) → hofib(BF, [d])` is the inclusion
of the fibre of `BF` by constant paths. -/
theorem costructuredArrowToHomotopyFiber_comp_toCostructuredArrow :
    (F.costructuredArrowToHomotopyFiber d).comp
        (Fiber.toCostructuredArrow F d).classifyingSpaceMap.hom =
      (MappingPathFiber.ofFiber _ _).comp (F.classifyingSpaceFiberMap d) := by
  -- By definition, `Fiber.toCostructuredArrow F d` followed by the projection to `C` is
  -- `Fiber.fiberInclusion`, and precomposed with it a constant functor is constant.
  have h : whiskerLeft (Fiber.toCostructuredArrow F d) (CostructuredArrow.ι d F) =
      eqToHom (Fiber.fiberInclusion_comp_eq_const (p := F) (S := d)) := by
    ext X
    simp [eqToHom_app]
  refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
  refine (F.costructuredArrowToHomotopyFiber_classifyingSpaceMap_val d _ _ h p).trans ?_
  rw [Fiber.toCostructuredArrow_comp_proj, ContinuousMap.comp_apply, MappingPathFiber.ofFiber_val,
    coe_classifyingSpaceFiberMap]

/-- Let `K : J ⥤ StructuredArrow d F` be a functor whose values are the identity arrows `d = F c`.
The composite of `BK` and of the comparison `B(d ↓ F) → hofib(BF, [d])` is given by constant
paths. -/
theorem structuredArrowToHomotopyFiber_classifyingSpaceMap_val {J : Type (max u v)}
    [Category.{v} J] (K : J ⥤ StructuredArrow d F)
    (h : (Functor.const J).obj d = (K ⋙ StructuredArrow.proj d F) ⋙ F)
    (hK : whiskerLeft K (StructuredArrow.ι d F) = eqToHom h) (p : classifyingSpace J) :
    (F.structuredArrowToHomotopyFiber d (K.classifyingSpaceMap p)).val =
      ((K ⋙ StructuredArrow.proj d F).classifyingSpaceMap p,
        ContinuousMap.const I (vertex d)) := by
  refine Prod.ext (by simp) (ContinuousMap.ext fun t ↦ ?_)
  rw [structuredArrowToHomotopyFiber_apply_val_snd_apply]
  -- The two bracketings of the composite of `K`, the projection and `F` are equal by definition,
  -- and so are the constant functors `K ⋙ (Functor.const _).obj d` and `(Functor.const J).obj d`.
  refine (NatTrans.classifyingSpaceHomotopy_whiskerLeft_apply _ _ (σ t) p).symm.trans ?_
  rw [hK]
  refine (NatTrans.classifyingSpaceHomotopy_eqToHom_apply h (σ t) p).trans ?_
  simp

/-- On the strict fibre of `F` over `d`, the comparison `B(d ↓ F) → hofib(BF, [d])` is the inclusion
of the fibre of `BF` by constant paths. -/
theorem structuredArrowToHomotopyFiber_comp_toStructuredArrow :
    (F.structuredArrowToHomotopyFiber d).comp
        (Fiber.toStructuredArrow F d).classifyingSpaceMap.hom =
      (MappingPathFiber.ofFiber _ _).comp (F.classifyingSpaceFiberMap d) := by
  -- By definition, `Fiber.toStructuredArrow F d` followed by the projection to `C` is
  -- `Fiber.fiberInclusion`, and precomposed with it a constant functor is constant.
  have h : whiskerLeft (Fiber.toStructuredArrow F d) (StructuredArrow.ι d F) =
      eqToHom (Fiber.fiberInclusion_comp_eq_const (p := F) (S := d)).symm := by
    ext X
    simp [eqToHom_app]
  refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
  refine (F.structuredArrowToHomotopyFiber_classifyingSpaceMap_val d _ _ h p).trans ?_
  rw [Fiber.toStructuredArrow_comp_proj, ContinuousMap.comp_apply, MappingPathFiber.ofFiber_val,
    coe_classifyingSpaceFiberMap]

/-! ### Path components -/

variable {F d}

/-- A point of the homotopy fibre of `BF` over `[d]` given by the vertex of `c` and a path `γ` out
of the vertex of `F c` is joined to a point `q` exactly when `γ` is homotopic to the image of some
path of `BC` followed by the path of `q`. -/
private theorem joined_mk_vertex_iff {c : C} (γ : Path (vertex (F.obj c)) (vertex d))
    (q : MappingPathFiber F.classifyingSpaceMap.hom (vertex d)) :
    Joined ⟨(vertex c, γ.toContinuousMap),
        γ.source.trans (F.classifyingSpaceMap_vertex c).symm, γ.target⟩ q ↔
      ∃ ρ : Path (vertex c) q.val.1,
        γ.Homotopic (((ρ.map F.classifyingSpaceMap.hom.continuous).trans
          (MappingPathFiber.toPath _ _ q)).cast (F.classifyingSpaceMap_vertex c).symm rfl) := by
  have hc := F.classifyingSpaceMap_vertex c
  have hq : (⟨(q.val.1, (MappingPathFiber.toPath _ _ q).toContinuousMap), Path.source _,
      Path.target _⟩ : MappingPathFiber F.classifyingSpaceMap.hom (vertex d)) = q :=
    MappingPathFiber.ext _ _ (by simp) fun t ↦ by simp
  have h := MappingPathFiber.joined_mk_iff (f := F.classifyingSpaceMap.hom) (γ.cast hc rfl)
    (MappingPathFiber.toPath _ _ q)
  rw [hq] at h
  -- Casting the ends of a path and casting them back gives the same path by definition.
  exact h.trans (exists_congr fun ρ ↦
    ⟨fun k ↦ k.pathCast hc.symm rfl, fun k ↦ k.pathCast hc rfl⟩)

/-- The image of the vertex of `f : F c ⟶ d` is joined to a point `q` of the homotopy fibre exactly
when the edge path of `f` is homotopic to the image of some path of `BC` followed by the path
of `q`. -/
theorem joined_costructuredArrowToHomotopyFiber_vertex_iff {X : CostructuredArrow F d}
    {q : MappingPathFiber F.classifyingSpaceMap.hom (vertex d)} :
    Joined (F.costructuredArrowToHomotopyFiber d (vertex X)) q ↔
      ∃ ρ : Path (vertex X.left) q.val.1,
        (edge X.hom).Homotopic (((ρ.map F.classifyingSpaceMap.hom.continuous).trans
          (MappingPathFiber.toPath _ _ q)).cast
            (F.classifyingSpaceMap_vertex X.left).symm rfl) := by
  rw [costructuredArrowToHomotopyFiber_vertex]
  exact joined_mk_vertex_iff (edge X.hom) q

/-- The image of the vertex of `f : d ⟶ F c` is joined to a point `q` of the homotopy fibre exactly
when the reversed edge path of `f` is homotopic to the image of some path of `BC` followed by the
path of `q`. -/
theorem joined_structuredArrowToHomotopyFiber_vertex_iff {X : StructuredArrow d F}
    {q : MappingPathFiber F.classifyingSpaceMap.hom (vertex d)} :
    Joined (F.structuredArrowToHomotopyFiber d (vertex X)) q ↔
      ∃ ρ : Path (vertex X.right) q.val.1,
        (edge X.hom).symm.Homotopic (((ρ.map F.classifyingSpaceMap.hom.continuous).trans
          (MappingPathFiber.toPath _ _ q)).cast
            (F.classifyingSpaceMap_vertex X.right).symm rfl) := by
  rw [structuredArrowToHomotopyFiber_vertex]
  exact joined_mk_vertex_iff (edge X.hom).symm q

end CategoryTheory.Functor

/-! ### Null composites in arbitrary universes -/

open CategoryTheory

namespace TauCeti.CategoryTheory.classifyingSpace

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {D : Type u₃}
  [Category.{v₃} D] (K : J ⥤ C) (F : C ⥤ D) {d : D} (h : K ⋙ F = (Functor.const J).obj d)

/-- For functors `K : J ⥤ C` and `F : C ⥤ D` whose composite is constant at `d`, the map from `BJ`
to the homotopy fibre of `BF` over the vertex of `d`, given by `BK` and constant paths. The three
categories may lie in different universes. -/
noncomputable def toHomotopyFiber :
    C(classifyingSpace J, MappingPathFiber (mapOfFunctor F) (vertex d)) :=
  (MappingPathFiber.ofFiber _ _).comp
    ⟨fun p ↦ ⟨mapOfFunctor K p, by
      rw [Set.mem_preimage, ← ContinuousMap.comp_apply, ← mapOfFunctor_comp, h]
      simp⟩, by fun_prop⟩

/-- The points of the homotopy fibre of `BF` given by `toHomotopyFiber K F h`. -/
@[simp]
theorem toHomotopyFiber_val (p : classifyingSpace J) :
    (toHomotopyFiber K F h p).val = (mapOfFunctor K p, ContinuousMap.const I (vertex d)) :=
  MappingPathFiber.ofFiber_val ..

/-- The map `toHomotopyFiber K F h` is a lift of `BK`. -/
@[simp]
theorem proj_comp_toHomotopyFiber :
    (MappingPathFiber.proj _ _).comp (toHomotopyFiber K F h) = mapOfFunctor K := by
  ext p
  simp

/-- The maps `toHomotopyFiber` are natural: functors `A`, `B` and `E` which carry `K`, `F` and `d`
strictly to `K'`, `F'` and `d'` intertwine them with the map of homotopy fibres. -/
theorem map_comp_toHomotopyFiber {J' : Type u₄} [Category.{v₄} J'] {C' : Type u₅}
    [Category.{v₅} C'] {D' : Type u₆} [Category.{v₆} D'] {K' : J' ⥤ C'} {F' : C' ⥤ D'} {d' : D'}
    (h' : K' ⋙ F' = (Functor.const J').obj d') {A : J ⥤ J'} {B : C ⥤ C'} {E : D ⥤ D'}
    (hK : K ⋙ B = A ⋙ K') (hF : F ⋙ E = B ⋙ F') (hd : E.obj d = d') :
    (MappingPathFiber.map (mapOfFunctor B) (mapOfFunctor E)
      (by rw [← mapOfFunctor_comp, ← mapOfFunctor_comp, hF])
      ((mapOfFunctor_vertex E d).trans (congrArg vertex hd))).comp (toHomotopyFiber K F h) =
      (toHomotopyFiber K' F' h').comp (mapOfFunctor A) := by
  refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
  rw [ContinuousMap.comp_apply, MappingPathFiber.map_val, toHomotopyFiber_val,
    ContinuousMap.comp_apply, toHomotopyFiber_val, ← ContinuousMap.comp_apply,
    ← ContinuousMap.comp_apply, ← mapOfFunctor_comp, ← mapOfFunctor_comp, hK]
  exact Prod.ext rfl (by ext; simp [hd])

/-- For the inclusion of the strict fibre of `F` over `d`, the map `toHomotopyFiber` is the map
`F.classifyingSpaceFiberMap d` followed by the inclusion of the fibre of `BF` as constant paths. The
two homotopy fibres are identified by `mapOfFunctor F = BF`. -/
theorem map_id_comp_toHomotopyFiber_fiberInclusion {C D : Type (max u v)} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) (d : D) :
    (MappingPathFiber.map (f' := F.classifyingSpaceMap.hom) (k' := vertex d) (.id _) (.id _)
        (by rw [ContinuousMap.id_comp, ContinuousMap.comp_id, mapOfFunctor_eq_classifyingSpaceMap])
        (ContinuousMap.id_apply _)).comp
        (toHomotopyFiber Functor.Fiber.fiberInclusion F
          (Functor.Fiber.fiberInclusion_comp_eq_const (S := d))) =
      (MappingPathFiber.ofFiber F.classifyingSpaceMap.hom (vertex d)).comp
        (F.classifyingSpaceFiberMap d) := by
  refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
  rw [ContinuousMap.comp_apply, MappingPathFiber.map_val, toHomotopyFiber_val,
    ContinuousMap.comp_apply, MappingPathFiber.ofFiber_val, Functor.coe_classifyingSpaceFiberMap,
    mapOfFunctor_eq_classifyingSpaceMap, ContinuousMap.id_comp, ContinuousMap.id_apply]

end TauCeti.CategoryTheory.classifyingSpace
