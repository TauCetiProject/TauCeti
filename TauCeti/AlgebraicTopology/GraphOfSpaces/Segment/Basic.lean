/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.TotalSpace
public import TauCeti.Topology.Homotopy.MappingCylinder
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import TauCeti.AlgebraicTopology.GraphOfSpaces.PointSet

/-!
# The double mapping cylinder of a span

For continuous maps `f : C(C₀, A)` and `g : C(C₀, B)`, the total space over the segment is
the pushout of `f` and the free-end inclusion of `C₀` into `MappingCylinder g`. The two
pushout legs are the inclusion of `A` and the map on the cylinder and target of `g`.
In `TopCat`, the span uses universe lifts of `C₀` and `A` to the universe of `MappingCylinder g`.

The inclusions of `A` and `B` are closed embeddings (`TauCeti.GraphOfSpaces.segmentInl`,
`TauCeti.GraphOfSpaces.segmentInr`), every slice of the cylinder at an interior height is a copy of
`C₀` (`TauCeti.GraphOfSpaces.isEmbedding_segment_cylinder_false`), and these pieces cover the double
mapping cylinder (`TauCeti.GraphOfSpaces.segment_ind`). A map of spans gives a morphism of graphs of
spaces (`TauCeti.GraphOfSpaces.segmentHom`), and so a map of double mapping cylinders.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology unitInterval

namespace TauCeti.GraphOfSpaces

universe u v w u' v'

variable {A B : Type u} {C₀ : Type v}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C₀]
  (f : C(C₀, A)) (g : C(C₀, B))

@[simp] theorem segment_cylinder_false_zero (p : C₀) :
    (segment f g).cylinder false (p, 0) = (segment f g).vertexIncl false (f p) := by
  erw [cylinder_zero, segment_α_false]
  -- The source of the forward dart is the first vertex by definition.
  rfl

@[simp] theorem segment_cylinder_false_one (p : C₀) :
    (segment f g).cylinder false (p, 1) = (segment f g).vertexIncl true (g p) := by
  erw [cylinder_one, segment_ω_false]
  -- The target of the forward dart is the second vertex by definition.
  rfl

/-- The reverse cylinder is the forward cylinder with its interval parameter reversed. -/
@[simp] theorem segment_cylinder_true (p : C₀ × I) :
    (segment f g).cylinder true p = (segment f g).cylinder false (p.1, σ p.2) := by
  have h := ((segment f g).cylinder_rev true p.1 p.2).symm
  erw [segment_edgeCast_apply] at h
  exact h

/-- The inclusion of the first vertex space `A` into the double mapping cylinder. -/
def segmentInl : C(A, (segment f g).TotalSpace) := (segment f g).vertexIncl false

/-- The inclusion of the second vertex space `B` into the double mapping cylinder. -/
def segmentInr : C(B, (segment f g).TotalSpace) := (segment f g).vertexIncl true

@[simp] theorem segmentInl_apply (a : A) :
    segmentInl f g a = (segment f g).vertexIncl false a := (rfl)

@[simp] theorem segmentInr_apply (b : B) :
    segmentInr f g b = (segment f g).vertexIncl true b := (rfl)

/-- The first vertex space `A` is embedded in the double mapping cylinder as a closed subspace. -/
theorem isClosedEmbedding_segmentInl : IsClosedEmbedding (segmentInl f g) :=
  isClosedEmbedding_vertexIncl (X := segment f g) false

/-- The second vertex space `B` is embedded in the double mapping cylinder as a closed subspace. -/
theorem isClosedEmbedding_segmentInr : IsClosedEmbedding (segmentInr f g) :=
  isClosedEmbedding_vertexIncl (X := segment f g) true

/-- The slice of the double mapping cylinder at a height strictly between `0` and `1` is a copy of
`C₀`. -/
theorem isEmbedding_segment_cylinder_false {t : I} (h₀ : 0 < t) (h₁ : t < 1) :
    IsEmbedding fun c : C₀ ↦ (segment f g).cylinder false (c, t) := by
  have h : (fun c : C₀ ↦ (segment f g).cylinder false (c, t)) =
      (segment f g).openCylinder false ∘ fun c ↦ (c, ⟨t, h₀, h₁⟩) :=
    funext fun c ↦ (openCylinder_apply (segment f g) false (c, ⟨t, h₀, h₁⟩)).symm
  rw [h]
  exact (isOpenEmbedding_openCylinder (X := segment f g) false).isEmbedding.comp
    (isEmbedding_prodMkLeft (⟨t, h₀, h₁⟩ : Set.Ioo (0 : I) 1))

/-- To prove a statement about the points of the double mapping cylinder, it is enough to prove it
on the two vertex spaces and on the forward cylinder. -/
@[elab_as_elim]
theorem segment_ind {motive : (segment f g).TotalSpace → Prop}
    (inl : ∀ a : A, motive ((segment f g).vertexIncl false a))
    (inr : ∀ b : B, motive ((segment f g).vertexIncl true b))
    (cylinder : ∀ x : C₀ × I, motive ((segment f g).cylinder false x))
    (x : (segment f g).TotalSpace) : motive x := by
  induction x using TotalSpace.ind with
  | vertex v p => cases v; exacts [inl p, inr p]
  | edge e p => cases e; exacts [cylinder p, segment_cylinder_true f g p ▸ cylinder _]

section Hom

variable {A' B' : Type u'} {C₀' : Type v'} [TopologicalSpace A'] [TopologicalSpace B']
  [TopologicalSpace C₀'] {f g} {f' : C(C₀', A')} {g' : C(C₀', B')}
  {φA : C(A, A')} {φB : C(B, B')} {φC : C(C₀, C₀')}

/-- The morphism of graphs of spaces over the segment given by a map of spans. The induced map of
double mapping cylinders is `(segmentHom hf hg).totalMap`. -/
def segmentHom (hf : φA.comp f = f'.comp φC) (hg : φB.comp g = g'.comp φC) :
    Hom (segment f g) (segment f' g') where
  vertexMap
    | false => φA
    | true => φB
  edgeMap _ := φC
  -- The darts `false` and `true` attach by `g` and `f`, by the definition of `segment`.
  map_ω
    | false => DFunLike.congr_fun hg
    | true => DFunLike.congr_fun hf

variable (hf : φA.comp f = f'.comp φC) (hg : φB.comp g = g'.comp φC)

@[simp] theorem segmentHom_vertexMap_false : (segmentHom hf hg).vertexMap false = φA := (rfl)

@[simp] theorem segmentHom_vertexMap_true : (segmentHom hf hg).vertexMap true = φB := (rfl)

@[simp] theorem segmentHom_edgeMap (y : SerreGraph.segment.GeomEdge) :
    (segmentHom hf hg).edgeMap y = φC := (rfl)

/-! The general lemmas on `Hom.totalMap` are stated for the vertex spaces of `segment f g`, which
are `A` and `B` only after reduction of a `cond`, so `simp` needs the following forms. -/

@[simp] theorem totalMap_segmentHom_vertexIncl_false (a : A) :
    (segmentHom hf hg).totalMap ((segment f g).vertexIncl false a) =
      (segment f' g').vertexIncl false (φA a) :=
  Hom.totalMap_vertexIncl ..

@[simp] theorem totalMap_segmentHom_vertexIncl_true (b : B) :
    (segmentHom hf hg).totalMap ((segment f g).vertexIncl true b) =
      (segment f' g').vertexIncl true (φB b) :=
  Hom.totalMap_vertexIncl ..

@[simp] theorem totalMap_segmentHom_cylinder_false (x : C₀ × I) :
    (segmentHom hf hg).totalMap ((segment f g).cylinder false x) =
      (segment f' g').cylinder false (φC x.1, x.2) :=
  Hom.totalMap_cylinder ..

end Hom

/-- The map from the mapping cylinder of `g` into the total space, carrying the free end
to its image under `f` in the first vertex space. -/
noncomputable def segmentMappingCylinderMap : C(MappingCylinder g, (segment f g).TotalSpace) :=
  MappingCylinder.lift (((segment f g).cylinder false).comp ContinuousMap.prodSwap)
    ((segment f g).vertexIncl true) (segment_cylinder_false_one f g)

@[simp] theorem segmentMappingCylinderMap_mkBase (b : B) :
    segmentMappingCylinderMap f g (MappingCylinder.mkBase g b) = (segment f g).vertexIncl true b :=
  MappingCylinder.lift_mkBase _ b

@[simp] theorem segmentMappingCylinderMap_mkCyl (p : I × C₀) :
    segmentMappingCylinderMap f g (MappingCylinder.mkCyl g p) =
      (segment f g).cylinder false (p.2, p.1) :=
  MappingCylinder.lift_mkCyl _ p

theorem segmentMappingCylinderMap_incl (p : C₀) :
    segmentMappingCylinderMap f g (MappingCylinder.incl g p) =
      (segment f g).vertexIncl false (f p) := by
  rw [MappingCylinder.incl_apply, segmentMappingCylinderMap_mkCyl]
  exact segment_cylinder_false_zero f g p

/-- The attaching map to the first vertex in the segment span, with domain and codomain lifted
to the common universe. -/
def segmentSpanLeft : TopCat.of (ULift.{u} C₀) ⟶ TopCat.of (ULift.{v} A) :=
  TopCat.ofHom (Homeomorph.ulift.symm.toContinuousMap.comp
    (f.comp Homeomorph.ulift.toContinuousMap))

@[simp↓] theorem segmentSpanLeft_apply (p : C₀) :
    segmentSpanLeft f (ULift.up p) = ULift.up (f p) := (rfl)

/-- The free-end inclusion into the mapping cylinder in the segment span, with domain lifted
to the universe of the cylinder. -/
noncomputable def segmentSpanRight : TopCat.of (ULift.{u} C₀) ⟶ TopCat.of (MappingCylinder g) :=
  TopCat.ofHom ((MappingCylinder.incl g).comp Homeomorph.ulift.toContinuousMap)

@[simp↓] theorem segmentSpanRight_apply (p : C₀) :
    segmentSpanRight g (ULift.up p) = MappingCylinder.incl g p := (rfl)

variable {D : Type w} [TopologicalSpace D]

/-- A continuous map out of the double mapping cylinder determined by maps on the two
vertex spaces and a cylinder map agreeing with them at both endpoints. -/
def segmentLift (a : C(A, D)) (b : C(B, D)) (k : C(C₀ × I, D))
    (h₀ : ∀ p, k (p, 0) = a (f p)) (h₁ : ∀ p, k (p, 1) = b (g p)) :
    C((segment f g).TotalSpace, D) := by
  let vertices : ∀ v, C((segment f g).vertexSpace v, D)
    | false => a
    | true => b
  let cylinders : ∀ e : SerreGraph.segment.E,
      C((segment f g).edgeSpace (SerreGraph.segment.toGeomEdge e) × I, D)
    | false => k
    | true => k.comp ((ContinuousMap.id C₀).prodMap symmHomeomorph.toContinuousMap)
  -- After simplifying the attaching maps, reduce the Boolean source and target indices.
  refine TotalSpace.lift vertices cylinders ?_ ?_ ?_
  · intro e p
    cases e <;> (simp [vertices, cylinders, h₀, h₁]; rfl)
  · intro e p
    cases e <;> (simp [vertices, cylinders, h₀, h₁]; rfl)
  · intro e p t
    erw [segment_edgeCast_apply f g e p]
    cases e
    · exact congrArg (fun s => k (p, s)) (symm_symm t)
    · rfl

@[simp] theorem segmentLift_vertex_false (a : C(A, D)) (b : C(B, D)) (k : C(C₀ × I, D))
    (h₀ : ∀ p, k (p, 0) = a (f p)) (h₁ : ∀ p, k (p, 1) = b (g p)) (p : A) :
    segmentLift f g a b k h₀ h₁ ((segment f g).vertexIncl false p) = a p :=
  TotalSpace.lift_vertexIncl ..

@[simp] theorem segmentLift_vertex_true (a : C(A, D)) (b : C(B, D)) (k : C(C₀ × I, D))
    (h₀ : ∀ p, k (p, 0) = a (f p)) (h₁ : ∀ p, k (p, 1) = b (g p)) (p : B) :
    segmentLift f g a b k h₀ h₁ ((segment f g).vertexIncl true p) = b p :=
  TotalSpace.lift_vertexIncl ..

@[simp] theorem segmentLift_cylinder_false (a : C(A, D)) (b : C(B, D)) (k : C(C₀ × I, D))
    (h₀ : ∀ p, k (p, 0) = a (f p)) (h₁ : ∀ p, k (p, 1) = b (g p)) (p : C₀ × I) :
    segmentLift f g a b k h₀ h₁ ((segment f g).cylinder false p) = k p :=
  TotalSpace.lift_cylinder ..

@[simp↓] theorem segmentLift_cylinder_true (a : C(A, D)) (b : C(B, D)) (k : C(C₀ × I, D))
    (h₀ : ∀ p, k (p, 0) = a (f p)) (h₁ : ∀ p, k (p, 1) = b (g p)) (p : C₀ × I) :
    segmentLift f g a b k h₀ h₁ ((segment f g).cylinder true p) = k (p.1, σ p.2) := by
  simp only [segment_cylinder_true, segmentLift_cylinder_false]

private noncomputable def segmentDesc
    (s : PushoutCocone (segmentSpanLeft f) (segmentSpanRight g)) :
    TopCat.of (segment f g).TotalSpace ⟶ s.pt :=
  TopCat.ofHom <| segmentLift f g (s.inl.hom.comp Homeomorph.ulift.symm.toContinuousMap)
    (s.inr.hom.comp (MappingCylinder.mkBase g))
    (s.inr.hom.comp ((MappingCylinder.mkCyl g).comp ContinuousMap.prodSwap))
    (fun p => (congrArg s.inr (MappingCylinder.incl_apply (f := g) p)).symm.trans
      (ConcreteCategory.congr_hom s.condition (ULift.up p)).symm)
    (fun p => congrArg s.inr (MappingCylinder.mkCyl_one p))

private theorem segmentDesc_vertex_false
    (s : PushoutCocone (segmentSpanLeft f) (segmentSpanRight g)) (p : A) :
    segmentDesc f g s ((segment f g).vertexIncl false p) = s.inl (ULift.up p) := by
  rw [segmentDesc, TopCat.ofHom_apply]
  exact segmentLift_vertex_false f g _ _ _ _ _ p

private theorem segmentDesc_vertex_true
    (s : PushoutCocone (segmentSpanLeft f) (segmentSpanRight g)) (p : B) :
    segmentDesc f g s ((segment f g).vertexIncl true p) = s.inr (MappingCylinder.mkBase g p) := by
  rw [segmentDesc, TopCat.ofHom_apply]
  exact segmentLift_vertex_true f g _ _ _ _ _ p

private theorem segmentDesc_cylinder_false
    (s : PushoutCocone (segmentSpanLeft f) (segmentSpanRight g)) (p : C₀ × I) :
    segmentDesc f g s ((segment f g).cylinder false p) =
      s.inr (MappingCylinder.mkCyl g (p.2, p.1)) := by
  rw [segmentDesc, TopCat.ofHom_apply]
  exact segmentLift_cylinder_false f g _ _ _ _ _ p

/-- The total space over a segment is the pushout of the lifted attaching map
`segmentSpanLeft f` and the lifted free-end inclusion `segmentSpanRight g`. -/
theorem segmentIsPushout :
    IsPushout (segmentSpanLeft f) (segmentSpanRight g)
      (TopCat.ofHom (ContinuousMap.comp (Y := A) ((segment f g).vertexIncl false)
        Homeomorph.ulift.toContinuousMap))
      (TopCat.ofHom (segmentMappingCylinderMap f g)) := by
  have h : segmentSpanLeft f ≫
        TopCat.ofHom (ContinuousMap.comp (Y := A) ((segment f g).vertexIncl false)
          Homeomorph.ulift.toContinuousMap) =
      segmentSpanRight g ≫ TopCat.ofHom (segmentMappingCylinderMap f g) := by
    apply TopCat.ext
    rintro ⟨p⟩
    exact (segmentMappingCylinderMap_incl f g p).symm
  refine IsPushout.of_isColimit' ⟨h⟩ (PushoutCocone.IsColimit.mk h (segmentDesc f g)
    (fun s => ?_) (fun s => ?_) fun s d ha hb => ?_)
  · apply TopCat.ext
    rintro ⟨p⟩
    exact segmentDesc_vertex_false f g s p
  · apply TopCat.ext
    intro p
    rw [TopCat.comp_app, TopCat.ofHom_apply]
    induction p using MappingCylinder.ind with
    | cyl q => rw [segmentMappingCylinderMap_mkCyl, segmentDesc_cylinder_false]
    | base b => rw [segmentMappingCylinderMap_mkBase, segmentDesc_vertex_true]
  · apply TopCat.hom_ext
    have hright (q : MappingCylinder g) : d (segmentMappingCylinderMap f g q) = s.inr q :=
      ConcreteCategory.congr_hom hb q
    apply TotalSpace.hom_ext
    · intro v p
      cases v
      · exact (ConcreteCategory.congr_hom ha (ULift.up p)).trans
          (segmentDesc_vertex_false f g s p).symm
      · rw [segmentDesc_vertex_true]
        simpa only [segmentMappingCylinderMap_mkBase] using hright (MappingCylinder.mkBase g p)
    · intro e p
      have hfalse (q : C₀ × I) :
          d ((segment f g).cylinder false q) =
            segmentDesc f g s ((segment f g).cylinder false q) := by
        rw [segmentDesc_cylinder_false]
        simpa only [segmentMappingCylinderMap_mkCyl, Prod.mk.eta] using
          hright (MappingCylinder.mkCyl g (q.2, q.1))
      cases e <;> simpa only [segment_cylinder_true] using hfalse _

/-- The homeomorphism from the double mapping cylinder to the canonical topological pushout. -/
noncomputable def segmentHomeomorphPushout :
    (segment f g).TotalSpace ≃ₜ ↥(pushout (segmentSpanLeft f) (segmentSpanRight g)) :=
  TopCat.homeoOfIso (segmentIsPushout f g).isoPushout

@[simp] theorem segmentHomeomorphPushout_vertexIncl_false (a : A) :
    segmentHomeomorphPushout f g ((segment f g).vertexIncl false a) =
      pushout.inl (segmentSpanLeft f) (segmentSpanRight g) (ULift.up a) :=
  ConcreteCategory.congr_hom (segmentIsPushout f g).inl_isoPushout_hom (ULift.up a)

@[simp] theorem segmentHomeomorphPushout_segmentMappingCylinderMap (p : MappingCylinder g) :
    segmentHomeomorphPushout f g (segmentMappingCylinderMap f g p) =
      pushout.inr (segmentSpanLeft f) (segmentSpanRight g) p :=
  ConcreteCategory.congr_hom (segmentIsPushout f g).inr_isoPushout_hom p

/-- In the pushout, the second vertex space lies in the base of the mapping cylinder. -/
@[simp] theorem segmentHomeomorphPushout_vertexIncl_true (b : B) :
    segmentHomeomorphPushout f g ((segment f g).vertexIncl true b) =
      pushout.inr (segmentSpanLeft f) (segmentSpanRight g) (MappingCylinder.mkBase g b) := by
  rw [← segmentMappingCylinderMap_mkBase, segmentHomeomorphPushout_segmentMappingCylinderMap]

/-- In the pushout, the forward cylinder comes from the cylinder of the second attaching map. -/
@[simp] theorem segmentHomeomorphPushout_cylinder_false (p : C₀ × I) :
    segmentHomeomorphPushout f g ((segment f g).cylinder false p) =
      pushout.inr (segmentSpanLeft f) (segmentSpanRight g)
        (MappingCylinder.mkCyl g (p.2, p.1)) := by
  simpa only [segmentMappingCylinderMap_mkCyl, Prod.mk.eta] using
    (segmentHomeomorphPushout_segmentMappingCylinderMap f g
      (MappingCylinder.mkCyl g (p.2, p.1)))

end TauCeti.GraphOfSpaces
