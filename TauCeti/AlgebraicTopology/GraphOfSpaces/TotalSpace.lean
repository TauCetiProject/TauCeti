/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The total space of a graph of spaces

The total space glues an interval cylinder for each geometric edge to the vertex spaces.
We use a cylinder for each dart before taking the quotient, and identify the two cylinders
of each edge by interval reversal. This gives canonical cylinder maps in both directions
without choosing an orientation of the graph.

The vertex and cylinder maps determine continuous maps out of the total space, including
maps induced by morphisms of graphs of spaces. A product version of the continuity criterion
allows homotopies to be checked on the same pieces. A normal form distinguishes vertex points
from interior cylinder points and identifies interior points only through reversal.

The construction follows Leary–Stancu, *Realising fusion systems*, arXiv:math/0701892v1,
§6.1, with both directions of each geometric edge represented before taking the quotient.
The normal-form argument extends the one for `TauCeti.MappingCylinder` in
`TauCeti.Topology.Homotopy.MappingCylinder` at revision
`012350b5bfd4ca782f9615a05268d708bc6d45c1`.
-/

public section

open Topology unitInterval

namespace TauCeti.GraphOfSpaces

universe u v w x w' x' w'' x''

variable {Γ : SerreGraph.{u, v}} (X : GraphOfSpaces.{u, v, w, x} Γ)

/-- The disjoint union of the vertex spaces and one cylinder for each dart. -/
abbrev TotalPre : Type (max u v w x) :=
  (Σ a, X.vertexSpace a) ⊕ Σ e : Γ.E, X.edgeSpace (Γ.toGeomEdge e) × I

/-- The generating identifications of the total space. The end at zero attaches to the source,
the end at one attaches to the target, and reversal identifies the two copies of a cylinder. -/
inductive TotalRel : X.TotalPre → X.TotalPre → Prop
  | src (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
      TotalRel (.inr ⟨e, p, 0⟩) (.inl ⟨Γ.src e, X.α e p⟩)
  | tgt (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
      TotalRel (.inr ⟨e, p, 1⟩) (.inl ⟨Γ.tgt e, X.ω e p⟩)
  | rev (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
      TotalRel (.inr ⟨e, p, t⟩) (.inr ⟨Γ.rev e, X.edgeCast e p, σ t⟩)

/-- The total space, with the quotient topology from the disjoint union of its pieces. -/
def TotalSpace : Type (max u v w x) := Quot X.TotalRel

namespace TotalSpace

instance : TopologicalSpace X.TotalSpace :=
  inferInstanceAs (TopologicalSpace (Quot X.TotalRel))

/-- The canonical quotient map from the disjoint union of the pieces to the total space. -/
def quotientMap : X.TotalPre → X.TotalSpace := Quot.mk _

theorem isQuotientMap_quotientMap : IsQuotientMap (quotientMap X) := isQuotientMap_quot_mk

/-- Two representatives give the same point precisely when the gluing relations identify them. -/
theorem quotientMap_eq_iff {a b : X.TotalPre} :
    quotientMap X a = quotientMap X b ↔ Relation.EqvGen X.TotalRel a b :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

end TotalSpace

/-- The canonical inclusion of a vertex space into the total space. -/
def vertexIncl (a : Γ.V) : C(X.vertexSpace a, X.TotalSpace) :=
  ⟨fun p => TotalSpace.quotientMap X (.inl ⟨a, p⟩),
    (TotalSpace.isQuotientMap_quotientMap X).continuous.comp
      (continuous_inl.comp continuous_sigmaMk)⟩

/-- Transporting a vertex point along an equality of vertices does not change its image in the
total space. -/
theorem vertexIncl_cast_congrArg {a b : Γ.V} (h : a = b) (p : X.vertexSpace a) :
    X.vertexIncl b (cast (congrArg X.vertexSpace h) p) = X.vertexIncl a p := by
  subst h
  rfl

/-- The canonical map of a dart cylinder into the total space. -/
def cylinder (e : Γ.E) : C(X.edgeSpace (Γ.toGeomEdge e) × I, X.TotalSpace) :=
  ⟨fun p => TotalSpace.quotientMap X (.inr ⟨e, p⟩),
    (TotalSpace.isQuotientMap_quotientMap X).continuous.comp
      (continuous_inr.comp continuous_sigmaMk)⟩

/-- Transporting a cylinder point along an equality of darts does not change its image in the
total space. -/
theorem cylinder_cast {e f : Γ.E} (h : e = f) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
    X.cylinder f (cast (congrArg (fun d => X.edgeSpace (Γ.toGeomEdge d)) h) p, t) =
      X.cylinder e (p, t) := by
  subst h
  rfl

namespace TotalSpace

@[simp] theorem quotientMap_inl (a : Γ.V) (p : X.vertexSpace a) :
    quotientMap X (.inl ⟨a, p⟩) = X.vertexIncl a p := (rfl)

@[simp] theorem quotientMap_inr (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e) × I) :
    quotientMap X (.inr ⟨e, p⟩) = X.cylinder e p := (rfl)

end TotalSpace

/-- Including a point of a vertex space transported along an equality of vertices gives the same
point of the total space. -/
@[simp] theorem vertexIncl_cast {a a' : Γ.V} (h : a = a') (p : X.vertexSpace a) :
    X.vertexIncl a' (Homeomorph.cast X.vertexSpace h p) = X.vertexIncl a p := by
  subst h
  rw [Homeomorph.cast_apply, cast_eq]

@[simp] theorem cylinder_zero (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.cylinder e (p, 0) = X.vertexIncl (Γ.src e) (X.α e p) :=
  Quot.sound (.src e p)

@[simp] theorem cylinder_one (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.cylinder e (p, 1) = X.vertexIncl (Γ.tgt e) (X.ω e p) :=
  Quot.sound (.tgt e p)

/-- Traversing the reversed cylinder at the reversed parameter gives the same point. -/
theorem cylinder_rev (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
    X.cylinder (Γ.rev e) (X.edgeCast e p, σ t) = X.cylinder e (p, t) :=
  (Quot.sound (.rev e p t)).symm

section Identifications

/-- The parameter of a dart cylinder in the direction of the chosen dart of its edge. -/
private noncomputable def orientedTime (e : Γ.E) (t : I) : I :=
  by
    classical
    exact if SerreGraph.GeomEdge.out Γ (Γ.toGeomEdge e) = e then t else σ t

/-- An endpoint is represented by its attached vertex point. An interior point is represented
by its geometric edge and its coordinate in the cylinder of the chosen dart. -/
private noncomputable def normalize :
    X.TotalPre → (Σ a, X.vertexSpace a) ⊕ Σ y : Γ.GeomEdge, X.edgeSpace y × I
  | .inl p => .inl p
  | .inr ⟨e, p, t⟩ =>
    if t = 0 then .inl ⟨Γ.src e, X.α e p⟩
    else if t = 1 then .inl ⟨Γ.tgt e, X.ω e p⟩
    else .inr ⟨Γ.toGeomEdge e, p, orientedTime e t⟩

private theorem normalize_rev (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I) :
    normalize X (.inr ⟨Γ.rev e, X.edgeCast e p, σ t⟩) = normalize X (.inr ⟨e, p, t⟩) := by
  by_cases h₀ : t = 0
  · subst t
    simp only [normalize, symm_zero, zero_ne_one, one_ne_zero, ite_false, ite_true]
    exact congrArg Sum.inl (Sigma.ext (Γ.tgt_rev e) (by
      rw [X.ω_rev_edgeCast]
      exact cast_heq _ _))
  by_cases h₁ : t = 1
  · subst t
    simp only [normalize, symm_one, one_ne_zero, ite_false, ite_true, X.α_rev_edgeCast]
    exact congrArg Sum.inl (Sigma.ext (Γ.src_rev e) HEq.rfl)
  have hσ₀ : σ t ≠ 0 := mt symm_eq_zero.mp h₁
  have hσ₁ : σ t ≠ 1 := mt symm_eq_one.mp h₀
  have ht : orientedTime (Γ.rev e) (σ t) = orientedTime e t := by
    rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev Γ e with h | h
    · simp [orientedTime, h, Ne.symm (Γ.rev_ne e)]
    · simp [orientedTime, h, Γ.rev_ne e]
  simp only [normalize, h₀, h₁, hσ₀, hσ₁, ite_false, ht]
  apply congrArg Sum.inr
  have hp : (⟨_, X.edgeCast e p⟩ : Σ y, X.edgeSpace y) = ⟨_, p⟩ :=
    Sigma.ext (Γ.toGeomEdge_rev e) (X.edgeCast_apply e p ▸ cast_heq _ _)
  exact congrArg (Sigma.map (β₂ := fun y => X.edgeSpace y × I) id
    (fun _ q => (q, orientedTime e t))) hp

private theorem normalize_eq_of_quotientMap_eq {a b : X.TotalPre}
    (h : TotalSpace.quotientMap X a = TotalSpace.quotientMap X b) :
    normalize X a = normalize X b := by
  have hab := (TotalSpace.quotientMap_eq_iff X).mp h
  clear h
  induction hab with
  | rel _ _ hab =>
    cases hab with
    | src e p => simp [normalize]
    | tgt e p => simp [normalize]
    | rev e p t => exact (normalize_rev X e p t).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vertex points are identified only by equality in the disjoint union of vertex spaces. -/
theorem vertexIncl_eq_vertexIncl_iff {a b : Γ.V} {p : X.vertexSpace a} {q : X.vertexSpace b} :
    X.vertexIncl a p = X.vertexIncl b q ↔
      (⟨a, p⟩ : Σ a, X.vertexSpace a) = ⟨b, q⟩ := by
  refine ⟨fun h => ?_, fun h => congrArg (TotalSpace.quotientMap X ∘ Sum.inl) h⟩
  have hn := normalize_eq_of_quotientMap_eq X
    ((TotalSpace.quotientMap_inl X a p).trans (h.trans (TotalSpace.quotientMap_inl X b q).symm))
  exact Sum.inl.inj hn

/-- A cylinder intersects the vertex spaces exactly at its two attached ends. -/
theorem cylinder_eq_vertexIncl_iff (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) (t : I)
    (a : Γ.V) (q : X.vertexSpace a) :
    X.cylinder e (p, t) = X.vertexIncl a q ↔
      (t = 0 ∧ X.vertexIncl (Γ.src e) (X.α e p) = X.vertexIncl a q) ∨
      (t = 1 ∧ X.vertexIncl (Γ.tgt e) (X.ω e p) = X.vertexIncl a q) := by
  by_cases h₀ : t = 0
  · simp [h₀]
  by_cases h₁ : t = 1
  · simp [h₁]
  simp only [h₀, h₁, false_and, or_self, iff_false]
  intro h
  have hn := normalize_eq_of_quotientMap_eq X
    ((TotalSpace.quotientMap_inr X e (p, t)).trans
      (h.trans (TotalSpace.quotientMap_inl X a q).symm))
  simp [normalize, h₀, h₁] at hn

private theorem normalize_eq_of_cylinder_eq_interior {e f : Γ.E}
    {p : X.edgeSpace (Γ.toGeomEdge e)} {q : X.edgeSpace (Γ.toGeomEdge f)} {s t : I}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : X.cylinder e (p, s) = X.cylinder f (q, t)) :
    (⟨Γ.toGeomEdge e, p, orientedTime e s⟩ :
        Σ y, X.edgeSpace y × I) =
      ⟨Γ.toGeomEdge f, q, orientedTime f t⟩ := by
  have hn := normalize_eq_of_quotientMap_eq X
    ((TotalSpace.quotientMap_inr X e (p, s)).trans
      (h.trans (TotalSpace.quotientMap_inr X f (q, t)).symm))
  by_cases ht₀ : t = 0
  · simp [normalize, hs₀, hs₁, ht₀] at hn
  by_cases ht₁ : t = 1
  · simp [normalize, hs₀, hs₁, ht₁] at hn
  simpa only [normalize, hs₀, hs₁, ht₀, ht₁, ite_false, Sum.inr.injEq] using hn

/-- Within a fixed dart cylinder, interior points are identified only by equality. -/
theorem cylinder_eq_cylinder_iff_of_ne_endpoints {e : Γ.E}
    {p q : X.edgeSpace (Γ.toGeomEdge e)} {s t : I}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    X.cylinder e (p, s) = X.cylinder e (q, t) ↔ (p, s) = (q, t) := by
  refine ⟨fun h => ?_, congrArg (X.cylinder e)⟩
  have hn := normalize_eq_of_cylinder_eq_interior X hs₀ hs₁ h
  by_cases he : SerreGraph.GeomEdge.out Γ (Γ.toGeomEdge e) = e
  · simpa [orientedTime, he] using hn
  · simpa [orientedTime, he, Prod.ext_iff, symm_inj] using hn

/-- Interior points of two dart cylinders have the same image precisely when the original
representatives agree or one is the reversal of the other. Only one point needs to be assumed
interior. -/
theorem cylinder_eq_cylinder_iff_of_interior {e f : Γ.E}
    {p : X.edgeSpace (Γ.toGeomEdge e)} {q : X.edgeSpace (Γ.toGeomEdge f)} {s t : I}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    X.cylinder e (p, s) = X.cylinder f (q, t) ↔
      (⟨e, p, s⟩ : Σ d, X.edgeSpace (Γ.toGeomEdge d) × I) = ⟨f, q, t⟩ ∨
      (⟨Γ.rev e, X.edgeCast e p, σ s⟩ : Σ d, X.edgeSpace (Γ.toGeomEdge d) × I) =
        ⟨f, q, t⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hn := normalize_eq_of_cylinder_eq_interior X hs₀ hs₁ h
    rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp (congrArg Sigma.fst hn) with hd | hd
    · subst f
      exact Or.inl (congrArg (Sigma.mk e)
        ((X.cylinder_eq_cylinder_iff_of_ne_endpoints hs₀ hs₁).mp h))
    · subst f
      rw [← X.cylinder_rev e p s] at h
      have hσ₀ : σ s ≠ 0 := mt symm_eq_zero.mp hs₁
      have hσ₁ : σ s ≠ 1 := mt symm_eq_one.mp hs₀
      exact Or.inr (congrArg (Sigma.mk (Γ.rev e))
        ((X.cylinder_eq_cylinder_iff_of_ne_endpoints hσ₀ hσ₁).mp h))
  · rintro (h | h)
    · exact congrArg (fun z => X.cylinder z.1 z.2) h
    · exact (X.cylinder_rev e p s).symm.trans (congrArg (fun z => X.cylinder z.1 z.2) h)

end Identifications

namespace TotalSpace

variable {X}

/-- To prove a property of all points, it suffices to check the vertex spaces and cylinders. -/
@[elab_as_elim] theorem ind {P : X.TotalSpace → Prop}
    (vertex : ∀ a p, P (X.vertexIncl a p)) (edge : ∀ e p, P (X.cylinder e p))
    (z : X.TotalSpace) : P z := by
  obtain ⟨⟨a, p⟩ | ⟨e, p⟩, rfl⟩ := (isQuotientMap_quotientMap X).surjective z
  · exact vertex a p
  · exact edge e p

section Lift

variable {Z : Type*} [TopologicalSpace Z]
  (g : ∀ a, C(X.vertexSpace a, Z)) (h : ∀ e, C(X.edgeSpace (Γ.toGeomEdge e) × I, Z))
  (h₀ : ∀ e p, h e (p, 0) = g (Γ.src e) (X.α e p))
  (h₁ : ∀ e p, h e (p, 1) = g (Γ.tgt e) (X.ω e p))
  (hrev : ∀ e p t, h (Γ.rev e) (X.edgeCast e p, σ t) = h e (p, t))

/-- Assemble a continuous map from compatible continuous maps on the vertex spaces and
cylinders. Compatibility means agreement on the ends and under reversal. -/
def lift : C(X.TotalSpace, Z) :=
  ⟨Quot.lift (Sum.elim (fun p => g p.1 p.2) (fun p => h p.1 p.2)) (by
      intro _ _ hr
      cases hr with
      | src e p => exact h₀ e p
      | tgt e p => exact h₁ e p
      | rev e p t => exact (hrev e p t).symm),
    (isQuotientMap_quotientMap X).continuous_iff.mpr (continuous_sum_dom.mpr
      ⟨continuous_sigma fun a => (g a).continuous,
        continuous_sigma fun e => (h e).continuous⟩)⟩

@[simp] theorem lift_vertexIncl (a : Γ.V) (p : X.vertexSpace a) :
    lift g h h₀ h₁ hrev (X.vertexIncl a p) = g a p := (rfl)

@[simp] theorem lift_cylinder (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e) × I) :
    lift g h h₀ h₁ hrev (X.cylinder e p) = h e p := (rfl)

/-- Maps out of the total space are determined by their values on the vertex spaces and
cylinders. In particular `lift` is the unique continuous map with its prescribed restrictions. -/
@[ext] theorem hom_ext {F G : C(X.TotalSpace, Z)}
    (vertex : ∀ a p, F (X.vertexIncl a p) = G (X.vertexIncl a p))
    (edge : ∀ e p, F (X.cylinder e p) = G (X.cylinder e p)) : F = G :=
  ContinuousMap.ext (ind vertex edge)

end Lift

/-- A map from the total space times a locally compact space is continuous exactly when its
restrictions to the products with each vertex space and each dart cylinder are continuous. -/
theorem continuous_prod_iff {K Z : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace Z] {f : X.TotalSpace × K → Z} :
    Continuous f ↔
      (∀ a, Continuous fun p : X.vertexSpace a × K => f (X.vertexIncl a p.1, p.2)) ∧
      (∀ e, Continuous fun p : (X.edgeSpace (Γ.toGeomEdge e) × I) × K =>
        f (X.cylinder e p.1, p.2)) := by
  refine ⟨fun hf => ⟨fun a => hf.comp ((X.vertexIncl a).continuous.prodMap continuous_id),
    fun e => hf.comp ((X.cylinder e).continuous.prodMap continuous_id)⟩,
    fun ⟨hv, he⟩ => (isQuotientMap_quotientMap X).continuous_lift_prod_left ?_⟩
  rw [← Homeomorph.sumProdDistrib.symm.comp_continuous_iff', continuous_sum_dom]
  constructor
  · rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff', continuous_sigma_iff]
    exact hv
  · rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff', continuous_sigma_iff]
    exact he

end TotalSpace

namespace Hom

variable {X} {Y : GraphOfSpaces.{u, v, w', x'} Γ} {Z : GraphOfSpaces.{u, v, w'', x''} Γ}

/-- The induced continuous map of total spaces, acting on each cylinder by the corresponding
edge map and leaving the interval parameter unchanged. -/
def totalMap (f : Hom X Y) : C(X.TotalSpace, Y.TotalSpace) :=
  TotalSpace.lift (fun a => (Y.vertexIncl a).comp (f.vertexMap a))
    (fun e => (Y.cylinder e).comp ((f.edgeMap (Γ.toGeomEdge e)).prodMap (ContinuousMap.id I)))
    (fun e p => by simp [← f.map_α])
    (fun e p => by simp [← f.map_ω])
    (fun e p t => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, ContinuousMap.id_apply,
        Prod.map_apply, f.map_edgeCast, Y.cylinder_rev])

@[simp] theorem totalMap_vertexIncl (f : Hom X Y) (a : Γ.V) (p : X.vertexSpace a) :
    f.totalMap (X.vertexIncl a p) = Y.vertexIncl a (f.vertexMap a p) := (rfl)

@[simp] theorem totalMap_cylinder (f : Hom X Y) (e : Γ.E)
    (p : X.edgeSpace (Γ.toGeomEdge e) × I) :
    f.totalMap (X.cylinder e p) = Y.cylinder e (f.edgeMap _ p.1, p.2) := (rfl)

@[simp] theorem totalMap_id : (Hom.id X).totalMap = ContinuousMap.id X.TotalSpace := by
  apply TotalSpace.hom_ext <;> simp

@[simp] theorem totalMap_comp (g : Hom Y Z) (f : Hom X Y) :
    (g.comp f).totalMap = g.totalMap.comp f.totalMap := by
  apply TotalSpace.hom_ext <;> simp

end Hom

end TauCeti.GraphOfSpaces
