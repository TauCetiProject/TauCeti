/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.Skeleton
public import TauCeti.AlgebraicTopology.Reedy.LatchingMatching
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Computing Reedy boundaries by latching and matching

A Reedy factorisation gives a weakly initial object in each comma category for the
latching inclusion. The comparison need not be unique. Dually, the matching inclusion
gives weakly terminal objects. This proves finality and initiality both for the lower
degree slices and for the categories of elements of the boundaries.

See Berger and Moerdijk, *On an extension of the notion of Reedy category*, Lemma 6.2.
-/

public section

open CategoryTheory MorphismProperty

namespace TauCeti.ReedyData

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (R : ReedyData W₁ W₂ α) {X Y Z : C}

open Limits Opposite

include R in
/-- The Reedy midpoint maps to every factorisation with increasing second leg. -/
lemma exists_latching_comparison {f : X ⟶ Y} (p : W₁.MapFactorizationData W₂ f)
    (g : X ⟶ Z) (h : Z ⟶ Y) (hh : W₂ h) (w : g ≫ h = f) :
    ∃ k : p.Z ⟶ Z, p.i ≫ k = g ∧ k ≫ h = p.p := by
  obtain ⟨q⟩ := R.exists_fac g
  let other : W₁.MapFactorizationData W₂ f :=
    ⟨q.Z, q.i, q.p ≫ h, by simp [← Category.assoc, w], q.hi, W₂.comp_mem _ _ q.hp hh⟩
  obtain ⟨e, hi, hp⟩ := R.exists_iso f p other
  exact ⟨e.hom ≫ q.p, by rw [← Category.assoc, hi]; exact q.fac,
    (Category.assoc _ _ _).trans hp⟩

include R in
/-- Every factorisation with decreasing first leg maps to the Reedy midpoint. -/
lemma exists_matching_comparison {f : X ⟶ Y} (p : W₁.MapFactorizationData W₂ f)
    (g : X ⟶ Z) (h : Z ⟶ Y) (hg : W₁ g) (w : g ≫ h = f) :
    ∃ k : Z ⟶ p.Z, g ≫ k = p.i ∧ k ≫ p.p = h := by
  obtain ⟨q⟩ := R.exists_fac h
  let other : W₁.MapFactorizationData W₂ f :=
    ⟨q.Z, g ≫ q.i, q.p, by simp [w], W₁.comp_mem _ _ hg q.hi, q.hp⟩
  obtain ⟨e, hi, hp⟩ := R.exists_iso f other p
  exact ⟨q.i ≫ e.hom, (Category.assoc _ _ _).symm.trans hi,
    by rw [Category.assoc, hp]; exact q.fac⟩

private lemma latching_of_lt {f : X ⟶ Y} (p : W₁.MapFactorizationData W₂ f)
    (h : R.homDegree f < R.deg Y) : W₂.latchingIndex Y (Over.mk p.p) := by
  rw [R.homDegree_eq p] at h
  exact (latchingIndex_iff ..).2 ⟨p.hp, fun (he : IsIso p.p) ↦ h.ne (R.deg_eq_of_iso (asIso p.p))⟩

private lemma matching_of_lt {f : X ⟶ Y} (p : W₁.MapFactorizationData W₂ f)
    (h : R.homDegree f < R.deg X) : W₁.matchingIndex X (Under.mk p.i) := by
  rw [R.homDegree_eq p] at h
  exact (matchingIndex_iff ..).2 ⟨p.hi, fun (he : IsIso p.i) ↦ h.ne' (R.deg_eq_of_iso (asIso p.i))⟩

/-- Objects of the over category with source below the degree of the target. -/
def lowerOver (Y : C) : ObjectProperty (Over Y) := fun f ↦ R.deg f.left < R.deg Y

/-- Objects of the under category with target below the degree of the source. -/
def lowerUnder (X : C) : ObjectProperty (Under X) := fun f ↦ R.deg f.right < R.deg X

lemma latchingIndex_le (Y : C) : W₂.latchingIndex Y ≤ R.lowerOver Y := by
  intro f hf
  obtain ⟨h, hn⟩ := (latchingIndex_iff ..).1 hf
  exact R.lt₂ f.hom h hn

lemma matchingIndex_le (X : C) : W₁.matchingIndex X ≤ R.lowerUnder X := by
  intro f hf
  obtain ⟨h, hn⟩ := (matchingIndex_iff ..).1 hf
  exact R.lt₁ f.hom h hn

/-- Increasing maps suffice to compute the colimit over lower sources. -/
instance final_latchingIndex (Y : C) :
    (ObjectProperty.ιOfLE (R.latchingIndex_le Y)).Final where
  out x := by
    obtain ⟨p⟩ := R.exists_fac x.obj.hom
    let j : (W₂.latchingIndex Y).FullSubcategory :=
      ⟨Over.mk p.p, R.latching_of_lt p ((R.homDegree_le_source _).trans_lt x.property)⟩
    let start : StructuredArrow x (ObjectProperty.ιOfLE (R.latchingIndex_le Y)) :=
      StructuredArrow.mk (Y := j) (ObjectProperty.homMk (Over.homMk p.i p.fac))
    have step (y : StructuredArrow x (ObjectProperty.ιOfLE (R.latchingIndex_le Y))) :
        Nonempty (start ⟶ y) := by
      obtain ⟨k, hi, hp⟩ := R.exists_latching_comparison p y.hom.hom.left y.right.obj.hom
        ((latchingIndex_iff ..).1 y.right.property).1 (Over.w y.hom.hom)
      exact ⟨StructuredArrow.homMk (ObjectProperty.homMk (Over.homMk k hp))
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hi))⟩
    have : Nonempty _ := ⟨start⟩
    exact zigzag_isConnected fun a b ↦ Zigzag.of_inv_hom (step a).some (step b).some

/-- Decreasing maps suffice to compute the limit over lower targets. -/
instance initial_matchingIndex (X : C) :
    (ObjectProperty.ιOfLE (R.matchingIndex_le X)).Initial where
  out x := by
    obtain ⟨p⟩ := R.exists_fac x.obj.hom
    let j : (W₁.matchingIndex X).FullSubcategory :=
      ⟨Under.mk p.i, R.matching_of_lt p ((R.homDegree_le_target _).trans_lt x.property)⟩
    let finish : CostructuredArrow (ObjectProperty.ιOfLE (R.matchingIndex_le X)) x :=
      CostructuredArrow.mk (Y := j) (ObjectProperty.homMk (Under.homMk p.p p.fac))
    have step (y : CostructuredArrow (ObjectProperty.ιOfLE (R.matchingIndex_le X)) x) :
        Nonempty (y ⟶ finish) := by
      obtain ⟨k, hi, hp⟩ := R.exists_matching_comparison p y.left.obj.hom y.hom.hom.right
        ((matchingIndex_iff ..).1 y.left.property).1 (Under.w y.hom.hom)
      exact ⟨CostructuredArrow.homMk (ObjectProperty.homMk (Under.homMk k hi))
        (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext hp))⟩
    have : Nonempty _ := ⟨finish⟩
    exact zigzag_isConnected fun a b ↦ Zigzag.of_hom_inv (step a).some (step b).some

/-- A non-invertible increasing map is an element of the boundary. -/
def latchingToBoundary (Y : C) :
    (W₂.latchingIndex Y).FullSubcategory ⥤ (R.boundary Y).toFunctor.Elementsᵒᵖ where
  obj j := Opposite.op ((R.boundary Y).toFunctor.elementsMk (Opposite.op j.obj.left)
    ⟨j.obj.hom,
      (R.homDegree_le_source j.obj.hom).trans_lt (R.latchingIndex_le Y _ j.property)⟩)
  map g := Quiver.Hom.op ⟨g.hom.left.op, Subtype.ext (Over.w g.hom)⟩
  map_id _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext rfl)

/-- A non-invertible decreasing map is an element of the covariant boundary. -/
def matchingToCoboundary (X : C) :
    (W₁.matchingIndex X).FullSubcategory ⥤ (R.coboundary X).toFunctor.Elements where
  obj j := (R.coboundary X).toFunctor.elementsMk j.obj.right ⟨j.obj.hom,
    (R.homDegree_le_target j.obj.hom).trans_lt (R.matchingIndex_le X _ j.property)⟩
  map g := ⟨g.hom.right, Subtype.ext (Under.w g.hom)⟩
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

instance final_latchingToBoundary (Y : C) : (R.latchingToBoundary Y).Final where
  out x := by
    obtain ⟨p⟩ := R.exists_fac x.unop.val.val
    let j : (W₂.latchingIndex Y).FullSubcategory :=
      ⟨Over.mk p.p, R.latching_of_lt p x.unop.val.property⟩
    let start : StructuredArrow x (R.latchingToBoundary Y) :=
      StructuredArrow.mk (Y := j) (Quiver.Hom.op ⟨p.i.op, Subtype.ext p.fac⟩)
    have step (y : StructuredArrow x (R.latchingToBoundary Y)) : Nonempty (start ⟶ y) := by
      obtain ⟨k, hi, hp⟩ := R.exists_latching_comparison p y.hom.unop.hom.unop y.right.obj.hom
        ((latchingIndex_iff ..).1 y.right.property).1 (congrArg Subtype.val y.hom.unop.map_val)
      exact ⟨StructuredArrow.homMk (ObjectProperty.homMk (Over.homMk k hp))
        (Quiver.Hom.unop_inj (Functor.Elements.hom_ext (congrArg Quiver.Hom.op hi)))⟩
    have : Nonempty _ := ⟨start⟩
    exact zigzag_isConnected fun a b ↦ Zigzag.of_inv_hom (step a).some (step b).some

instance initial_matchingToCoboundary (X : C) : (R.matchingToCoboundary X).Initial where
  out x := by
    obtain ⟨p⟩ := R.exists_fac x.val.val
    let j : (W₁.matchingIndex X).FullSubcategory :=
      ⟨Under.mk p.i, R.matching_of_lt p x.val.property⟩
    let finish : CostructuredArrow (R.matchingToCoboundary X) x :=
      CostructuredArrow.mk (Y := j) ⟨p.p, Subtype.ext p.fac⟩
    have step (y : CostructuredArrow (R.matchingToCoboundary X) x) : Nonempty (y ⟶ finish) := by
      obtain ⟨k, hi, hp⟩ := R.exists_matching_comparison p y.left.obj.hom y.hom.hom
        ((matchingIndex_iff ..).1 y.left.property).1 (congrArg Subtype.val y.hom.map_val)
      exact ⟨CostructuredArrow.homMk (ObjectProperty.homMk (Under.homMk k hi))
        (Functor.Elements.hom_ext hp)⟩
    have : Nonempty _ := ⟨finish⟩
    exact zigzag_isConnected fun a b ↦ Zigzag.of_hom_inv (step a).some (step b).some

variable {M : Type*} [Category* M] (F : C ⥤ M)

/-- The latching object computes the colimit weighted by the boundary. -/
noncomputable def latchingObjIso (Y : C)
    [HasColimit ((Functor.Elements.π (R.boundary Y).toFunctor).op ⋙ unopUnop C ⋙ F)]
    [HasColimit (W₂.latchingDiagram Y ⋙ F)] :
    W₂.latchingObj F Y ≅
      colimit ((Functor.Elements.π (R.boundary Y).toFunctor).op ⋙ unopUnop C ⋙ F) :=
  Functor.Final.colimitIso (R.latchingToBoundary Y)
    ((Functor.Elements.π (R.boundary Y).toFunctor).op ⋙ unopUnop C ⋙ F)

/-- The matching object computes the limit weighted by the covariant boundary. -/
noncomputable def matchingObjIso (X : C)
    [HasWeightedLimit (R.coboundary X).toFunctor F]
    [HasLimit (W₁.matchingDiagram X ⋙ F)] :
    W₁.matchingObj F X ≅ (R.coboundary X).toFunctor.weightedLimObjObj F :=
  Functor.Initial.limitIso (R.matchingToCoboundary X)
    (Functor.Elements.π (R.coboundary X).toFunctor ⋙ F)

end TauCeti.ReedyData
