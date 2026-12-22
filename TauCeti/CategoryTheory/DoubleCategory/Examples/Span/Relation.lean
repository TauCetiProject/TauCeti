/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# From spans of types to relations

A span of types represents the relation consisting of pairs in the image of its two legs.
A framed map of spans preserves these relations. The resulting double functor
`TauCeti.SpanDbl.toRel` is pseudo: the image of a pullback composite is precisely relational
composition. This uses the universal property of the pullback, independently of its choice.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 2.4 and 6.4.
-/

public section

universe u

namespace TauCeti.SpanDbl

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Span
open ConcreteCategory
open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- The relation-image map on objects, tight arrows, loose arrows and framed cells,
before supplying its loose comparison isomorphisms. -/
-- The object and loose-arrow maps must compute in dependent cell types.
@[expose, implicit_reducible]
def toRelPrelax : PrelaxDoubleFunctor (SpanDbl (Type u)) RelDbl.{u} where
  obj a := .of a.of
  map f := fun x ↦ f.hom x
  mapLoose m := fun x y ↦ ∃ s : m.apex, m.l s = x ∧ m.r s = y
  mapCell {a b c d m n f g} α := RelDbl.cellMk fun x y ⟨s, hs, ht⟩ ↦
    ⟨α.hom s, (congr_hom α.hom_l s).trans (congrArg (fun x ↦ f.hom x) hs),
      (congr_hom α.hom_r s).trans (congrArg (fun y ↦ g.hom y) ht)⟩
  mapCell_id _ := @Subsingleton.elim _ (IsFlat.instSubsingletonCell (D := RelDbl.{u})) _ _
  mapCell_vcomp _ _ _ _ :=
    @Subsingleton.elim _ (IsFlat.instSubsingletonCell (D := RelDbl.{u})) _ _

@[simp]
theorem toRelPrelax_obj (a : SpanDbl (Type u)) : toRelPrelax.obj a = .of a.of := (rfl)

@[simp]
theorem toRelPrelax_map_apply {a b : SpanDbl (Type u)} (f : a ⟶ b) (x : a.of) :
    toRelPrelax.map f x = f.hom x := (rfl)

/-- Membership in the relation represented by a span is witnessed by an apex element. -/
@[simp]
theorem toRelPrelax_mapLoose_iff {a b : SpanDbl (Type u)} (m : Loose a b)
    (x : a.of) (y : b.of) :
    toRelPrelax.mapLoose m x y ↔ ∃ s : m.apex, m.l s = x ∧ m.r s = y := Iff.rfl

/-- The identity span represents the equality relation. -/
@[simp]
theorem toRelPrelax_mapLoose_id (a : SpanDbl (Type u)) :
    toRelPrelax.mapLoose (looseId a) = looseId (toRelPrelax.obj a) := by
  apply RelDbl.loose_ext
  intro x y
  simp only [toRelPrelax_mapLoose_iff, RelDbl.looseId_apply]
  -- The loose identity in SpanDbl is the span with both legs the identity function.
  exact ⟨fun ⟨s, hs, ht⟩ ↦ hs.symm.trans ht, fun h ↦ ⟨x, rfl, h⟩⟩

/-- A pullback composite of spans represents relational composition. -/
@[simp]
theorem toRelPrelax_mapLoose_comp {a b c : SpanDbl (Type u)}
    (m : Loose a b) (n : Loose b c) :
    toRelPrelax.mapLoose (m ⊙ n) =
      toRelPrelax.{u}.mapLoose m ⊙ toRelPrelax.{u}.mapLoose n := by
  let π₁ := SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n
  let π₂ := SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n
  have hp := SpanBicat.isPullback_compPullbackCone
    (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n
  have hl := SpanBicat.comp_l (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n
  have hr := SpanBicat.comp_r (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n
  apply RelDbl.loose_ext
  intro x z
  simp only [toRelPrelax_mapLoose_iff, RelDbl.looseComp_apply]
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨m.r (π₁ s), ⟨π₁ s, ?_, rfl⟩, ⟨π₂ s, ?_, ?_⟩⟩
    · exact (congr_hom hl s).symm.trans hs
    · exact (congr_hom hp.w s).symm
    · exact (congr_hom hr s).symm.trans ht
  · rintro ⟨y, ⟨s, hs, ht⟩, ⟨t, hu, hv⟩⟩
    obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback hp s t (ht.trans hu.symm)
    refine ⟨p, ?_, ?_⟩
    · exact (congr_hom hl p).trans ((congrArg m.l hp₁).trans hs)
    · exact (congr_hom hr p).trans ((congrArg n.r hp₂).trans hv)

/-- The pseudo double functor from spans of types to relations. Its loose comparison
isomorphisms express the equality and relational-composition descriptions of span images. -/
-- Exposed so its endpoint and loose-arrow fields compute in the component formulas below.
@[expose]
def toRel : PseudoDoubleFunctor (SpanDbl (Type u)) RelDbl.{u} where
  toPrelaxDoubleFunctor := toRelPrelax
  mapUnit a := GlobularIso.eqToIso (toRelPrelax_mapLoose_id a).symm
  mapComp m n := GlobularIso.eqToIso (toRelPrelax_mapLoose_comp m n).symm
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem toRel_toPrelaxDoubleFunctor : toRel.{u}.toPrelaxDoubleFunctor = toRelPrelax.{u} := (rfl)

@[simp]
theorem toRel_mapUnit (a : SpanDbl (Type u)) :
    toRel.mapUnit a = GlobularIso.eqToIso (toRelPrelax_mapLoose_id a).symm := (rfl)

@[simp]
theorem toRel_mapComp {a b c : SpanDbl (Type u)} (m : Loose a b) (n : Loose b c) :
    toRel.mapComp m n = GlobularIso.eqToIso (toRelPrelax_mapLoose_comp m n).symm := (rfl)

end TauCeti.SpanDbl
