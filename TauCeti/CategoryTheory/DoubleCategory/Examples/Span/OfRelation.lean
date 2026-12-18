/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The span of related pairs

A relation determines a span whose apex is its type of related pairs and whose legs are
the two projections. Relation-preserving cells act on this span by applying their frames
to each pair. This gives a normal lax double functor from relations to spans of types.
Its composition comparison forgets the shared middle point of two related pairs.

Cells into a span of related pairs are uniquely determined by their frames. This expresses
the joint injectivity of its legs and makes the lax coherence equations automatic.
The construction is the right-hand functor in the span–relation adjunction.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 2.4 and 6.4.
-/

public section

universe u

namespace TauCeti.RelDbl

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Span
open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {X Y Z W : RelDbl.{u}}

/-- The span of pairs satisfying a relation, with the coordinate projections as legs. -/
-- The apex must compute in the dependent types of the pointwise formulas below.
@[expose]
def span (R : Loose X Y) :
    Loose (D := SpanDbl (Type u)) ⟨X.obj⟩ ⟨Y.obj⟩ where
  apex := {p : X.obj × Y.obj // R p.1 p.2}
  l := ↾fun p ↦ p.val.1
  r := ↾fun p ↦ p.val.2
  wl := trivial
  wr := trivial

@[simp]
theorem span_l_apply (R : Loose X Y) (p : (span R).apex) :
    (span R).l p = p.val.1 := (rfl)

@[simp]
theorem span_r_apply (R : Loose X Y) (p : (span R).apex) :
    (span R).r p = p.val.2 := (rfl)

/-- A framed map into a span of related pairs is determined by its frames. -/
instance subsingleton_spanCell {A B : SpanDbl (Type u)}
    (m : Loose A B) (R : Loose X Y)
    (f : A ⟶ ⟨X.obj⟩) (g : B ⟶ ⟨Y.obj⟩) : Subsingleton (Cell m (span R) f g) where
  allEq α β := by
    apply FramedHom.ext
    ext p
    apply Subtype.ext
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom α.hom_l p).trans
        (ConcreteCategory.congr_hom β.hom_l p).symm
    · exact (ConcreteCategory.congr_hom α.hom_r p).trans
        (ConcreteCategory.congr_hom β.hom_r p).symm

/-- Lift a span into a relation's span when its legs, after applying the frames,
always form a related pair. -/
def spanLift (R : Loose X Y) {A B : Type u}
    (m : Span (⊤ : MorphismProperty (Type u)) ⊤ A B) (f : A ⟶ X.obj) (g : B ⟶ Y.obj)
    (h : ∀ p : m.apex, R (f (m.l p)) (g (m.r p))) : FramedHom m (span R) f g where
  hom := ↾fun p ↦ ⟨(f (m.l p), g (m.r p)), h p⟩

@[simp]
theorem spanLift_hom_apply (R : Loose X Y) {A B : Type u}
    (m : Span (⊤ : MorphismProperty (Type u)) ⊤ A B)
    (f : A ⟶ X.obj) (g : B ⟶ Y.obj) (h : ∀ p : m.apex, R (f (m.l p)) (g (m.r p)))
    (p : m.apex) : (spanLift R m f g h).hom p = ⟨(f (m.l p), g (m.r p)), h p⟩ := (rfl)

/-- A framed map into the span of a relation exists exactly when the framed legs
of the source span satisfy that relation. -/
@[simp]
theorem nonempty_spanCell_iff (R : Loose X Y) {A B : Type u}
    (m : Span (⊤ : MorphismProperty (Type u)) ⊤ A B)
    (f : A ⟶ X.obj) (g : B ⟶ Y.obj) :
    Nonempty (FramedHom m (span R) f g) ↔ ∀ p : m.apex, R (f (m.l p)) (g (m.r p)) := by
  constructor
  · rintro ⟨α⟩ p
    have hl := ConcreteCategory.congr_hom α.hom_l p
    have hr := ConcreteCategory.congr_hom α.hom_r p
    simp only [types_comp_apply] at hl hr
    rw [← hl, ← hr]
    exact (α.hom p).property
  · exact fun h ↦ ⟨spanLift R m f g h⟩

/-- Relation-preserving cells act on related pairs by applying their two frames. -/
-- Exposed so the object and loose-arrow maps compute in the dependent component formulas.
@[expose, implicit_reducible]
noncomputable def toSpanPrelax : PrelaxDoubleFunctor RelDbl.{u} (SpanDbl (Type u)) where
  toFunctor := objFunctor ⋙ SpanDbl.ofCat (Type u)
  mapLoose R := span R
  mapCell α := spanLift _ _ _ _ fun p ↦ cell_apply α p.property
  mapCell_id m := (subsingleton_spanCell _ m _ _).elim _ _
  mapCell_vcomp _ _ _ _ := (subsingleton_spanCell _ _ _ _).elim _ _

@[simp]
theorem toSpanPrelax_toFunctor :
    toSpanPrelax.{u}.toFunctor = objFunctor ⋙ SpanDbl.ofCat (Type u) := (rfl)

@[simp]
theorem toSpanPrelax_mapLoose (R : Loose X Y) : toSpanPrelax.mapLoose R = span R := (rfl)

@[simp]
theorem toSpanPrelax_mapCell_hom_apply {R : Loose X Y} {S : Loose Z W}
    {f : X ⟶ Z} {g : Y ⟶ W} (α : Cell R S f g) (p : (span R).apex) :
    FramedHom.hom (toSpanPrelax.{u}.mapCell α) p =
      ⟨(f p.val.1, g p.val.2), cell_apply α p.property⟩ := (rfl)

/-- The lax composition comparison forgets the middle point of two composable related pairs. -/
noncomputable def spanComp (R : Loose X Y) (S : Loose Y Z) :
    Globular (D := SpanDbl (Type u)) (span R ⊙ span S) (span (R ⊙ S)) := by
  let R' : (⟨X.obj⟩ : SpanBicat (Type u) ⊤ ⊤) ⟶ ⟨Y.obj⟩ := span R
  let S' : (⟨Y.obj⟩ : SpanBicat (Type u) ⊤ ⊤) ⟶ ⟨Z.obj⟩ := span S
  refine spanLift _ _ (𝟙 _) (𝟙 _) fun p ↦ ?_
  -- Loose composition in SpanDbl uses the same SpanBicat pullback and projections.
  have hp' := ConcreteCategory.congr_hom (SpanBicat.comp_comm R' S') p
  have hp : ((SpanBicat.πₗ R' S') p).val.2 = ((SpanBicat.πᵣ R' S') p).val.1 :=
    (span_r_apply R _).symm.trans (hp'.trans (span_l_apply S _))
  have hl : (span R ⊙ span S).l p = ((SpanBicat.πₗ R' S') p).val.1 :=
    ConcreteCategory.congr_hom (SpanBicat.comp_l R' S') p
  have hr : (span R ⊙ span S).r p = ((SpanBicat.πᵣ R' S') p).val.2 :=
    ConcreteCategory.congr_hom (SpanBicat.comp_r R' S') p
  exact ⟨((SpanBicat.πₗ R' S') p).val.2,
    hl.symm ▸ ((SpanBicat.πₗ R' S') p).property,
    hr.symm ▸ hp.symm ▸ ((SpanBicat.πᵣ R' S') p).property⟩

@[simp]
theorem spanComp_hom_val (R : Loose X Y) (S : Loose Y Z) (p : (span R ⊙ span S).apex) :
    (FramedHom.hom (spanComp R S) p).val =
      ((span R ⊙ span S).l p, (span R ⊙ span S).r p) := (rfl)

/-- The diagonal identifies the identity span with the span of the equality relation. -/
noncomputable def spanUnit (X : RelDbl.{u}) :
    Globular (D := SpanDbl (Type u)) (looseId ⟨X.obj⟩) (span (looseId X)) :=
  spanLift _ _ (𝟙 _) (𝟙 _) fun _ ↦ rfl

@[simp]
theorem spanUnit_hom_apply (X : RelDbl.{u}) (x : X.obj) :
    FramedHom.hom (spanUnit X) x = ⟨(x, x), rfl⟩ := (rfl)

/-- The normal lax double functor taking a relation to its span of related pairs. -/
-- Exposed so the underlying action computes in the dependent comparison-cell formulas.
@[expose, implicit_reducible]
noncomputable def toSpanLax : LaxDoubleFunctor RelDbl.{u} (SpanDbl (Type u)) where
  toPrelaxDoubleFunctor := toSpanPrelax
  mapUnit := spanUnit
  mapComp := spanComp
  mapUnit_naturality _ := (subsingleton_spanCell _ _ _ _).elim _ _
  mapComp_naturality _ _ := (subsingleton_spanCell _ _ _ _).elim _ _
  mapComp_assoc _ _ _ := (subsingleton_spanCell _ _ _ _).elim _ _
  mapUnit_left _ := (subsingleton_spanCell _ _ _ _).elim _ _
  mapUnit_right _ := (subsingleton_spanCell _ _ _ _).elim _ _

@[simp]
theorem toSpanLax_toPrelaxDoubleFunctor :
    toSpanLax.{u}.toPrelaxDoubleFunctor = toSpanPrelax := (rfl)

@[simp]
theorem toSpanLax_mapUnit (X : RelDbl.{u}) : toSpanLax.mapUnit X = spanUnit X := (rfl)

@[simp]
theorem toSpanLax_mapComp (R : Loose X Y) (S : Loose Y Z) :
    toSpanLax.mapComp R S = spanComp R S := (rfl)

/-- The unit comparison is invertible: an equality pair is uniquely determined by
either coordinate. -/
instance toSpanLax_isNormal : toSpanLax.{u}.IsNormal where
  isIsoCell_mapUnit X := by
    rw [toSpanLax_mapUnit]
    apply (SpanDbl.isIsoCell_iff_isIso_hom _).mpr
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro x y h
      exact congrArg (fun p ↦ p.val.1) h
    · rintro ⟨⟨x, y⟩, h⟩
      refine ⟨x, ?_⟩
      exact (spanUnit_hom_apply X x).trans (Subtype.ext (Prod.ext rfl h))

end TauCeti.RelDbl
