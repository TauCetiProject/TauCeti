/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cospans and the tight opposite of spans

Cospans in a category correspond to spans in its opposite category. On arbitrary framed
cells this reverses tight composition, so the target double category is the tight opposite
`(SpanDbl Cᵒᵖ)ᵒᵖ` of the span double category over `Cᵒᵖ`.

The prelax double functors `toSpanOpPrelax` and `ofSpanOpPrelax` identify the tight
categories, loose arrows, and all framed cells, yielding strict isomorphisms on loose-arrow
categories (`looseArrowIsoSpanOp`) and globular hom-categories (`looseHomIsoSpanOp`).
Because `CospanDbl C` chooses pushouts in `C` via `Limits.pushout` while `SpanDbl Cᵒᵖ`
chooses pullbacks in `Cᵒᵖ` via `SpanBicat`, loose composition is preserved up to a
canonical globular pushout–pullback isomorphism (`toSpanOpCompIso`, `ofSpanOpCompIso`)
rather than strict equality. Supplying these comparisons upgrades both functors to normal
pseudo double functors `toSpanOp` and `ofSpanOp` that are strictly inverse in `DblCat`,
giving an adjoint equivalence `spanOpEquivalence` in `DblCat` and mutually inverse
pseudofunctors on loose bicategories.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories **26** (2012), no. 26, 729–742, Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)), §§2, 6.
-/

public section

namespace TauCeti.CospanDbl

open CategoryTheory Limits Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory Span
open scoped PseudoDoubleCategoryStruct

universe u v

variable {C : Type u} [Category.{v} C] [Limits.HasPushouts C]

/-! ### Prelax comparison and category isomorphisms -/

/-- The prelax double functor from cospans to the tight opposite of spans over the opposite
category. It sends each underlying object to its opposite, applies `op` to tight arrows
and cell apex maps, and sends loose arrows by `Cospan.toSpanOp`. -/
-- The body computes because the object and loose-arrow maps determine dependent cell boundaries.
@[expose, implicit_reducible]
def toSpanOpPrelax : PrelaxDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  obj a := op ⟨op a.obj⟩
  map f := (InducedCategory.homMk (F := SpanDbl.of) f.hom.op).op
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose S := ⟨S.toSpanOp⟩
  mapCell α := ⟨{
    hom := α.hom.op
    hom_l := Quiver.Hom.unop_inj (by simp)
    hom_r := Quiver.Hom.unop_inj (by simp) }⟩
  mapCell_id _ := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp [TightOp.unop_cast, SpanDbl.cell_cast_hom, Cospan.toSpanOp]
  mapCell_vcomp α β hf hg := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    rfl

/-- The inverse prelax double functor from the tight opposite of spans over the opposite
category to cospans. It recovers each underlying object with `unop`, applies `unop` to tight
arrows and cell apex maps, and sends loose arrows by `Cospan.ofSpanOp`. -/
-- The body computes because the object and loose-arrow maps determine dependent cell boundaries.
@[expose, implicit_reducible]
def ofSpanOpPrelax : PrelaxDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) where
  obj a := ⟨a.unop.of.unop⟩
  map f := InducedCategory.homMk f.unop.hom.unop
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose S := Cospan.ofSpanOp S.unop
  mapCell α := {
    hom := α.unop.hom.unop
    left_hom := by
      simpa only [Cospan.ofSpanOp_left, hom_comp, InducedCategory.homMk_hom,
        ← unop_comp] using congrArg Quiver.Hom.unop α.unop.hom_l
    right_hom := by
      simpa only [Cospan.ofSpanOp_right, hom_comp, InducedCategory.homMk_hom,
        ← unop_comp] using congrArg Quiver.Hom.unop α.unop.hom_r }
  mapCell_id _ := by
    apply cell_ext
    simp [Cospan.ofSpanOp]
  mapCell_vcomp α β hf hg := by
    apply cell_ext
    rfl

@[simp]
theorem toSpanOpPrelax_obj (a : CospanDbl C) :
    toSpanOpPrelax.obj a = op (SpanDbl.mk (op a.obj)) := (rfl)

@[simp]
theorem toSpanOpPrelax_map {a b : CospanDbl C} (f : a ⟶ b) :
    (toSpanOpPrelax.map f).unop.hom = f.hom.op := (rfl)

@[simp]
theorem toSpanOpPrelax_mapLoose {a b : CospanDbl C} (S : Loose a b) :
    (toSpanOpPrelax.mapLoose S).unop = S.toSpanOp := (rfl)

@[simp]
theorem toSpanOpPrelax_mapLoose_looseId (a : CospanDbl C) :
    toSpanOpPrelax.mapLoose (looseId a) = looseId (toSpanOpPrelax.obj a) := (rfl)

@[simp]
theorem toSpanOpPrelax_mapCell {a b c d : CospanDbl C} {S : Loose a b} {T : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell S T f g) :
    (toSpanOpPrelax.mapCell α).unop.hom = α.hom.op := (rfl)

@[simp]
theorem toSpanOpPrelax_mapGlobular_unop_hom {a b : CospanDbl C} {m n : Loose a b}
    (α : Globular m n) : (toSpanOpPrelax.mapGlobular α).unop.hom = α.hom.op := by
  simp [PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom]

@[simp]
theorem ofSpanOpPrelax_obj (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOpPrelax.obj a = CospanDbl.mk a.unop.of.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_map {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (f : a ⟶ b) :
    (ofSpanOpPrelax.map f).hom = f.unop.hom.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_mapLoose {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) :
    ofSpanOpPrelax.mapLoose S = Cospan.ofSpanOp S.unop := (rfl)

theorem ofSpanOpPrelax_mapLoose_looseId (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOpPrelax.mapLoose (looseId a) = looseId (ofSpanOpPrelax.obj a) := (rfl)

@[simp]
theorem ofSpanOpPrelax_mapCell {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    {S : Loose a b} {T : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell S T f g) :
    (ofSpanOpPrelax.mapCell α).hom = α.unop.hom.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_mapGlobular_hom {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} {S T : Loose a b}
    (α : Globular S T) : (ofSpanOpPrelax.mapGlobular α).hom = α.unop.hom.unop := by
  simp [PrelaxDoubleFunctor.mapGlobular_def]

@[simp]
theorem toSpanOpPrelax_mapGlobular_ofSpanOpPrelax_mapGlobular
    {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} {S T : Loose a b} (α : Globular S T) :
    toSpanOpPrelax.mapGlobular (ofSpanOpPrelax.mapGlobular α) = α := by
  apply TightOp.cell_ext
  apply SpanDbl.cell_ext
  simp

@[simp]
theorem ofSpanOpPrelax_mapGlobular_toSpanOpPrelax_mapGlobular
    {a b : CospanDbl C} {m n : Loose a b} (α : Globular m n) :
    ofSpanOpPrelax.mapGlobular (toSpanOpPrelax.mapGlobular α) = α := by
  apply cell_ext
  simp

/-- The cospan-to-span and span-to-cospan constructions are strictly inverse on all
tight and loose arrows and framed cells. -/
@[simp]
theorem toSpanOpPrelax_comp_ofSpanOpPrelax :
    toSpanOpPrelax.comp (ofSpanOpPrelax (C := C)) = PrelaxDoubleFunctor.id (CospanDbl C) := by
  apply PrelaxDoubleFunctor.hext
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · intro a b S
    rfl
  · intro a b c d S T f g α
    rfl

/-- The inverse construction also recovers every framed span in the tight opposite. -/
@[simp]
theorem ofSpanOpPrelax_comp_toSpanOpPrelax :
    ofSpanOpPrelax.comp (toSpanOpPrelax (C := C)) =
      PrelaxDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ := by
  apply PrelaxDoubleFunctor.hext
  · exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  · intro a b S
    rfl
  · intro a b c d S T f g α
    rfl

/-- Cospans and arbitrary framed cospan morphisms form a category isomorphic to the
loose-arrow category of the tight opposite of spans over the opposite base category. -/
noncomputable def looseArrowIsoSpanOp :
    IsoCat (LooseArrow (CospanDbl C))
      (LooseArrow (SpanDbl Cᵒᵖ)ᵒᵖ) where
  functor := toSpanOpPrelax.mapLooseArrow
  inverse := ofSpanOpPrelax.mapLooseArrow
  unit_eq := congrArg PrelaxDoubleFunctor.mapLooseArrow toSpanOpPrelax_comp_ofSpanOpPrelax
  counit_eq := congrArg PrelaxDoubleFunctor.mapLooseArrow ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem looseArrowIsoSpanOp_functor :
    (looseArrowIsoSpanOp (C := C)).functor = toSpanOpPrelax.mapLooseArrow := (rfl)

@[simp]
theorem looseArrowIsoSpanOp_inverse :
    (looseArrowIsoSpanOp (C := C)).inverse = ofSpanOpPrelax.mapLooseArrow := (rfl)

/-- Each globular hom-category `LooseHom a b` in `CospanDbl C` is strictly isomorphic to the
corresponding globular hom-category in `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
noncomputable def looseHomIsoSpanOp (a b : CospanDbl C) :
    IsoCat (LooseHom a b) (LooseHom (toSpanOpPrelax.obj a) (toSpanOpPrelax.obj b)) where
  functor := toSpanOpPrelax.mapHomFunctor a b
  inverse := ofSpanOpPrelax.mapHomFunctor (toSpanOpPrelax.obj a) (toSpanOpPrelax.obj b)
  unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (by
    apply cell_ext
    erw [Functor.comp_map, PrelaxDoubleFunctor.mapHomFunctor_map,
      PrelaxDoubleFunctor.mapHomFunctor_map, ofSpanOpPrelax_mapGlobular_hom,
      toSpanOpPrelax_mapGlobular_unop_hom]
    rfl))
  counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    erw [Functor.comp_map, PrelaxDoubleFunctor.mapHomFunctor_map,
      PrelaxDoubleFunctor.mapHomFunctor_map, toSpanOpPrelax_mapGlobular_unop_hom,
      ofSpanOpPrelax_mapGlobular_hom]
    rfl))

@[simp]
theorem looseHomIsoSpanOp_functor (a b : CospanDbl C) :
    (looseHomIsoSpanOp a b).functor = toSpanOpPrelax.mapHomFunctor a b := (rfl)

@[simp]
theorem looseHomIsoSpanOp_inverse (a b : CospanDbl C) :
    (looseHomIsoSpanOp a b).inverse =
      ofSpanOpPrelax.mapHomFunctor (toSpanOpPrelax.obj a) (toSpanOpPrelax.obj b) := (rfl)

/-! ### Canonical composition comparison and normal pseudo double functors -/

private noncomputable def toSpanOpCompHom {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    Globular (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n)
      (toSpanOpPrelax.mapLoose (m ⊙ n)) :=
  TightOp.Cell.op
    { hom := SpanBicat.compLiftApex
        (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        (S₁ := m.toSpanOp) (S₂ := n.toSpanOp)
        (pushout.inl m.right n.left).op (pushout.inr m.right n.left).op
        (by
          refine Quiver.Hom.unop_inj ?_
          simp only [Cospan.toSpanOp, unop_comp, Quiver.Hom.unop_op]
          exact pushout.condition)
      hom_l := by
        dsimp [toSpanOpPrelax, looseComp]
        simp only [SpanBicat.comp_l, ← Category.assoc, SpanBicat.compLiftApex_πₗ]
        simp only [Cospan.toSpanOp, ← op_comp, Cospan.comp_left]
        erw [Category.comp_id]
      hom_r := by
        dsimp [toSpanOpPrelax, looseComp]
        simp only [SpanBicat.comp_r, ← Category.assoc, SpanBicat.compLiftApex_πᵣ]
        simp only [Cospan.toSpanOp, ← op_comp, Cospan.comp_right]
        erw [Category.comp_id] }

private noncomputable def toSpanOpCompInv {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    Globular (toSpanOpPrelax.mapLoose (m ⊙ n))
      (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n) :=
  TightOp.Cell.op
    { hom := (pushout.desc
        (SpanBicat.πₗ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
          (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp).unop
        (SpanBicat.πᵣ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
          (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp).unop
        (by
          have h := congrArg Quiver.Hom.unop
            (SpanBicat.comp_comm (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
              (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp)
          simpa [Cospan.toSpanOp] using h)).op
      hom_l := by
        refine Quiver.Hom.unop_inj ?_
        dsimp [toSpanOpPrelax, looseComp]
        simp only [unop_comp, Quiver.Hom.unop_op, Category.assoc, pushout.inl_desc,
          Cospan.toSpanOp, Cospan.comp_left, SpanBicat.comp_l]
        erw [Category.id_comp]
      hom_r := by
        refine Quiver.Hom.unop_inj ?_
        dsimp [toSpanOpPrelax, looseComp]
        simp only [unop_comp, Quiver.Hom.unop_op, Category.assoc, pushout.inr_desc,
          Cospan.toSpanOp, Cospan.comp_right, SpanBicat.comp_r]
        erw [Category.id_comp] }

/-- Canonical globular isomorphism comparing the pullback composite of opposite spans with the
opposite of the pushout composite of cospans. -/
noncomputable def toSpanOpCompIso {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    GlobularIso (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n)
      (toSpanOpPrelax.mapLoose (m ⊙ n)) where
  hom := toSpanOpCompHom m n
  inv := toSpanOpCompInv m n
  hom_inv_id := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    apply SpanBicat.comp_hom_ext_apex
      (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
    · dsimp only [toSpanOpPrelax, looseComp, toSpanOpCompHom, toSpanOpCompInv]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
        Category.assoc, Category.id_comp]
      rw [SpanBicat.compLiftApex_πₗ _ _ _, ← op_comp, pushout.inl_desc, Quiver.Hom.op_unop]
    · dsimp only [toSpanOpPrelax, looseComp, toSpanOpCompHom, toSpanOpCompInv]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
        Category.assoc, Category.id_comp]
      rw [SpanBicat.compLiftApex_πᵣ _ _ _, ← op_comp, pushout.inr_desc, Quiver.Hom.op_unop]
  inv_hom_id := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    refine Quiver.Hom.unop_inj ?_
    apply pushout.hom_ext
    · dsimp only [toSpanOpPrelax, looseComp, toSpanOpCompHom, toSpanOpCompInv]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
        unop_comp, unop_id]
      rw [← Category.assoc, Quiver.Hom.unop_op, pushout.inl_desc, ← unop_comp,
        SpanBicat.compLiftApex_πₗ _ _ _, Quiver.Hom.unop_op]
      exact (Category.comp_id _).symm
    · dsimp only [toSpanOpPrelax, looseComp, toSpanOpCompHom, toSpanOpCompInv]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
        unop_comp, unop_id]
      rw [← Category.assoc, Quiver.Hom.unop_op, pushout.inr_desc, ← unop_comp,
        SpanBicat.compLiftApex_πᵣ _ _ _, Quiver.Hom.unop_op]
      exact (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem toSpanOpCompIso_hom_unop_hom_πₗ {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    (toSpanOpCompIso m n).hom.unop.hom ≫
        SpanBicat.πₗ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
          (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp =
      (pushout.inl m.right n.left).op := by
  dsimp only [toSpanOpCompIso, toSpanOpCompHom]
  exact SpanBicat.compLiftApex_πₗ _ _ _

@[reassoc (attr := simp)]
theorem toSpanOpCompIso_hom_unop_hom_πᵣ {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    (toSpanOpCompIso m n).hom.unop.hom ≫
        SpanBicat.πᵣ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
          (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp =
      (pushout.inr m.right n.left).op := by
  dsimp only [toSpanOpCompIso, toSpanOpCompHom]
  exact SpanBicat.compLiftApex_πᵣ _ _ _

@[reassoc (attr := simp)]
theorem toSpanOpCompIso_inv_unop_hom_inl_op {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    (toSpanOpCompIso m n).inv.unop.hom ≫ (pushout.inl m.right n.left).op =
      SpanBicat.πₗ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
        (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp :=
  Quiver.Hom.unop_inj (by dsimp only [toSpanOpCompIso, toSpanOpCompInv]; simp)

@[reassoc (attr := simp)]
theorem toSpanOpCompIso_inv_unop_hom_inr_op {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    (toSpanOpCompIso m n).inv.unop.hom ≫ (pushout.inr m.right n.left).op =
      SpanBicat.πᵣ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
        (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp :=
  Quiver.Hom.unop_inj (by dsimp only [toSpanOpCompIso, toSpanOpCompInv]; simp)

@[reassoc (attr := simp)]
theorem inl_toSpanOpCompIso_inv_unop_hom_unop {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    pushout.inl m.right n.left ≫ (toSpanOpCompIso m n).inv.unop.hom.unop =
      (SpanBicat.πₗ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
        (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp).unop := by
  dsimp only [toSpanOpCompIso, toSpanOpCompInv]
  simp

@[reassoc (attr := simp)]
theorem inr_toSpanOpCompIso_inv_unop_hom_unop {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    pushout.inr m.right n.left ≫ (toSpanOpCompIso m n).inv.unop.hom.unop =
      (SpanBicat.πᵣ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩)
        (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp).unop := by
  dsimp only [toSpanOpCompIso, toSpanOpCompInv]
  simp

/-- The normal pseudo double functor from `CospanDbl C` to `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
-- Exposed so `obj` and `mapLoose` compute in dependent `mapUnit` and `mapComp` lemma types.
@[expose]
noncomputable def toSpanOp : PseudoDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  toPrelaxDoubleFunctor := toSpanOpPrelax
  mapUnit a := CellIso.refl (looseId (toSpanOpPrelax.obj a))
  mapComp m n := toSpanOpCompIso m n
  mapUnit_naturality f := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    simp
  mapComp_naturality {a b c a' b' c'} {m m' n n'} {f g h} α β := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    apply SpanBicat.comp_hom_ext_apex
      (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
    · dsimp only [toSpanOpPrelax, looseComp]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_hcomp,
        Category.assoc, SpanDbl.hcomp_hom_πₗ, toSpanOpCompIso_hom_unop_hom_πₗ]
      refine Quiver.Hom.unop_inj ?_
      simp [hcomp_hom]
    · dsimp only [toSpanOpPrelax, looseComp]
      simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_hcomp,
        Category.assoc, SpanDbl.hcomp_hom_πᵣ, toSpanOpCompIso_hom_unop_hom_πᵣ]
      refine Quiver.Hom.unop_inj ?_
      simp [hcomp_hom]
  mapComp_assoc {a b c d} m n p := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    apply SpanBicat.comp_hom_ext_apex
      (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
    · apply SpanBicat.comp_hom_ext_apex
        (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
      · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
          TightOp.unop_globular_whiskerLeft, TightOp.unop_associator, SpanDbl.globular_comp_hom,
          SpanDbl.associatorInv_hom, toSpanOpPrelax_mapGlobular_unop_hom]
        dsimp only [toSpanOpPrelax, looseComp]
        simp only [Category.assoc, SpanDbl.globular_whiskerRight_hom_πₗ,
          toSpanOpCompIso_hom_unop_hom_πₗ, SpanBicat.associator_inv_hom_πₗ_πₗ,
          SpanDbl.globular_whiskerLeft_hom_πₗ]
        refine Quiver.Hom.unop_inj ?_
        simp [associator_hom, looseComp]
      · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
          TightOp.unop_globular_whiskerLeft, TightOp.unop_associator, SpanDbl.globular_comp_hom,
          SpanDbl.associatorInv_hom, toSpanOpPrelax_mapGlobular_unop_hom]
        dsimp only [toSpanOpPrelax, looseComp]
        simp only [Category.assoc, SpanDbl.globular_whiskerRight_hom_πₗ,
          toSpanOpCompIso_hom_unop_hom_πᵣ, SpanBicat.associator_inv_hom_πₗ_πᵣ]
        refine Quiver.Hom.unop_inj ?_
        simp [associator_hom, looseComp]
    · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
        TightOp.unop_globular_whiskerLeft, TightOp.unop_associator, SpanDbl.globular_comp_hom,
        SpanDbl.associatorInv_hom, toSpanOpPrelax_mapGlobular_unop_hom]
      dsimp only [toSpanOpPrelax, looseComp]
      simp only [Category.assoc, SpanDbl.globular_whiskerRight_hom_πᵣ,
        toSpanOpCompIso_hom_unop_hom_πᵣ, SpanBicat.associator_inv_hom_πᵣ]
      refine Quiver.Hom.unop_inj ?_
      simp [associator_hom, looseComp]
  mapUnit_left {a b} m := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    apply SpanBicat.comp_hom_ext_apex
      (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
    · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
        TightOp.unop_leftUnitor, SpanDbl.globular_comp_hom, SpanDbl.leftUnitorInv_hom,
        toSpanOpPrelax_mapGlobular_unop_hom]
      dsimp only [toSpanOpPrelax, looseComp, looseId]
      simp only [Category.assoc, SpanDbl.globular_whiskerRight_hom_πₗ, CellIso.refl_hom,
        TightOp.unop_cellId, SpanDbl.cellId_hom]
      erw [Category.comp_id, toSpanOpCompIso_hom_unop_hom_πₗ, SpanBicat.leftUnitor_inv_hom_πₗ
        (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) m.toSpanOp]
      refine Quiver.Hom.unop_inj ?_
      simp [Cospan.toSpanOp, looseId]
    · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerRight,
        TightOp.unop_leftUnitor, SpanDbl.globular_comp_hom, SpanDbl.leftUnitorInv_hom,
        toSpanOpPrelax_mapGlobular_unop_hom]
      dsimp only [toSpanOpPrelax, looseComp, looseId]
      simp only [Category.assoc, SpanDbl.globular_whiskerRight_hom_πᵣ,
        toSpanOpCompIso_hom_unop_hom_πᵣ]
      erw [SpanBicat.leftUnitor_inv_hom_πᵣ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨op b.obj⟩) m.toSpanOp]
      refine Quiver.Hom.unop_inj ?_
      simp [looseId]
      rfl
  mapUnit_right {a b} m := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    apply SpanBicat.comp_hom_ext_apex
      (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
    · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerLeft,
        TightOp.unop_rightUnitor, SpanDbl.globular_comp_hom, SpanDbl.rightUnitorInv_hom,
        toSpanOpPrelax_mapGlobular_unop_hom]
      dsimp only [toSpanOpPrelax, looseComp, looseId]
      simp only [Category.assoc, SpanDbl.globular_whiskerLeft_hom_πₗ,
        toSpanOpCompIso_hom_unop_hom_πₗ]
      erw [SpanBicat.rightUnitor_inv_hom_πₗ (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨op b.obj⟩) m.toSpanOp]
      refine Quiver.Hom.unop_inj ?_
      simp [looseId]
      rfl
    · simp only [TightOp.unop_globular_comp, TightOp.unop_globular_whiskerLeft,
        TightOp.unop_rightUnitor, SpanDbl.globular_comp_hom, SpanDbl.rightUnitorInv_hom,
        toSpanOpPrelax_mapGlobular_unop_hom]
      dsimp only [toSpanOpPrelax, looseComp, looseId]
      simp only [Category.assoc, SpanDbl.globular_whiskerLeft_hom_πᵣ, CellIso.refl_hom,
        TightOp.unop_cellId, SpanDbl.cellId_hom]
      erw [Category.comp_id, toSpanOpCompIso_hom_unop_hom_πᵣ, SpanBicat.rightUnitor_inv_hom_πᵣ
        (X := (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨op b.obj⟩) m.toSpanOp]
      refine Quiver.Hom.unop_inj ?_
      simp [Cospan.toSpanOp, looseId]

@[simp]
theorem toSpanOp_toPrelaxDoubleFunctor :
    (toSpanOp (C := C)).toPrelaxDoubleFunctor = toSpanOpPrelax := (rfl)

@[simp]
theorem toSpanOp_mapUnit (a : CospanDbl C) :
    toSpanOp.mapUnit a = CellIso.refl (looseId (toSpanOpPrelax.obj a)) := (rfl)

@[simp]
theorem toSpanOp_mapComp {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    toSpanOp.mapComp m n = toSpanOpCompIso m n := (rfl)

/-- Canonical globular isomorphism comparing the pushout composite of cospans with the
cospan associated to the pullback composite of opposite spans. -/
noncomputable def ofSpanOpCompIso {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) (T : Loose b c) :
    GlobularIso (ofSpanOpPrelax.mapLoose S ⊙ ofSpanOpPrelax.mapLoose T)
      (ofSpanOpPrelax.mapLoose (S ⊙ T)) where
  hom := ofSpanOpPrelax.mapGlobular
    (toSpanOpCompIso (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)).inv
  inv := ofSpanOpPrelax.mapGlobular
    (toSpanOpCompIso (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)).hom
  hom_inv_id := by
    rw [← Globular.comp_def, ← PrelaxDoubleFunctor.mapGlobular_comp, Globular.comp_def,
      (toSpanOpCompIso _ _).inv_hom_id, PrelaxDoubleFunctor.mapGlobular_cellId]
    rfl
  inv_hom_id := by
    rw [← Globular.comp_def, ← PrelaxDoubleFunctor.mapGlobular_comp, Globular.comp_def,
      (toSpanOpCompIso _ _).hom_inv_id, PrelaxDoubleFunctor.mapGlobular_cellId]
    rfl

@[reassoc (attr := simp)]
theorem inl_ofSpanOpCompIso_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    pushout.inl (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left ≫
        (ofSpanOpCompIso S T).hom.hom =
      (SpanBicat.πₗ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
        (Z := ⟨c.unop.of⟩) S.unop T.unop).unop := by
  dsimp only [ofSpanOpCompIso]
  rw [ofSpanOpPrelax_mapGlobular_hom]
  exact inl_toSpanOpCompIso_inv_unop_hom_unop
    (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)

@[reassoc (attr := simp)]
theorem inr_ofSpanOpCompIso_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    pushout.inr (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left ≫
        (ofSpanOpCompIso S T).hom.hom =
      (SpanBicat.πᵣ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
        (Z := ⟨c.unop.of⟩) S.unop T.unop).unop := by
  dsimp only [ofSpanOpCompIso]
  rw [ofSpanOpPrelax_mapGlobular_hom]
  exact inr_toSpanOpCompIso_inv_unop_hom_unop
    (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)

@[reassoc (attr := simp)]
theorem ofSpanOpCompIso_hom_hom_op_inl_op {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    (ofSpanOpCompIso S T).hom.hom.op ≫
        (pushout.inl (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left).op =
      SpanBicat.πₗ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
        (Z := ⟨c.unop.of⟩) S.unop T.unop := by
  rw [← op_comp, inl_ofSpanOpCompIso_hom_hom]
  rfl

@[reassoc (attr := simp)]
theorem ofSpanOpCompIso_hom_hom_op_inr_op {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    (ofSpanOpCompIso S T).hom.hom.op ≫
        (pushout.inr (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left).op =
      SpanBicat.πᵣ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
        (Z := ⟨c.unop.of⟩) S.unop T.unop := by
  rw [← op_comp, inr_ofSpanOpCompIso_hom_hom]
  rfl

@[reassoc (attr := simp)]
theorem ofSpanOpCompIso_inv_hom_op_πₗ {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    (ofSpanOpCompIso S T).inv.hom.op ≫
        SpanBicat.πₗ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
          (Z := ⟨c.unop.of⟩) S.unop T.unop =
      (pushout.inl (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left).op := by
  dsimp only [ofSpanOpCompIso]
  rw [ofSpanOpPrelax_mapGlobular_hom, Quiver.Hom.op_unop]
  exact toSpanOpCompIso_hom_unop_hom_πₗ (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)

@[reassoc (attr := simp)]
theorem ofSpanOpCompIso_inv_hom_op_πᵣ {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    (ofSpanOpCompIso S T).inv.hom.op ≫
        SpanBicat.πᵣ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (Y := ⟨b.unop.of⟩)
          (Z := ⟨c.unop.of⟩) S.unop T.unop =
      (pushout.inr (Cospan.ofSpanOp S.unop).right (Cospan.ofSpanOp T.unop).left).op := by
  dsimp only [ofSpanOpCompIso]
  rw [ofSpanOpPrelax_mapGlobular_hom, Quiver.Hom.op_unop]
  exact toSpanOpCompIso_hom_unop_hom_πᵣ (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)

/-- The inverse normal pseudo double functor from `(SpanDbl Cᵒᵖ)ᵒᵖ` to `CospanDbl C`. -/
-- Exposed so `obj` and `mapLoose` compute in dependent `mapUnit` and `mapComp` lemma types.
@[expose]
noncomputable def ofSpanOp : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) where
  toPrelaxDoubleFunctor := ofSpanOpPrelax
  mapUnit a := CellIso.refl (looseId (ofSpanOpPrelax.obj a))
  mapComp S T := ofSpanOpCompIso S T
  mapUnit_naturality f := by
    apply cell_ext
    simp
  mapComp_naturality {a b c a' b' c'} {S S' T T'} {f g h} α β := by
    apply cell_ext
    apply pushout.hom_ext
    · simp only [vcomp_hom, hcomp_hom, ofSpanOpPrelax_mapCell, pushout.inl_desc_assoc,
        Category.assoc]
      dsimp only [ofSpanOpPrelax]
      simp only [inl_ofSpanOpCompIso_hom_hom_assoc, inl_ofSpanOpCompIso_hom_hom]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, TightOp.unop_hcomp]
      exact (SpanDbl.hcomp_hom_πₗ α.unop β.unop).symm
    · simp only [vcomp_hom, hcomp_hom, ofSpanOpPrelax_mapCell, pushout.inr_desc_assoc,
        Category.assoc]
      dsimp only [ofSpanOpPrelax]
      simp only [inr_ofSpanOpCompIso_hom_hom_assoc, inr_ofSpanOpCompIso_hom_hom]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, TightOp.unop_hcomp]
      exact (SpanDbl.hcomp_hom_πᵣ α.unop β.unop).symm
  mapComp_assoc {a b c d} S T U := by
    apply cell_ext
    apply pushout.hom_ext
    · apply pushout.hom_ext
      · simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def,
          vcomp_hom, hcomp_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_associator,
          SpanDbl.associatorInv_hom, Category.assoc, pushout.inl_desc_assoc, Category.id_comp,
          associator_hom]
        dsimp only [ofSpanOpPrelax]
        simp only [inl_ofSpanOpCompIso_hom_hom_assoc]
        refine Quiver.Hom.op_inj ?_
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc,
          ofSpanOpCompIso_hom_hom_op_inl_op]
        erw [← SpanBicat.associator_inv_hom_πₗ_πₗ (W := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
          (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩) S.unop T.unop U.unop]
        rfl
      · simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def,
          vcomp_hom, hcomp_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_associator,
          SpanDbl.associatorInv_hom, Category.assoc, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
          associator_hom]
        dsimp only [ofSpanOpPrelax]
        simp only [inl_ofSpanOpCompIso_hom_hom_assoc, inr_ofSpanOpCompIso_hom_hom_assoc]
        refine Quiver.Hom.op_inj ?_
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc,
          ofSpanOpCompIso_hom_hom_op_inr_op_assoc]
        erw [← SpanBicat.associator_inv_hom_πₗ_πᵣ (W := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
          (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩) S.unop T.unop U.unop]
        rfl
    · simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def,
        vcomp_hom, hcomp_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_associator,
        SpanDbl.associatorInv_hom, Category.assoc, pushout.inr_desc_assoc, Category.id_comp,
        associator_hom]
      dsimp only [ofSpanOpPrelax]
      simp only [inr_ofSpanOpCompIso_hom_hom_assoc]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, ofSpanOpCompIso_hom_hom_op_inr_op]
      erw [← SpanBicat.associator_inv_hom_πᵣ (W := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩) S.unop T.unop U.unop]
      rfl
  mapUnit_left {a b} S := by
    apply cell_ext
    apply pushout.hom_ext
    · simp only [Globular.comp_def, Globular.whiskerRight_def, vcomp_hom, hcomp_hom,
        CellIso.refl_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_leftUnitor,
        SpanDbl.leftUnitorInv_hom, pushout.inl_desc_assoc, pushout.inl_desc, Category.id_comp,
        leftUnitor_hom]
      dsimp only [ofSpanOpPrelax]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, ofSpanOpCompIso_hom_hom_op_inl_op]
      erw [SpanBicat.leftUnitor_inv_hom_πₗ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨b.unop.of⟩) S.unop]
      rfl
    · simp only [Globular.comp_def, Globular.whiskerRight_def, vcomp_hom, hcomp_hom,
        CellIso.refl_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_leftUnitor,
        SpanDbl.leftUnitorInv_hom, pushout.inr_desc_assoc, pushout.inr_desc, Category.id_comp,
        leftUnitor_hom]
      dsimp only [ofSpanOpPrelax]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, ofSpanOpCompIso_hom_hom_op_inr_op,
        op_id]
      erw [← SpanBicat.leftUnitor_inv_hom_πᵣ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨b.unop.of⟩) S.unop]
      rfl
  mapUnit_right {a b} S := by
    apply cell_ext
    apply pushout.hom_ext
    · simp only [Globular.comp_def, Globular.whiskerLeft_def, vcomp_hom, hcomp_hom,
        CellIso.refl_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_rightUnitor,
        SpanDbl.rightUnitorInv_hom, pushout.inl_desc_assoc, pushout.inl_desc, Category.id_comp,
        rightUnitor_hom]
      dsimp only [ofSpanOpPrelax]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, ofSpanOpCompIso_hom_hom_op_inl_op,
        op_id]
      erw [← SpanBicat.rightUnitor_inv_hom_πₗ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨b.unop.of⟩) S.unop]
      rfl
    · simp only [Globular.comp_def, Globular.whiskerLeft_def, vcomp_hom, hcomp_hom,
        CellIso.refl_hom, cellId_hom, ofSpanOpPrelax_mapGlobular_hom, TightOp.unop_rightUnitor,
        SpanDbl.rightUnitorInv_hom, pushout.inr_desc_assoc, pushout.inr_desc, Category.id_comp,
        rightUnitor_hom]
      dsimp only [ofSpanOpPrelax]
      refine Quiver.Hom.op_inj ?_
      simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, ofSpanOpCompIso_hom_hom_op_inr_op]
      erw [SpanBicat.rightUnitor_inv_hom_πᵣ (X := (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
        (Y := ⟨b.unop.of⟩) S.unop]
      rfl

@[simp]
theorem ofSpanOp_toPrelaxDoubleFunctor :
    (ofSpanOp (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

@[simp]
theorem ofSpanOp_mapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOp.mapUnit a = CellIso.refl (looseId (ofSpanOpPrelax.obj a)) := (rfl)

@[simp]
theorem ofSpanOp_mapComp {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) (T : Loose b c) :
    ofSpanOp.mapComp S T = ofSpanOpCompIso S T := (rfl)

/-! ### Strict inverse equations, equivalence in `DblCat`, and loose bicategories -/

/-- `toSpanOp` followed by `ofSpanOp` is strictly equal to the identity pseudo double
functor on `CospanDbl C`. -/
@[simp]
theorem toSpanOp_comp_ofSpanOp :
    toSpanOp.comp (ofSpanOp (C := C)) = PseudoDoubleFunctor.id (CospanDbl C) := by
  refine PseudoDoubleFunctor.hext toSpanOpPrelax_comp_ofSpanOpPrelax ?_ ?_
  · intro a
    refine heq_of_eq (CellIso.ext_hom ?_)
    apply cell_ext
    rw [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom, vcomp_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom]
    have h₁ : (ofSpanOp.mapUnit (toSpanOp.obj a)).hom.hom =
        𝟙 (looseId (ofSpanOp.obj (toSpanOp.obj a))).apex := by
      simp
      rfl
    have h₂ : (ofSpanOp.mapGlobular (toSpanOp.mapUnit a).hom).hom =
        𝟙 (ofSpanOp.mapLoose (looseId (toSpanOp.obj a))).apex := by
      erw [ofSpanOpPrelax_mapGlobular_hom]
      simp
      rfl
    exact (congrArg₂ (· ≫ ·) h₁ h₂).trans ((Category.id_comp _).trans (by simp; rfl))
  · intro a b c m n
    refine heq_of_eq (CellIso.ext_hom ?_)
    apply cell_ext
    rw [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom, vcomp_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom]
    have h₁ : (ofSpanOp.mapComp (toSpanOp.mapLoose m) (toSpanOp.mapLoose n)).hom.hom =
        (toSpanOpCompIso m n).inv.unop.hom.unop :=
      ofSpanOpPrelax_mapGlobular_hom (toSpanOpCompIso m n).inv
    have h₂ : (ofSpanOp.mapGlobular (toSpanOp.mapComp m n).hom).hom =
        (toSpanOpCompIso m n).hom.unop.hom.unop :=
      ofSpanOpPrelax_mapGlobular_hom (toSpanOpCompIso m n).hom
    have h₃ := congrArg (fun x => x.unop.hom.unop) (toSpanOpCompIso m n).inv_hom_id
    simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
      unop_comp, unop_id] at h₃
    exact (congrArg₂ (· ≫ ·) h₁ h₂).trans (h₃.trans (by simp; rfl))

/-- `ofSpanOp` followed by `toSpanOp` is strictly equal to the identity pseudo double
functor on `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_comp_toSpanOp :
    ofSpanOp.comp (toSpanOp (C := C)) = PseudoDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ := by
  refine PseudoDoubleFunctor.hext ofSpanOpPrelax_comp_toSpanOpPrelax ?_ ?_
  · intro a
    refine heq_of_eq (CellIso.ext_hom ?_)
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    rw [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom, TightOp.unop_vcomp,
      SpanDbl.vcomp_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
    have h₁ : (toSpanOp.mapGlobular (ofSpanOp.mapUnit a).hom).unop.hom =
        𝟙 (toSpanOp.mapLoose (ofSpanOp.mapLoose (looseId a))).unop.apex := by
      erw [toSpanOpPrelax_mapGlobular_unop_hom]
      simp
      rfl
    have h₂ : (toSpanOp.mapUnit (ofSpanOp.obj a)).hom.unop.hom =
        𝟙 (toSpanOp.mapLoose (looseId (ofSpanOp.obj a))).unop.apex := by
      simp
      rfl
    exact (congrArg₂ (· ≫ ·) h₁ h₂).trans ((Category.id_comp _).trans (by simp; rfl))
  · intro a b c S T
    refine heq_of_eq (CellIso.ext_hom ?_)
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    rw [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom, TightOp.unop_vcomp,
      SpanDbl.vcomp_hom, PrelaxDoubleFunctor.mapGlobularIso_hom]
    have h₁ : (toSpanOp.mapGlobular (ofSpanOp.mapComp S T).hom).unop.hom =
        (toSpanOpCompIso (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)).inv.unop.hom := by
      erw [toSpanOpPrelax_mapGlobular_unop_hom]
      exact (congrArg Quiver.Hom.op (ofSpanOpPrelax_mapGlobular_hom _)).trans (Quiver.Hom.op_unop _)
    have h₂ : (toSpanOp.mapComp (ofSpanOp.mapLoose S) (ofSpanOp.mapLoose T)).hom.unop.hom =
        (toSpanOpCompIso (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)).hom.unop.hom :=
      rfl
    have h₃ := congrArg (fun x => x.unop.hom)
      (toSpanOpCompIso (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)).hom_inv_id
    simp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId,
      SpanDbl.cellId_hom] at h₃
    exact (congrArg₂ (· ≫ ·) h₁ h₂).trans (h₃.trans (by simp; rfl))

/-- The strict isomorphism between `CospanDbl C` and `(SpanDbl Cᵒᵖ)ᵒᵖ` induces an adjoint
equivalence in `DblCat` with equality unit and counit. -/
-- Exposed so `hom` and `inv` compute in the types of the unit and counit equations.
@[expose]
noncomputable def spanOpEquivalence :
    Bicategory.Equivalence (DblCat.of (CospanDbl C)) (DblCat.of (SpanDbl Cᵒᵖ)ᵒᵖ) where
  hom := toSpanOp
  inv := ofSpanOp
  unit := eqToIso (toSpanOp_comp_ofSpanOp (C := C)).symm
  counit := eqToIso (ofSpanOp_comp_toSpanOp (C := C))
  left_triangle := by
    ext
    simp [Bicategory.leftZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]

@[simp]
theorem spanOpEquivalence_hom :
    (spanOpEquivalence (C := C)).hom = toSpanOp := (rfl)

@[simp]
theorem spanOpEquivalence_inv :
    (spanOpEquivalence (C := C)).inv = ofSpanOp := (rfl)

@[simp]
theorem spanOpEquivalence_unit :
    (spanOpEquivalence (C := C)).unit = eqToIso (toSpanOp_comp_ofSpanOp (C := C)).symm := (rfl)

@[simp]
theorem spanOpEquivalence_counit :
    (spanOpEquivalence (C := C)).counit = eqToIso (ofSpanOp_comp_toSpanOp (C := C)) := (rfl)

/-- On loose bicategories, `toSpanOp` and `ofSpanOp` induce strictly inverse pseudofunctors
from `LooseBicat (CospanDbl C)` to `LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem toSpanOp_toPseudofunctor_comp_ofSpanOp :
    toSpanOp.toPseudofunctor.comp (ofSpanOp (C := C)).toPseudofunctor =
      Pseudofunctor.id (LooseBicat (CospanDbl C)) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, toSpanOp_comp_ofSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

/-- The reverse composite of induced pseudofunctors on loose bicategories is also the
identity pseudofunctor. -/
@[simp]
theorem ofSpanOp_toPseudofunctor_comp_toSpanOp :
    ofSpanOp.toPseudofunctor.comp (toSpanOp (C := C)).toPseudofunctor =
      Pseudofunctor.id (LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, ofSpanOp_comp_toSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

end TauCeti.CospanDbl
