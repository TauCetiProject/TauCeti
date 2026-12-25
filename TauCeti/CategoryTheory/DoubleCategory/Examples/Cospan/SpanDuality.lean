/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cospans and the tight opposite of spans

Cospans in a category `C` with pushouts correspond to spans in `Cᵒᵖ`. On arbitrary framed cells
this reverses tight composition, so the target double category is the tight opposite
`(SpanDbl Cᵒᵖ)ᵒᵖ` of the span double category.

This file upgrades the mutually inverse prelax double functors `toSpanOpPrelax` and
`ofSpanOpPrelax` to strictly mutually inverse normal pseudo double functors `toSpanOp` and
`ofSpanOp` (`toSpanOp_comp_ofSpanOp`, `ofSpanOp_comp_toSpanOp`), giving an isomorphism and strict
adjoint equivalence `spanOpEquivalence` in `DblCat`:

* Loose identities are preserved strictly (`mapUnit = CellIso.refl _`).
* Loose composition compares `Limits.pushout` in `C` with the pullback in `SpanBicat Cᵒᵖ ⊤ ⊤`
  exclusively through the proxy API (`SpanBicat.πₗ`, `SpanBicat.πᵣ`, `SpanBicat.compLiftApex`),
  independently of how pushouts and pullbacks are chosen.
* Compatibility is recorded with `looseArrowIsoSpanOp`, with the induced pseudofunctors
  `toPseudofunctor` on loose bicategories, and with the hom-category functors `looseHomToSpanOp`
  and `looseHomOfSpanOp`.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories **26** (2012), no. 26, 729–742, Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §§2, 6.
-/

public section

namespace TauCeti.CospanDbl

open CategoryTheory Opposite Limits CategoryTheory.Span PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

universe u v

variable {C : Type u} [Category.{v} C] [Limits.HasPushouts C]

/-! ### Prelax duality and loose-arrow isomorphism -/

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
theorem toSpanOpPrelax_mapCell {a b c d : CospanDbl C} {S : Loose a b} {T : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell S T f g) :
    (toSpanOpPrelax.mapCell α).unop.hom = α.hom.op := (rfl)

@[simp]
theorem ofSpanOpPrelax_obj (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOpPrelax.obj a = CospanDbl.mk a.unop.of.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_map {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (f : a ⟶ b) :
    (ofSpanOpPrelax.map f).hom = f.unop.hom.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_mapLoose {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) :
    ofSpanOpPrelax.mapLoose S = Cospan.ofSpanOp S.unop := (rfl)

@[simp]
theorem ofSpanOpPrelax_mapCell {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    {S : Loose a b} {T : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : PseudoDoubleCategoryStruct.Cell S T f g) :
    (ofSpanOpPrelax.mapCell α).hom = α.unop.hom.unop := (rfl)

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

/-! ### Pseudo double functor upgrade: `toSpanOp` and `ofSpanOp` -/

private theorem toSpanOp_compLiftApex_assoc {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    let lift {x y z : CospanDbl C} (S : Loose x y) (T : Loose y z) :=
      SpanBicat.compLiftApex (X := ⟨op x.obj⟩) (Y := ⟨op y.obj⟩) (Z := ⟨op z.obj⟩)
        (S₁ := S.toSpanOp) (S₂ := T.toSpanOp)
        (pushout.inl S.right T.left).op (pushout.inr S.right T.left).op
        (by simp only [Cospan.toSpanOp_r, Cospan.toSpanOp_l, ← op_comp, pushout.condition])
    (associator m n p).hom.op ≫ lift (m ⊙ n) p ≫
        (FramedHom.hcomp ({
          hom := lift m n
          hom_l := Quiver.Hom.unop_inj (by
            have hl := congrArg Quiver.Hom.unop
              (SpanBicat.comp_l (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                m.toSpanOp n.toSpanOp)
            change (lift m n ≫ (m.toSpanOp ≫ n.toSpanOp :
                (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l).unop =
              (𝟙 (op a.obj)).unop ≫ (m ⊙ n).toSpanOp.l.unop
            rw [unop_comp, unop_id, Category.id_comp, hl, unop_comp, Category.assoc]
            simp only [lift, ← unop_comp, SpanBicat.compLiftApex_πₗ, Quiver.Hom.unop_op,
              Cospan.toSpanOp_l, looseComp_left])
          hom_r := Quiver.Hom.unop_inj (by
            have hr := congrArg Quiver.Hom.unop
              (SpanBicat.comp_r (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                m.toSpanOp n.toSpanOp)
            change (lift m n ≫ (m.toSpanOp ≫ n.toSpanOp :
                (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).r).unop =
              (𝟙 (op c.obj)).unop ≫ (m ⊙ n).toSpanOp.r.unop
            rw [unop_comp, unop_id, Category.id_comp, hr, unop_comp, Category.assoc]
            simp only [lift, ← unop_comp, SpanBicat.compLiftApex_πᵣ, Quiver.Hom.unop_op,
              Cospan.toSpanOp_r, looseComp_right]) } :
          FramedHom (m ⊙ n).toSpanOp
            (m.toSpanOp ≫ n.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩)
            (𝟙 (op a.obj)) (𝟙 (op c.obj))) (FramedHom.id p.toSpanOp)).hom =
      lift m (n ⊙ p) ≫
        (FramedHom.hcomp (FramedHom.id m.toSpanOp) ({
          hom := lift n p
          hom_l := Quiver.Hom.unop_inj (by
            have hl := congrArg Quiver.Hom.unop
              (SpanBicat.comp_l (X := ⟨op b.obj⟩) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
                n.toSpanOp p.toSpanOp)
            change (lift n p ≫ (n.toSpanOp ≫ p.toSpanOp :
                (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩).l).unop =
              (𝟙 (op b.obj)).unop ≫ (n ⊙ p).toSpanOp.l.unop
            rw [unop_comp, unop_id, Category.id_comp, hl, unop_comp, Category.assoc]
            simp only [lift, ← unop_comp, SpanBicat.compLiftApex_πₗ, Quiver.Hom.unop_op,
              Cospan.toSpanOp_l, looseComp_left])
          hom_r := Quiver.Hom.unop_inj (by
            have hr := congrArg Quiver.Hom.unop
              (SpanBicat.comp_r (X := ⟨op b.obj⟩) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
                n.toSpanOp p.toSpanOp)
            change (lift n p ≫ (n.toSpanOp ≫ p.toSpanOp :
                (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩).r).unop =
              (𝟙 (op d.obj)).unop ≫ (n ⊙ p).toSpanOp.r.unop
            rw [unop_comp, unop_id, Category.id_comp, hr, unop_comp, Category.assoc]
            simp only [lift, ← unop_comp, SpanBicat.compLiftApex_πᵣ, Quiver.Hom.unop_op,
              Cospan.toSpanOp_r, looseComp_right]) } :
          FramedHom (n ⊙ p).toSpanOp
            (n.toSpanOp ≫ p.toSpanOp : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩)
            (𝟙 (op b.obj)) (𝟙 (op d.obj)))).hom ≫
        (@Bicategory.associator (SpanBicat Cᵒᵖ ⊤ ⊤) _
          ⟨op a.obj⟩ ⟨op b.obj⟩ ⟨op c.obj⟩ ⟨op d.obj⟩
          m.toSpanOp n.toSpanOp p.toSpanOp).inv.hom := by
  intro lift
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
    (S₁ := m.toSpanOp ≫ n.toSpanOp) (S₂ := p.toSpanOp)
  · apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
      (S₁ := m.toSpanOp) (S₂ := n.toSpanOp)
    · simp only [lift, Category.assoc, SpanBicat.associator_inv_hom_πₗ_πₗ,
        FramedHom.hcomp_hom_πₗ, FramedHom.id_hom, Category.comp_id,
        SpanBicat.compLiftApex_πₗ, SpanBicat.compLiftApex_πₗ_assoc,
        ← op_comp, associator_hom, pushout.inl_desc]
    · simp only [lift, Category.assoc, SpanBicat.associator_inv_hom_πₗ_πᵣ,
        FramedHom.hcomp_hom_πₗ_assoc, FramedHom.hcomp_hom_πᵣ_assoc,
        SpanBicat.compLiftApex_πᵣ, SpanBicat.compLiftApex_πₗ_assoc,
        SpanBicat.compLiftApex_πₗ, SpanBicat.compLiftApex_πᵣ_assoc,
        ← op_comp, associator_hom, pushout.inl_desc, pushout.inr_desc]
  · simp only [lift, Category.assoc, SpanBicat.associator_inv_hom_πᵣ,
      FramedHom.hcomp_hom_πᵣ, FramedHom.hcomp_hom_πᵣ_assoc, FramedHom.id_hom,
      Category.comp_id, SpanBicat.compLiftApex_πᵣ, SpanBicat.compLiftApex_πᵣ_assoc,
      ← op_comp, associator_hom, pushout.inr_desc]

/-- The normal pseudo double functor from cospans in `C` to the tight opposite of spans in
`Cᵒᵖ`, extending `toSpanOpPrelax`. Loose identities are preserved strictly, and loose composition
compares pushouts in `C` with pullbacks in `SpanBicat Cᵒᵖ ⊤ ⊤` through its proxy API. -/
-- Exposed so `obj` and `mapLoose` reduce in the dependent types of the comparison lemmas.
@[expose, implicit_reducible]
noncomputable def toSpanOp : PseudoDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  toPrelaxDoubleFunctor := toSpanOpPrelax
  mapUnit a := CellIso.refl (looseId (toSpanOpPrelax.obj a))
  mapComp {a b c} S₁ S₂ :=
    let hcomm : (pushout.inl S₁.right S₂.left).op ≫
        (S₁.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩).r =
      (pushout.inr S₁.right S₂.left).op ≫
        (S₂.toSpanOp : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l := by
      dsimp only [Cospan.toSpanOp]
      rw [← op_comp, ← op_comp, pushout.condition]
    let hcomm' : S₁.right ≫
        (SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp).unop =
      S₂.left ≫
        (SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp).unop := by
      have h := congrArg Quiver.Hom.unop
        (SpanBicat.comp_comm (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp)
      simpa only [unop_comp, Cospan.toSpanOp_r, Cospan.toSpanOp_l, Quiver.Hom.unop_op] using h
    let fwd : op (pushout S₁.right S₂.left) ⟶
        (S₁.toSpanOp ≫ S₂.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).apex :=
      SpanBicat.compLiftApex
        (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        (S₁ := S₁.toSpanOp) (S₂ := S₂.toSpanOp)
        (c := op (pushout S₁.right S₂.left))
        (pushout.inl S₁.right S₂.left).op (pushout.inr S₁.right S₂.left).op hcomm
    let bwd : (S₁.toSpanOp ≫ S₂.toSpanOp :
          (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).apex ⟶
        op (pushout S₁.right S₂.left) :=
      (pushout.desc
        (SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp).unop
        (SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp).unop
        hcomm').op
    { hom := TightOp.Cell.op
        { hom := fwd
          hom_l := Quiver.Hom.unop_inj (by
            have hl : fwd ≫
                (S₁.toSpanOp ≫ S₂.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l =
              (S₁ ⊙ S₂).toSpanOp.l ≫ 𝟙 (op a.obj) := by
              simp only [fwd, SpanBicat.comp_l, Category.comp_id, Cospan.toSpanOp_l,
                looseComp_left, ← Category.assoc, SpanBicat.compLiftApex_πₗ, ← op_comp]
            exact congrArg Quiver.Hom.unop hl)
          hom_r := Quiver.Hom.unop_inj (by
            have hr : fwd ≫
                (S₁.toSpanOp ≫ S₂.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).r =
              (S₁ ⊙ S₂).toSpanOp.r ≫ 𝟙 (op c.obj) := by
              simp only [fwd, SpanBicat.comp_r, Category.comp_id, Cospan.toSpanOp_r,
                looseComp_right, ← Category.assoc, SpanBicat.compLiftApex_πᵣ, ← op_comp]
            exact congrArg Quiver.Hom.unop hr) }
      inv := TightOp.Cell.op
        { hom := bwd
          hom_l := Quiver.Hom.unop_inj (by
            have hl := congrArg Quiver.Hom.unop
              (SpanBicat.comp_l (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                S₁.toSpanOp S₂.toSpanOp)
            change (bwd ≫ (S₁ ⊙ S₂).toSpanOp.l).unop =
              (𝟙 (op a.obj)).unop ≫
                (S₁.toSpanOp ≫ S₂.toSpanOp :
                  (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l.unop
            simpa only [bwd, unop_comp, unop_id, Category.id_comp, Category.assoc,
              Quiver.Hom.unop_op, Cospan.toSpanOp_l, looseComp_left, pushout.inl_desc] using
              hl.symm)
          hom_r := Quiver.Hom.unop_inj (by
            have hr := congrArg Quiver.Hom.unop
              (SpanBicat.comp_r (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                S₁.toSpanOp S₂.toSpanOp)
            change (bwd ≫ (S₁ ⊙ S₂).toSpanOp.r).unop =
              (𝟙 (op c.obj)).unop ≫
                (S₁.toSpanOp ≫ S₂.toSpanOp :
                  (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).r.unop
            simpa only [bwd, unop_comp, unop_id, Category.id_comp, Category.assoc,
              Quiver.Hom.unop_op, Cospan.toSpanOp_r, looseComp_right, pushout.inr_desc] using
              hr.symm) }
      hom_inv_id := TightOp.cell_ext (Span.FramedHom.ext (by
        rw [TightOp.unop_vcomp, SpanDbl.vcomp_hom,
          TightOp.unop_cellId, SpanDbl.cellId_hom]
        change bwd ≫ fwd = 𝟙 _
        apply SpanBicat.comp_hom_ext_apex
          (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          (S₁ := S₁.toSpanOp) (S₂ := S₂.toSpanOp)
        · simp only [fwd, bwd, Category.assoc, SpanBicat.compLiftApex_πₗ, Category.id_comp]
          exact Quiver.Hom.unop_inj (pushout.inl_desc _ _ _)
        · simp only [fwd, bwd, Category.assoc, SpanBicat.compLiftApex_πᵣ, Category.id_comp]
          exact Quiver.Hom.unop_inj (pushout.inr_desc _ _ _)))
      inv_hom_id := TightOp.cell_ext (Span.FramedHom.ext (by
        rw [TightOp.unop_vcomp, SpanDbl.vcomp_hom,
          TightOp.unop_cellId, SpanDbl.cellId_hom]
        change fwd ≫ bwd = 𝟙 _
        apply Quiver.Hom.unop_inj
        rw [unop_comp, unop_id]
        apply pushout.hom_ext
        · simp only [fwd, bwd, ← Category.assoc, pushout.inl_desc, ← unop_comp,
            SpanBicat.compLiftApex_πₗ, Quiver.Hom.unop_op]
          exact (Category.comp_id _).symm
        · simp only [fwd, bwd, ← Category.assoc, pushout.inr_desc, ← unop_comp,
            SpanBicat.compLiftApex_πᵣ, Quiver.Hom.unop_op]
          exact (Category.comp_id _).symm)) }
  mapUnit_naturality f := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom]
    simp only [CellIso.refl_hom, TightOp.unop_unitCell, SpanDbl.unitCell_hom,
      TightOp.unop_cellId, SpanDbl.cellId_hom, toSpanOpPrelax_mapCell, toSpanOpPrelax_map,
      unitCell_hom]
    change 𝟙 _ ≫ f.hom.op = f.hom.op ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  mapComp_naturality {a b c a' b' c'} {m m' n n'} {f g h} α β := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom,
      TightOp.unop_hcomp]
    dsimp only [toSpanOpPrelax]
    apply SpanBicat.comp_hom_ext_apex
      (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
      (S₁ := m.toSpanOp) (S₂ := m'.toSpanOp)
    · simp only [Category.assoc, SpanDbl.hcomp_hom_πₗ, SpanBicat.compLiftApex_πₗ_assoc,
        SpanBicat.compLiftApex_πₗ, hcomp_hom, ← op_comp, pushout.inl_desc]
    · simp only [Category.assoc, SpanDbl.hcomp_hom_πᵣ, SpanBicat.compLiftApex_πᵣ_assoc,
        SpanBicat.compLiftApex_πᵣ, hcomp_hom, ← op_comp, pushout.inr_desc]
  mapComp_assoc {a b c d} m n p := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom,
      TightOp.unop_associator, SpanDbl.associatorInv_hom, PrelaxDoubleFunctor.mapGlobular_def,
      TightOp.unop_cast, SpanDbl.cell_cast_hom, toSpanOpPrelax_mapCell,
      Globular.whiskerRight_def, Globular.whiskerLeft_def, Category.assoc]
    dsimp only [toSpanOpPrelax]
    exact toSpanOp_compLiftApex_assoc m n p
  mapUnit_left {a b} m := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom,
      CellIso.refl_hom, TightOp.unop_cellId,
      TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
      toSpanOpPrelax_mapCell,
      Globular.whiskerRight_def, PseudoDoubleCategory.hcomp_cellId,
      SpanDbl.cellId_hom, Category.assoc]
    dsimp only [toSpanOpPrelax]
    change (leftUnitor m).hom.op ≫
        SpanBicat.compLiftApex (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
          (S₁ := (looseId a).toSpanOp) (S₂ := m.toSpanOp)
          (pushout.inl (looseId a).right m.left).op (pushout.inr (looseId a).right m.left).op _ ≫
        𝟙 _ =
      (@Bicategory.leftUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩ m.toSpanOp).inv.hom
    rw [Category.comp_id]
    apply SpanBicat.comp_hom_ext_apex
      (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
      (S₁ := (looseId a).toSpanOp) (S₂ := m.toSpanOp)
    · simp only [Category.assoc, SpanBicat.compLiftApex_πₗ, ← op_comp, leftUnitor_hom,
        pushout.inl_desc]
      exact (SpanBicat.leftUnitor_inv_hom_πₗ m.toSpanOp).symm
    · simp only [Category.assoc, SpanBicat.compLiftApex_πᵣ, ← op_comp, leftUnitor_hom,
        pushout.inr_desc]
      exact (SpanBicat.leftUnitor_inv_hom_πᵣ m.toSpanOp).symm
  mapUnit_right {a b} m := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom,
      CellIso.refl_hom, TightOp.unop_cellId,
      TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
      toSpanOpPrelax_mapCell,
      Globular.whiskerLeft_def, PseudoDoubleCategory.hcomp_cellId,
      SpanDbl.cellId_hom, Category.assoc]
    dsimp only [toSpanOpPrelax]
    change (rightUnitor m).hom.op ≫
        SpanBicat.compLiftApex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
          (S₁ := m.toSpanOp) (S₂ := (looseId b).toSpanOp)
          (pushout.inl m.right (looseId b).left).op (pushout.inr m.right (looseId b).left).op _ ≫
        𝟙 _ =
      (@Bicategory.rightUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩ m.toSpanOp).inv.hom
    rw [Category.comp_id]
    apply SpanBicat.comp_hom_ext_apex
      (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
      (S₁ := m.toSpanOp) (S₂ := (looseId b).toSpanOp)
    · simp only [Category.assoc, SpanBicat.compLiftApex_πₗ, ← op_comp, rightUnitor_hom,
        pushout.inl_desc]
      exact (SpanBicat.rightUnitor_inv_hom_πₗ m.toSpanOp).symm
    · simp only [Category.assoc, SpanBicat.compLiftApex_πᵣ, ← op_comp, rightUnitor_hom,
        pushout.inr_desc]
      exact (SpanBicat.rightUnitor_inv_hom_πᵣ m.toSpanOp).symm

@[simp]
theorem toSpanOp_toPrelaxDoubleFunctor :
    (toSpanOp (C := C)).toPrelaxDoubleFunctor = toSpanOpPrelax := (rfl)

@[simp]
theorem toSpanOp_mapUnit (a : CospanDbl C) :
    toSpanOp.mapUnit a = CellIso.refl (looseId (toSpanOp.obj a)) := (rfl)

@[reassoc (attr := simp)]
theorem toSpanOp_mapComp_hom_unop_hom_πₗ {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (toSpanOp.mapComp S₁ S₂).hom.unop.hom ≫
        SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp =
      (pushout.inl S₁.right S₂.left).op :=
  SpanBicat.compLiftApex_πₗ _ _ _

@[reassoc (attr := simp)]
theorem toSpanOp_mapComp_hom_unop_hom_πᵣ {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (toSpanOp.mapComp S₁ S₂).hom.unop.hom ≫
        SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
          S₁.toSpanOp S₂.toSpanOp =
      (pushout.inr S₁.right S₂.left).op :=
  SpanBicat.compLiftApex_πᵣ _ _ _

@[reassoc (attr := simp)]
theorem inl_toSpanOp_mapComp_inv_unop_hom_unop {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    pushout.inl S₁.right S₂.left ≫ (toSpanOp.mapComp S₁ S₂).inv.unop.hom.unop =
      (SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp).unop :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_toSpanOp_mapComp_inv_unop_hom_unop {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    pushout.inr S₁.right S₂.left ≫ (toSpanOp.mapComp S₁ S₂).inv.unop.hom.unop =
      (SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp).unop :=
  pushout.inr_desc _ _ _

/-- `toSpanOp` induces the forward functor of `looseArrowIsoSpanOp` on loose arrows. -/
theorem toSpanOp_mapLooseArrow :
    (toSpanOp (C := C)).mapLooseArrow = (looseArrowIsoSpanOp (C := C)).functor := (rfl)

@[reassoc]
private theorem inl_toSpanOp_mapComp_inv_ofSpanOp {a b c : C}
    (S₁ : (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b⟩)
    (S₂ : (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c⟩) :
    pushout.inl (Cospan.ofSpanOp S₁).right (Cospan.ofSpanOp S₂).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk c)
          (Cospan.ofSpanOp S₁) (Cospan.ofSpanOp S₂)).inv.unop.hom.unop =
      (SpanBicat.πₗ S₁ S₂).unop := by
  rcases S₁ with ⟨⟨s₁⟩, l₁, r₁, wl₁, wr₁⟩
  rcases S₂ with ⟨⟨s₂⟩, l₂, r₂, wl₂, wr₂⟩
  exact inl_toSpanOp_mapComp_inv_unop_hom_unop
    (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk c)
    (Cospan.ofSpanOp (Span.mk (op s₁) l₁ r₁ wl₁ wr₁))
    (Cospan.ofSpanOp (Span.mk (op s₂) l₂ r₂ wl₂ wr₂))

@[reassoc]
private theorem inr_toSpanOp_mapComp_inv_ofSpanOp {a b c : C}
    (S₁ : (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b⟩)
    (S₂ : (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c⟩) :
    pushout.inr (Cospan.ofSpanOp S₁).right (Cospan.ofSpanOp S₂).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk c)
          (Cospan.ofSpanOp S₁) (Cospan.ofSpanOp S₂)).inv.unop.hom.unop =
      (SpanBicat.πᵣ S₁ S₂).unop := by
  rcases S₁ with ⟨⟨s₁⟩, l₁, r₁, wl₁, wr₁⟩
  rcases S₂ with ⟨⟨s₂⟩, l₂, r₂, wl₂, wr₂⟩
  exact inr_toSpanOp_mapComp_inv_unop_hom_unop
    (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk c)
    (Cospan.ofSpanOp (Span.mk (op s₁) l₁ r₁ wl₁ wr₁))
    (Cospan.ofSpanOp (Span.mk (op s₂) l₂ r₂ wl₂ wr₂))

private theorem ofSpanOp_mapComp_assoc {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp
        (Globular.whiskerRight
          (ofSpanOpPrelax.mapGlobularIso
            (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose m) (ofSpanOpPrelax.mapLoose n))).symm.hom
          (ofSpanOpPrelax.mapLoose p))
        (Globular.comp
          (ofSpanOpPrelax.mapGlobularIso
            (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose (m ⊙ n))
              (ofSpanOpPrelax.mapLoose p))).symm.hom
          (ofSpanOpPrelax.mapGlobular (associator m n p))) =
      Globular.comp (associator (ofSpanOpPrelax.mapLoose m) (ofSpanOpPrelax.mapLoose n)
          (ofSpanOpPrelax.mapLoose p))
        (Globular.comp
          (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose m)
            (ofSpanOpPrelax.mapGlobularIso
              (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose n) (ofSpanOpPrelax.mapLoose p))).symm.hom)
          (ofSpanOpPrelax.mapGlobularIso
            (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose m)
              (ofSpanOpPrelax.mapLoose (n ⊙ p)))).symm.hom) := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩; rcases d with ⟨⟨⟨d⟩⟩⟩
  let T₁ : (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b⟩ := m.unop
  let T₂ : (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c⟩ := n.unop
  let T₃ : (⟨op c⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d⟩ := p.unop
  let inv {x y z : C} (S : (⟨op x⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op y⟩)
      (T : (⟨op y⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op z⟩) :=
    (toSpanOp.mapComp (a := CospanDbl.mk x) (b := CospanDbl.mk y) (c := CospanDbl.mk z)
      (Cospan.ofSpanOp S) (Cospan.ofSpanOp T)).inv.unop.hom.unop
  apply cell_ext
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
        Globular.whiskerRight_def, Globular.whiskerLeft_def, hcomp_hom, cellId_hom,
        pushout.inl_desc_assoc, CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv,
        ofSpanOpPrelax_mapCell, TightOp.unop_associator, SpanDbl.associatorInv_hom,
        associator_hom, Category.id_comp, Category.assoc]
      change pushout.inl _ _ ≫ inv T₁ T₂ ≫ pushout.inl _ _ ≫ inv (T₁ ≫ T₂) T₃ ≫
          (Bicategory.associator T₁ T₂ T₃).inv.hom.unop =
        pushout.inl _ _ ≫ inv T₁ (T₂ ≫ T₃)
      simp only [inv, inl_toSpanOp_mapComp_inv_ofSpanOp, inl_toSpanOp_mapComp_inv_ofSpanOp_assoc]
      simpa only [← unop_comp, Category.assoc] using
        congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πₗ_πₗ T₁ T₂ T₃)
    · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
        Globular.whiskerRight_def, Globular.whiskerLeft_def, hcomp_hom,
        pushout.inr_desc_assoc, pushout.inl_desc_assoc, CellIso.symm_hom,
        PrelaxDoubleFunctor.mapGlobularIso_inv, ofSpanOpPrelax_mapCell,
        TightOp.unop_associator, SpanDbl.associatorInv_hom, associator_hom, Category.assoc]
      change pushout.inr _ _ ≫ inv T₁ T₂ ≫ pushout.inl _ _ ≫ inv (T₁ ≫ T₂) T₃ ≫
          (Bicategory.associator T₁ T₂ T₃).inv.hom.unop =
        pushout.inl _ _ ≫ inv T₂ T₃ ≫ pushout.inr _ _ ≫ inv T₁ (T₂ ≫ T₃)
      simp only [inv, inl_toSpanOp_mapComp_inv_ofSpanOp_assoc,
        inr_toSpanOp_mapComp_inv_ofSpanOp, inr_toSpanOp_mapComp_inv_ofSpanOp_assoc]
      simpa only [← unop_comp, Category.assoc] using
        congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πₗ_πᵣ T₁ T₂ T₃)
  · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      Globular.whiskerRight_def, Globular.whiskerLeft_def, hcomp_hom, cellId_hom,
      pushout.inr_desc_assoc, CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv,
      ofSpanOpPrelax_mapCell, TightOp.unop_associator, SpanDbl.associatorInv_hom,
      associator_hom, Category.id_comp, Category.assoc]
    change pushout.inr _ _ ≫ inv (T₁ ≫ T₂) T₃ ≫ (Bicategory.associator T₁ T₂ T₃).inv.hom.unop =
      pushout.inr _ _ ≫ inv T₂ T₃ ≫ pushout.inr _ _ ≫ inv T₁ (T₂ ≫ T₃)
    simp only [inv, inr_toSpanOp_mapComp_inv_ofSpanOp, inr_toSpanOp_mapComp_inv_ofSpanOp_assoc]
    simpa only [← unop_comp] using
      congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πᵣ T₁ T₂ T₃)

private theorem ofSpanOp_mapUnit_left {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) :
    Globular.comp
        (Globular.whiskerRight (CellIso.refl (looseId (ofSpanOpPrelax.obj a))).hom
          (ofSpanOpPrelax.mapLoose m))
        (Globular.comp
          (ofSpanOpPrelax.mapGlobularIso
            (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose (looseId a))
              (ofSpanOpPrelax.mapLoose m))).symm.hom
          (ofSpanOpPrelax.mapGlobular (leftUnitor m))) =
      leftUnitor (ofSpanOpPrelax.mapLoose m) := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩
  let T : (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b⟩ := m.unop
  apply cell_ext
  apply pushout.hom_ext
  · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      Globular.whiskerRight_def, CellIso.refl_hom, PseudoDoubleCategory.hcomp_cellId, cellId_hom,
      CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv, ofSpanOpPrelax_mapCell,
      TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom, leftUnitor_hom, pushout.inl_desc,
      Category.id_comp]
    change pushout.inl (Cospan.ofSpanOp (𝟙 (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).right
          (Cospan.ofSpanOp T).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk a) (c := CospanDbl.mk b)
          (Cospan.ofSpanOp (𝟙 (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)))
          (Cospan.ofSpanOp T)).inv.unop.hom.unop ≫
        (Bicategory.leftUnitor T).inv.hom.unop = T.l.unop
    rw [inl_toSpanOp_mapComp_inv_ofSpanOp_assoc, ← unop_comp]
    exact congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πₗ T)
  · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      Globular.whiskerRight_def, CellIso.refl_hom, PseudoDoubleCategory.hcomp_cellId, cellId_hom,
      CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv, ofSpanOpPrelax_mapCell,
      TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom, leftUnitor_hom, pushout.inr_desc,
      Category.id_comp]
    change pushout.inr (Cospan.ofSpanOp (𝟙 (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).right
          (Cospan.ofSpanOp T).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk a) (c := CospanDbl.mk b)
          (Cospan.ofSpanOp (𝟙 (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)))
          (Cospan.ofSpanOp T)).inv.unop.hom.unop ≫
        (Bicategory.leftUnitor T).inv.hom.unop = (𝟙 T.apex).unop
    rw [inr_toSpanOp_mapComp_inv_ofSpanOp_assoc, ← unop_comp]
    exact congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πᵣ T)

private theorem ofSpanOp_mapUnit_right {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) :
    Globular.comp
        (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose m)
          (CellIso.refl (looseId (ofSpanOpPrelax.obj b))).hom)
        (Globular.comp
          (ofSpanOpPrelax.mapGlobularIso
            (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose m)
              (ofSpanOpPrelax.mapLoose (looseId b)))).symm.hom
          (ofSpanOpPrelax.mapGlobular (rightUnitor m))) =
      rightUnitor (ofSpanOpPrelax.mapLoose m) := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩
  let T : (⟨op a⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b⟩ := m.unop
  apply cell_ext
  apply pushout.hom_ext
  · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      Globular.whiskerLeft_def, CellIso.refl_hom, PseudoDoubleCategory.hcomp_cellId, cellId_hom,
      CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv, ofSpanOpPrelax_mapCell,
      TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom, rightUnitor_hom, pushout.inl_desc,
      Category.id_comp]
    change pushout.inl (Cospan.ofSpanOp T).right
          (Cospan.ofSpanOp (𝟙 (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk b)
          (Cospan.ofSpanOp T)
          (Cospan.ofSpanOp (𝟙 (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)))).inv.unop.hom.unop ≫
        (Bicategory.rightUnitor T).inv.hom.unop = (𝟙 T.apex).unop
    rw [inl_toSpanOp_mapComp_inv_ofSpanOp_assoc, ← unop_comp]
    exact congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πₗ T)
  · simp only [Globular.comp_def, vcomp_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      Globular.whiskerLeft_def, CellIso.refl_hom, PseudoDoubleCategory.hcomp_cellId, cellId_hom,
      CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv, ofSpanOpPrelax_mapCell,
      TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom, rightUnitor_hom, pushout.inr_desc,
      Category.id_comp]
    change pushout.inr (Cospan.ofSpanOp T).right
          (Cospan.ofSpanOp (𝟙 (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).left ≫
        (toSpanOp.mapComp (a := CospanDbl.mk a) (b := CospanDbl.mk b) (c := CospanDbl.mk b)
          (Cospan.ofSpanOp T)
          (Cospan.ofSpanOp (𝟙 (⟨op b⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)))).inv.unop.hom.unop ≫
        (Bicategory.rightUnitor T).inv.hom.unop = T.r.unop
    rw [inr_toSpanOp_mapComp_inv_ofSpanOp_assoc, ← unop_comp]
    exact congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πᵣ T)

/-- The inverse normal pseudo double functor from the tight opposite of spans in `Cᵒᵖ` to
cospans in `C`, extending `ofSpanOpPrelax`. Loose identities are preserved strictly, and loose
composition inverts `toSpanOp.mapComp`. -/
-- Exposed so `obj` and `mapLoose` reduce in the dependent types of the comparison lemmas.
@[expose, implicit_reducible]
noncomputable def ofSpanOp : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) where
  toPrelaxDoubleFunctor := ofSpanOpPrelax
  mapUnit a := CellIso.refl (looseId (ofSpanOpPrelax.obj a))
  mapComp {a b c} S₁ S₂ :=
    (ofSpanOpPrelax.mapGlobularIso
      (toSpanOp.mapComp (ofSpanOpPrelax.mapLoose S₁) (ofSpanOpPrelax.mapLoose S₂))).symm
  mapUnit_naturality f := by
    apply cell_ext
    simp [CellIso.refl_hom]
  mapComp_naturality {a b c a' b' c'} {m m' n n'} {f g h} α β := by
    rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
    rcases a' with ⟨⟨⟨a'⟩⟩⟩; rcases b' with ⟨⟨⟨b'⟩⟩⟩; rcases c' with ⟨⟨⟨c'⟩⟩⟩
    rcases m with ⟨⟨⟨_⟩, _, _, _, _⟩⟩; rcases m' with ⟨⟨⟨_⟩, _, _, _, _⟩⟩
    rcases n with ⟨⟨⟨_⟩, _, _, _, _⟩⟩; rcases n' with ⟨⟨⟨_⟩, _, _, _, _⟩⟩
    apply cell_ext
    apply pushout.hom_ext
    · simp only [vcomp_hom, hcomp_hom, pushout.inl_desc_assoc, CellIso.symm_hom,
        PrelaxDoubleFunctor.mapGlobularIso_inv, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
        ofSpanOpPrelax_mapCell, inl_toSpanOp_mapComp_inv_unop_hom_unop,
        inl_toSpanOp_mapComp_inv_unop_hom_unop_assoc, TightOp.unop_hcomp, Category.assoc]
      exact congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πₗ α.unop β.unop).symm
    · simp only [vcomp_hom, hcomp_hom, pushout.inr_desc_assoc, CellIso.symm_hom,
        PrelaxDoubleFunctor.mapGlobularIso_inv, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
        ofSpanOpPrelax_mapCell, inr_toSpanOp_mapComp_inv_unop_hom_unop,
        inr_toSpanOp_mapComp_inv_unop_hom_unop_assoc, TightOp.unop_hcomp, Category.assoc]
      exact congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πᵣ α.unop β.unop).symm
  mapComp_assoc m n p := by exact ofSpanOp_mapComp_assoc m n p
  mapUnit_left m := by exact ofSpanOp_mapUnit_left m
  mapUnit_right m := by exact ofSpanOp_mapUnit_right m

@[simp]
theorem ofSpanOp_toPrelaxDoubleFunctor :
    (ofSpanOp (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

@[simp]
theorem ofSpanOp_mapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOp.mapUnit a = CellIso.refl (looseId (ofSpanOp.obj a)) := (rfl)

@[reassoc (attr := simp)]
theorem inl_ofSpanOp_mapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    pushout.inl S₁.unop.r.unop S₂.unop.l.unop ≫ (ofSpanOp.mapComp S₁ S₂).hom.hom =
      (SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S₁.unop S₂.unop).unop := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
  simp only [ofSpanOp, CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell]
  exact inl_toSpanOp_mapComp_inv_ofSpanOp S₁.unop S₂.unop

@[reassoc (attr := simp)]
theorem inr_ofSpanOp_mapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    pushout.inr S₁.unop.r.unop S₂.unop.l.unop ≫ (ofSpanOp.mapComp S₁ S₂).hom.hom =
      (SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S₁.unop S₂.unop).unop := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
  simp only [ofSpanOp, CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell]
  exact inr_toSpanOp_mapComp_inv_ofSpanOp S₁.unop S₂.unop

@[reassoc (attr := simp)]
theorem ofSpanOp_mapComp_inv_hom_op_πₗ {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (ofSpanOp.mapComp S₁ S₂).inv.hom.op ≫
        SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
          S₁.unop S₂.unop =
      (pushout.inl S₁.unop.r.unop S₂.unop.l.unop).op := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
  rcases S₁ with ⟨⟨⟨s₁⟩, l₁, r₁, wl₁, wr₁⟩⟩; rcases S₂ with ⟨⟨⟨s₂⟩, l₂, r₂, wl₂, wr₂⟩⟩
  simp only [ofSpanOp, CellIso.symm_inv, PrelaxDoubleFunctor.mapGlobularIso_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell, Quiver.Hom.op_unop]
  exact toSpanOp_mapComp_hom_unop_hom_πₗ
    (Cospan.ofSpanOp (Span.mk (op s₁) l₁ r₁ wl₁ wr₁))
    (Cospan.ofSpanOp (Span.mk (op s₂) l₂ r₂ wl₂ wr₂))

@[reassoc (attr := simp)]
theorem ofSpanOp_mapComp_inv_hom_op_πᵣ {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (ofSpanOp.mapComp S₁ S₂).inv.hom.op ≫
        SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
          S₁.unop S₂.unop =
      (pushout.inr S₁.unop.r.unop S₂.unop.l.unop).op := by
  rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
  rcases S₁ with ⟨⟨⟨s₁⟩, l₁, r₁, wl₁, wr₁⟩⟩; rcases S₂ with ⟨⟨⟨s₂⟩, l₂, r₂, wl₂, wr₂⟩⟩
  simp only [ofSpanOp, CellIso.symm_inv, PrelaxDoubleFunctor.mapGlobularIso_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell, Quiver.Hom.op_unop]
  exact toSpanOp_mapComp_hom_unop_hom_πᵣ
    (Cospan.ofSpanOp (Span.mk (op s₁) l₁ r₁ wl₁ wr₁))
    (Cospan.ofSpanOp (Span.mk (op s₂) l₂ r₂ wl₂ wr₂))

/-- `ofSpanOp` induces the inverse functor of `looseArrowIsoSpanOp` on loose arrows. -/
theorem ofSpanOp_mapLooseArrow :
    (ofSpanOp (C := C)).mapLooseArrow = (looseArrowIsoSpanOp (C := C)).inverse := (rfl)

/-! ### Strict inverse laws and equivalence in `DblCat` -/

/-- `toSpanOp` followed by `ofSpanOp` is strictly equal to the identity pseudo double functor on
`CospanDbl C`. -/
@[simp]
theorem toSpanOp_comp_ofSpanOp :
    (toSpanOp (C := C)).comp ofSpanOp = PseudoDoubleFunctor.id (CospanDbl C) := by
  apply PseudoDoubleFunctor.hext toSpanOpPrelax_comp_ofSpanOpPrelax
  · intro a
    refine heq_of_eq (CellIso.ext_hom (cell_ext ?_))
    simp [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def, cellId_hom]
    rfl
  · intro a b c S₁ S₂
    refine heq_of_eq (CellIso.ext_hom (cell_ext ?_))
    apply pushout.hom_ext
    · simp only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom, vcomp_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def,
        cast_hom, PseudoDoubleFunctor.id_mapComp, CellIso.refl_hom, cellId_hom]
      change pushout.inl (toSpanOp.mapLoose S₁).unop.r.unop (toSpanOp.mapLoose S₂).unop.l.unop ≫
          (ofSpanOp.mapComp (toSpanOp.mapLoose S₁) (toSpanOp.mapLoose S₂)).hom.hom ≫
          (toSpanOp.mapComp S₁ S₂).hom.unop.hom.unop =
        pushout.inl S₁.right S₂.left ≫ 𝟙 (pushout S₁.right S₂.left)
      rw [Category.comp_id, inl_ofSpanOp_mapComp_hom_hom_assoc]
      exact congrArg Quiver.Hom.unop (toSpanOp_mapComp_hom_unop_hom_πₗ S₁ S₂)
    · simp only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom, vcomp_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def,
        cast_hom, PseudoDoubleFunctor.id_mapComp, CellIso.refl_hom, cellId_hom]
      change pushout.inr (toSpanOp.mapLoose S₁).unop.r.unop (toSpanOp.mapLoose S₂).unop.l.unop ≫
          (ofSpanOp.mapComp (toSpanOp.mapLoose S₁) (toSpanOp.mapLoose S₂)).hom.hom ≫
          (toSpanOp.mapComp S₁ S₂).hom.unop.hom.unop =
        pushout.inr S₁.right S₂.left ≫ 𝟙 (pushout S₁.right S₂.left)
      rw [Category.comp_id, inr_ofSpanOp_mapComp_hom_hom_assoc]
      exact congrArg Quiver.Hom.unop (toSpanOp_mapComp_hom_unop_hom_πᵣ S₁ S₂)

/-- `ofSpanOp` followed by `toSpanOp` is strictly equal to the identity pseudo double functor on
`(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_comp_toSpanOp :
    (ofSpanOp (C := C)).comp toSpanOp = PseudoDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ := by
  apply PseudoDoubleFunctor.hext ofSpanOpPrelax_comp_toSpanOpPrelax
  · intro a
    rcases a with ⟨⟨⟨a⟩⟩⟩
    refine heq_of_eq (CellIso.ext_hom (TightOp.cell_ext (Span.FramedHom.ext ?_)))
    simp [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def,
      TightOp.unop_cellId, SpanDbl.cellId_hom]
    rfl
  · intro a b c S₁ S₂
    rcases a with ⟨⟨⟨a⟩⟩⟩; rcases b with ⟨⟨⟨b⟩⟩⟩; rcases c with ⟨⟨⟨c⟩⟩⟩
    rcases S₁ with ⟨⟨⟨s₁⟩, l₁, r₁, wl₁, wr₁⟩⟩; rcases S₂ with ⟨⟨⟨s₂⟩, l₂, r₂, wl₂, wr₂⟩⟩
    let L₁ : Loose (op (SpanDbl.mk (op a))) (op (SpanDbl.mk (op b))) :=
      ⟨Span.mk (op s₁) l₁ r₁ wl₁ wr₁⟩
    let L₂ : Loose (op (SpanDbl.mk (op b))) (op (SpanDbl.mk (op c))) :=
      ⟨Span.mk (op s₂) l₂ r₂ wl₂ wr₂⟩
    refine heq_of_eq (CellIso.ext_hom (TightOp.cell_ext (Span.FramedHom.ext ?_)))
    apply SpanBicat.comp_hom_ext_apex (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩)
    · simp only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom,
        TightOp.unop_vcomp, SpanDbl.vcomp_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
        PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
        PseudoDoubleFunctor.id_mapComp, CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom]
      change ((ofSpanOp.mapComp L₁ L₂).hom.hom.op ≫
          (toSpanOp.mapComp (Cospan.ofSpanOp L₁.unop)
            (Cospan.ofSpanOp L₂.unop)).hom.unop.hom) ≫
          SpanBicat.πₗ (Cospan.ofSpanOp L₁.unop).toSpanOp (Cospan.ofSpanOp L₂.unop).toSpanOp =
        𝟙 _ ≫ SpanBicat.πₗ L₁.unop L₂.unop
      rw [Category.assoc, Category.id_comp, toSpanOp_mapComp_hom_unop_hom_πₗ]
      exact congrArg Quiver.Hom.op (inl_ofSpanOp_mapComp_hom_hom L₁ L₂)
    · simp only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom,
        TightOp.unop_vcomp, SpanDbl.vcomp_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
        PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
        PseudoDoubleFunctor.id_mapComp, CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom]
      change ((ofSpanOp.mapComp L₁ L₂).hom.hom.op ≫
          (toSpanOp.mapComp (Cospan.ofSpanOp L₁.unop)
            (Cospan.ofSpanOp L₂.unop)).hom.unop.hom) ≫
          SpanBicat.πᵣ (Cospan.ofSpanOp L₁.unop).toSpanOp (Cospan.ofSpanOp L₂.unop).toSpanOp =
        𝟙 _ ≫ SpanBicat.πᵣ L₁.unop L₂.unop
      rw [Category.assoc, Category.id_comp, toSpanOp_mapComp_hom_unop_hom_πᵣ]
      exact congrArg Quiver.Hom.op (inr_ofSpanOp_mapComp_hom_hom L₁ L₂)

/-- The strict adjoint equivalence in `DblCat` between `CospanDbl C` and `(SpanDbl Cᵒᵖ)ᵒᵖ`,
with mutually inverse pseudo double functors `toSpanOp` and `ofSpanOp`. -/
-- Exposed so `hom` and `inv` compute in downstream adjunction and coherence types.
@[expose]
noncomputable def spanOpEquivalence :
    Bicategory.Equivalence (DblCat.of (CospanDbl C)) (DblCat.of (SpanDbl Cᵒᵖ)ᵒᵖ) where
  hom := toSpanOp
  inv := ofSpanOp
  unit := eqToIso toSpanOp_comp_ofSpanOp.symm
  counit := eqToIso ofSpanOp_comp_toSpanOp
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
    (spanOpEquivalence (C := C)).unit = eqToIso toSpanOp_comp_ofSpanOp.symm := (rfl)

@[simp]
theorem spanOpEquivalence_counit :
    (spanOpEquivalence (C := C)).counit = eqToIso ofSpanOp_comp_toSpanOp := (rfl)

/-! ### Compatibility with loose bicategories and hom-categories -/

/-- The induced pseudofunctors on loose bicategories compose to the identity on
`LooseBicat (CospanDbl C)`. -/
@[simp]
theorem toSpanOp_toPseudofunctor_comp_ofSpanOp :
    (toSpanOp (C := C)).toPseudofunctor.comp ofSpanOp.toPseudofunctor =
      Pseudofunctor.id (LooseBicat (CospanDbl C)) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, toSpanOp_comp_ofSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

/-- The induced pseudofunctors on loose bicategories compose to the identity on
`LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_toPseudofunctor_comp_toSpanOp :
    (ofSpanOp (C := C)).toPseudofunctor.comp toSpanOp.toPseudofunctor =
      Pseudofunctor.id (LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, ofSpanOp_comp_toSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

/-- On each globular hom-category, `toSpanOp.mapHomFunctor` agrees with `looseHomToSpanOp`
via tight duality and `SpanDbl.toSpanBicat`. -/
theorem toSpanOp_mapHomFunctor_comp (a b : CospanDbl C) :
    toSpanOp.mapHomFunctor a b ⋙
        TightOp.looseHomToOp (toSpanOp.obj a) (toSpanOp.obj b) ⋙
        ((SpanDbl.toSpanBicat Cᵒᵖ).mapFunctor ⟨SpanDbl.mk (op a.obj)⟩
          ⟨SpanDbl.mk (op b.obj)⟩).op =
      looseHomToSpanOp a b :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ α =>
    heq_of_eq (Quiver.Hom.unop_inj (Span.hom_ext (by
      change (toSpanOp.mapGlobular α).unop.hom = α.hom.op
      simp only [PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom]
      rfl)))

/-- On each globular hom-category, `ofSpanOp.mapHomFunctor` agrees with `looseHomOfSpanOp`
via `SpanDbl.ofSpanBicat` and tight duality. -/
theorem ofSpanOp_mapHomFunctor_comp (a b : CospanDbl C) :
    ((SpanDbl.ofSpanBicat Cᵒᵖ).mapFunctor ⟨op a.obj⟩ ⟨op b.obj⟩).op ⋙
        TightOp.looseHomOfOp (toSpanOp.obj a) (toSpanOp.obj b) ⋙
        ofSpanOp.mapHomFunctor (toSpanOp.obj a) (toSpanOp.obj b) =
      looseHomOfSpanOp a b :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun S T α =>
    heq_of_eq (cell_ext (by
      change (ofSpanOp.mapGlobular
        (a := toSpanOp.obj a) (b := toSpanOp.obj b)
        (m := ⟨S.unop⟩) (n := ⟨T.unop⟩)
        ⟨(FramedHom.globularEquiv T.unop S.unop).symm α.unop⟩).hom = α.unop.hom.unop
      simp only [PrelaxDoubleFunctor.mapGlobular_def, cast_hom]
      rfl))

end TauCeti.CospanDbl
