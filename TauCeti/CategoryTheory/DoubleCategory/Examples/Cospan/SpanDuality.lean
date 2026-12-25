/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Cospans and the tight opposite of spans

Cospans in a category correspond to spans in its opposite category. On arbitrary framed
cells this reverses tight composition, so the target double category is the tight opposite
of the span double category. The mutually inverse prelax double functors `toSpanOpPrelax`
and `ofSpanOpPrelax` identify the tight categories, loose arrows and all framed cells,
independently of the choices of pushouts and pullbacks. Their induced isomorphism of
categories of loose arrows commutes strictly with the source–target functors.

Using the canonical pullback–pushout apex isomorphism `compApexIso`, built through
Mathlib's `SpanBicat` projection and lifting API (`πₗ`, `πᵣ`, `compLiftApex`), these
prelax functors upgrade to strictly mutually inverse normal pseudo double functors
`toSpanOp` and `ofSpanOp` between `CospanDbl C` and `(SpanDbl Cᵒᵖ)ᵒᵖ`. This yields strict
inverse laws in `DblCat` (`toSpanOp_comp_ofSpanOp`, `ofSpanOp_comp_toSpanOp`), strict
inverse pseudofunctors on `LooseBicat`, and the adjoint equivalence `spanOpEquivalence`
with equality unit and counit.

Because `CospanDbl C` chooses loose composition apexes via `Limits.pushout` in `C` while
`SpanDbl Cᵒᵖ` chooses them via `SpanBicat` pullbacks in `Cᵒᵖ`, those apexes agree up to
the canonical globular isomorphism `compApexIso` rather than equality, so the isomorphism
lives in `DblCat` (mutually inverse normal pseudo double functors) rather than as a
`PseudoDoubleIso` of strict pseudo double functors.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories 26 (2012), no. 26, 729–742, Example 2.7 and §3.
-/

public section

namespace TauCeti.CospanDbl

open CategoryTheory Opposite PseudoDoubleCategoryStruct

universe u v

variable {C : Type u} [Category.{v} C] [Limits.HasPushouts C]

/-- The prelax double functor from cospans to the tight opposite of spans over the opposite
category. It sends each underlying object to its opposite, applies `op` to tight arrows
and cell apex maps, and sends loose arrows by `Cospan.toSpanOp`. -/
-- The body computes because the object and loose-arrow maps determine dependent cell boundaries.
@[expose]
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
@[expose]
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

/-! ### Canonical pullback–pushout apex isomorphism -/

section PseudoEquivalence

open Limits Span
open scoped PseudoDoubleCategoryStruct _root_.CategoryTheory.Bicategory

/-- Canonical isomorphism in `Cᵒᵖ` between the pullback apex of the composite span
`m.toSpanOp ≫ n.toSpanOp` and the opposite of the pushout apex of `m.comp n`, built through
the `SpanBicat` projection and lifting API independently of how pullbacks are chosen. -/
noncomputable def compApexIso {a b c : C} (m : Cospan a b) (n : Cospan b c) :
    (@CategoryStruct.comp (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a⟩ ⟨op b⟩ ⟨op c⟩
      m.toSpanOp n.toSpanOp).apex ≅ op (pushout m.right n.left) where
  hom :=
    (pushout.desc
      (SpanBicat.πₗ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp).unop
      (SpanBicat.πᵣ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp).unop
      (by
        simpa only [Cospan.toSpanOp_r, Cospan.toSpanOp_l, unop_comp, Quiver.Hom.unop_op] using
          congrArg Quiver.Hom.unop
            (SpanBicat.comp_comm (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩)
              m.toSpanOp n.toSpanOp))).op
  inv :=
    SpanBicat.compLiftApex (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩)
      (S₁ := m.toSpanOp) (S₂ := n.toSpanOp)
      (pushout.inl m.right n.left).op
      (pushout.inr m.right n.left).op
      (by
        simpa only [Cospan.toSpanOp_r, Cospan.toSpanOp_l, op_comp] using
          congrArg Quiver.Hom.op (pushout.condition (f := m.right) (g := n.left)))
  hom_inv_id := by
    apply SpanBicat.comp_hom_ext_apex (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩)
    · simp only [Category.assoc, SpanBicat.compLiftApex_πₗ, Category.id_comp, ← op_comp,
        pushout.inl_desc, Quiver.Hom.op_unop]
    · simp only [Category.assoc, SpanBicat.compLiftApex_πᵣ, Category.id_comp, ← op_comp,
        pushout.inr_desc, Quiver.Hom.op_unop]
  inv_hom_id := by
    have hₘ : (pushout.inl m.right n.left).op ≫ m.toSpanOp.r =
        (pushout.inr m.right n.left).op ≫ n.toSpanOp.l := by
      simpa only [Cospan.toSpanOp_r, Cospan.toSpanOp_l, op_comp] using
        congrArg Quiver.Hom.op (pushout.condition (f := m.right) (g := n.left))
    apply Quiver.Hom.unop_inj
    apply pushout.hom_ext
    · rw [unop_comp, ← Category.assoc, unop_id, Quiver.Hom.unop_op, pushout.inl_desc,
        ← unop_comp, SpanBicat.compLiftApex_πₗ _ _ hₘ, Quiver.Hom.unop_op]
      exact (Category.comp_id _).symm
    · rw [unop_comp, ← Category.assoc, unop_id, Quiver.Hom.unop_op, pushout.inr_desc,
        ← unop_comp, SpanBicat.compLiftApex_πᵣ _ _ hₘ, Quiver.Hom.unop_op]
      exact (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem compApexIso_inv_πₗ {a b c : C} (m : Cospan a b) (n : Cospan b c) :
    (compApexIso m n).inv ≫
        SpanBicat.πₗ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp =
      (pushout.inl m.right n.left).op := by
  simp [compApexIso]

@[reassoc (attr := simp)]
theorem compApexIso_inv_πᵣ {a b c : C} (m : Cospan a b) (n : Cospan b c) :
    (compApexIso m n).inv ≫
        SpanBicat.πᵣ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp =
      (pushout.inr m.right n.left).op := by
  simp [compApexIso]

@[reassoc (attr := simp)]
theorem inl_compApexIso_hom_unop {a b c : C} (m : Cospan a b) (n : Cospan b c) :
    pushout.inl m.right n.left ≫ (compApexIso m n).hom.unop =
      (SpanBicat.πₗ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp).unop := by
  simp [compApexIso]

@[reassoc (attr := simp)]
theorem inr_compApexIso_hom_unop {a b c : C} (m : Cospan a b) (n : Cospan b c) :
    pushout.inr m.right n.left ≫ (compApexIso m n).hom.unop =
      (SpanBicat.πᵣ (X := ⟨op a⟩) (Y := ⟨op b⟩) (Z := ⟨op c⟩) m.toSpanOp n.toSpanOp).unop := by
  simp [compApexIso]

/-! ### Forward normal pseudo double functor `toSpanOp` -/

private theorem toSpanOp_looseComp_l {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n).unop.l =
      SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp ≫ m.left.op :=
  SpanBicat.comp_l (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp

private theorem toSpanOp_looseComp_r {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n).unop.r =
      SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp ≫ n.right.op :=
  SpanBicat.comp_r (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩) m.toSpanOp n.toSpanOp

private noncomputable def toSpanOpMapUnit (a : CospanDbl C) :
    GlobularIso (looseId (toSpanOpPrelax.obj a)) (toSpanOpPrelax.mapLoose (looseId a)) :=
  CellIso.refl _

private noncomputable def toSpanOpMapComp {a b c : CospanDbl C}
    (m : Loose a b) (n : Loose b c) :
    GlobularIso (toSpanOpPrelax.mapLoose m ⊙ toSpanOpPrelax.mapLoose n)
      (toSpanOpPrelax.mapLoose (m ⊙ n)) where
  hom :=
    ⟨{ hom := (compApexIso m n).inv
       hom_l := by
         rw [toSpanOp_looseComp_l]
         calc (compApexIso m n).inv ≫
               SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                 m.toSpanOp n.toSpanOp ≫ m.left.op
             = (pushout.inl m.right n.left).op ≫ m.left.op := compApexIso_inv_πₗ_assoc m n _
           _ = (m.left ≫ pushout.inl m.right n.left).op := op_comp.symm
           _ = (m.left ≫ pushout.inl m.right n.left).op ≫ 𝟙 (op a.obj) := (Category.comp_id _).symm
       hom_r := by
         rw [toSpanOp_looseComp_r]
         calc (compApexIso m n).inv ≫
               SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
                 m.toSpanOp n.toSpanOp ≫ n.right.op
             = (pushout.inr m.right n.left).op ≫ n.right.op := compApexIso_inv_πᵣ_assoc m n _
           _ = (n.right ≫ pushout.inr m.right n.left).op := op_comp.symm
           _ = (n.right ≫ pushout.inr m.right n.left).op ≫ 𝟙 (op c.obj) :=
                 (Category.comp_id _).symm }⟩
  inv :=
    ⟨{ hom := (compApexIso m n).hom
       hom_l := Quiver.Hom.unop_inj (by
         rw [toSpanOp_looseComp_l]
         dsimp only [toSpanOpPrelax, Cospan.toSpanOp, Iso.refl_inv]
         rw [looseComp_left, op_comp, unop_comp, unop_comp, Quiver.Hom.unop_op,
           Quiver.Hom.unop_op, Category.assoc, inl_compApexIso_hom_unop]
         exact (Category.id_comp _).symm)
       hom_r := Quiver.Hom.unop_inj (by
         rw [toSpanOp_looseComp_r]
         dsimp only [toSpanOpPrelax, Cospan.toSpanOp, Iso.refl_inv]
         rw [looseComp_right, op_comp, unop_comp, unop_comp, Quiver.Hom.unop_op,
           Quiver.Hom.unop_op, Category.assoc, inr_compApexIso_hom_unop]
         exact (Category.id_comp _).symm) }⟩
  hom_inv_id := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    exact (compApexIso m n).hom_inv_id
  inv_hom_id := by
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    exact (compApexIso m n).inv_hom_id

private theorem toSpanOp_mapUnit_naturality {a c : CospanDbl C} (f : a ⟶ c) :
    vcomp (unitCell (toSpanOpPrelax.map f)) (toSpanOpMapUnit c).hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (toSpanOpMapUnit a).hom (toSpanOpPrelax.mapCell (unitCell f))
        (Category.id_comp _) (Category.id_comp _) := by
  apply TightOp.cell_ext
  apply SpanDbl.cell_ext
  rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom]
  simp only [toSpanOpMapUnit, CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
    TightOp.unop_unitCell, SpanDbl.unitCell_hom, toSpanOpPrelax_mapCell, toSpanOpPrelax_map,
    unitCell_hom]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem toSpanOp_mapComp_naturality {a b c a' b' c' : CospanDbl C}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    vcomp (hcomp (toSpanOpPrelax.mapCell α) (toSpanOpPrelax.mapCell β))
        (toSpanOpMapComp n n').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (toSpanOpMapComp m m').hom (toSpanOpPrelax.mapCell (hcomp α β))
        (Category.id_comp _) (Category.id_comp _) := by
  apply TightOp.cell_ext
  apply SpanDbl.cell_ext
  rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom,
    TightOp.unop_hcomp]
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
  · dsimp only [toSpanOpPrelax, toSpanOpMapComp]
    simp [← op_comp]
  · dsimp only [toSpanOpPrelax, toSpanOpMapComp]
    simp [← op_comp]

private theorem toSpanOp_hR_πₗ {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    let m' : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩ := m.toSpanOp
    let n' : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩ := n.toSpanOp
    let p' : (⟨op c.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩ := p.toSpanOp
    FramedHom.hom (hcomp (toSpanOpMapComp m n).hom.unop
        (cellId (toSpanOpPrelax.mapLoose p).unop)) ≫ SpanBicat.πₗ (m' ≫ n') p' =
      SpanBicat.πₗ (m ⊙ n).toSpanOp p' ≫ (compApexIso m n).inv :=
  SpanDbl.hcomp_hom_πₗ _ _

private theorem toSpanOp_hL_πᵣ {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    let m' : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩ := m.toSpanOp
    let n' : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩ := n.toSpanOp
    let p' : (⟨op c.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩ := p.toSpanOp
    FramedHom.hom (hcomp (cellId (toSpanOpPrelax.mapLoose m).unop)
        (toSpanOpMapComp n p).hom.unop) ≫ SpanBicat.πᵣ m' (n' ≫ p') =
      SpanBicat.πᵣ m' (n ⊙ p).toSpanOp ≫ (compApexIso n p).inv :=
  SpanDbl.hcomp_hom_πᵣ _ _

private theorem toSpanOp_mapComp_assoc {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp (Globular.whiskerRight (toSpanOpMapComp m n).hom (toSpanOpPrelax.mapLoose p))
        (Globular.comp (toSpanOpMapComp (m ⊙ n) p).hom
          (toSpanOpPrelax.mapGlobular (associator m n p))) =
      Globular.comp (associator (toSpanOpPrelax.mapLoose m) (toSpanOpPrelax.mapLoose n)
          (toSpanOpPrelax.mapLoose p))
        (Globular.comp (Globular.whiskerLeft (toSpanOpPrelax.mapLoose m)
            (toSpanOpMapComp n p).hom)
          (toSpanOpMapComp m (n ⊙ p)).hom) := by
  apply TightOp.cell_ext; apply SpanDbl.cell_ext
  simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_vcomp, TightOp.unop_hcomp,
    TightOp.unop_cellId, TightOp.unop_cast, TightOp.unop_associator, SpanDbl.vcomp_hom,
    SpanDbl.cell_cast_hom, SpanDbl.associatorInv_hom, toSpanOpPrelax_mapCell]
  let m' : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩ := m.toSpanOp
  let n' : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩ := n.toSpanOp
  let p' : (⟨op c.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩ := p.toSpanOp
  let hR : ((m ⊙ n).toSpanOp ≫ p').apex ⟶ ((m' ≫ n') ≫ p').apex :=
    FramedHom.hom (hcomp (toSpanOpMapComp m n).hom.unop (cellId (toSpanOpPrelax.mapLoose p).unop))
  let hL : (m' ≫ (n ⊙ p).toSpanOp).apex ⟶ (m' ≫ (n' ≫ p')).apex :=
    FramedHom.hom (hcomp (cellId (toSpanOpPrelax.mapLoose m).unop) (toSpanOpMapComp n p).hom.unop)
  have hR_πₗ : hR ≫ SpanBicat.πₗ (m' ≫ n') p' =
      SpanBicat.πₗ (m ⊙ n).toSpanOp p' ≫ (compApexIso m n).inv := toSpanOp_hR_πₗ m n p
  have hL_πᵣ : hL ≫ SpanBicat.πᵣ m' (n' ≫ p') =
      SpanBicat.πᵣ m' (n ⊙ p).toSpanOp ≫ (compApexIso n p).inv := toSpanOp_hL_πᵣ m n p
  have hR_πᵣ : hR ≫ SpanBicat.πᵣ (m' ≫ n') p' = SpanBicat.πᵣ (m ⊙ n).toSpanOp p' :=
    (SpanDbl.hcomp_hom_πᵣ _ _).trans (Category.comp_id _)
  have hL_πₗ : hL ≫ SpanBicat.πₗ m' (n' ≫ p') = SpanBicat.πₗ m' (n ⊙ p).toSpanOp :=
    (SpanDbl.hcomp_hom_πₗ _ _).trans (Category.comp_id _)
  change ((associator m n p).hom.op ≫ (compApexIso (m ⊙ n) p).inv) ≫ hR =
    ((compApexIso m (n ⊙ p)).inv ≫ hL) ≫ (@CategoryTheory.Bicategory.associator
      (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩ ⟨op c.obj⟩ ⟨op d.obj⟩ m' n' p').inv.hom
  apply SpanBicat.comp_hom_ext_apex (S₁ := m' ≫ n') (S₂ := p')
  · apply SpanBicat.comp_hom_ext_apex (S₁ := m') (S₂ := n')
    · simp only [Category.assoc]
      rw [← Category.assoc hR, hR_πₗ, Category.assoc, compApexIso_inv_πₗ m n,
        compApexIso_inv_πₗ_assoc (m ⊙ n) p, ← op_comp, ← op_comp, associator_hom, Category.assoc,
        pushout.inl_desc, pushout.inl_desc, SpanBicat.associator_inv_hom_πₗ_πₗ m' n' p', hL_πₗ,
        compApexIso_inv_πₗ m (n ⊙ p)]
    · simp only [Category.assoc]
      rw [← Category.assoc hR, hR_πₗ, Category.assoc, compApexIso_inv_πᵣ m n,
        compApexIso_inv_πₗ_assoc (m ⊙ n) p, ← op_comp, ← op_comp, associator_hom, Category.assoc,
        pushout.inl_desc, pushout.inr_desc, SpanBicat.associator_inv_hom_πₗ_πᵣ m' n' p',
        ← Category.assoc hL, hL_πᵣ, Category.assoc, compApexIso_inv_πₗ n p,
        compApexIso_inv_πᵣ_assoc m (n ⊙ p), op_comp]
  · simp only [Category.assoc]
    rw [hR_πᵣ, compApexIso_inv_πᵣ (m ⊙ n) p, ← op_comp, associator_hom, pushout.inr_desc,
      SpanBicat.associator_inv_hom_πᵣ m' n' p', ← Category.assoc hL, hL_πᵣ, Category.assoc,
      compApexIso_inv_πᵣ n p, compApexIso_inv_πᵣ_assoc m (n ⊙ p), op_comp]

private theorem toSpanOp_mapUnit_left {a b : CospanDbl C} (m : Loose a b) :
    Globular.comp
        (Globular.whiskerRight (toSpanOpMapUnit a).hom (toSpanOpPrelax.mapLoose m))
        (Globular.comp (toSpanOpMapComp (looseId a) m).hom
          (toSpanOpPrelax.mapGlobular (leftUnitor m))) =
      leftUnitor (toSpanOpPrelax.mapLoose m) := by
  apply TightOp.cell_ext; apply SpanDbl.cell_ext
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_vcomp,
    TightOp.unop_leftUnitor, TightOp.unop_cast, SpanDbl.vcomp_hom, SpanDbl.cell_cast_hom,
    SpanDbl.leftUnitorInv_hom, toSpanOpPrelax_mapCell, toSpanOpMapUnit, CellIso.refl_hom]
  let m' : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩ := m.toSpanOp
  let hW : ((looseId a).toSpanOp ≫ m').apex ⟶ (𝟙 (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ≫ m').apex :=
    (Globular.whiskerRight (cellId (looseId (toSpanOpPrelax.obj a)))
      (toSpanOpPrelax.mapLoose m)).unop.hom
  have hW_eq : hW = FramedHom.hom (hcomp (cellId (looseId (toSpanOpPrelax.obj a)).unop)
      (cellId (toSpanOpPrelax.mapLoose m).unop)) := by
    dsimp only [hW]
    rw [Globular.whiskerRight_def, TightOp.unop_hcomp, TightOp.unop_cellId, TightOp.unop_cellId]
  have hW_πₗ : hW ≫ SpanBicat.πₗ (𝟙 _) m' = SpanBicat.πₗ (looseId a).toSpanOp m' :=
    (congrArg (· ≫ _) hW_eq).trans ((SpanDbl.hcomp_hom_πₗ _ _).trans (Category.comp_id _))
  have hW_πᵣ : hW ≫ SpanBicat.πᵣ (𝟙 _) m' = SpanBicat.πᵣ (looseId a).toSpanOp m' :=
    (congrArg (· ≫ _) hW_eq).trans ((SpanDbl.hcomp_hom_πᵣ _ _).trans (Category.comp_id _))
  have hcₗ : (compApexIso (looseId a) m).inv ≫ SpanBicat.πₗ (looseId a).toSpanOp m' =
      (pushout.inl (looseId a).right m.left).op := compApexIso_inv_πₗ (looseId a) m
  have hcᵣ : (compApexIso (looseId a) m).inv ≫ SpanBicat.πᵣ (looseId a).toSpanOp m' =
      (pushout.inr (looseId a).right m.left).op := compApexIso_inv_πᵣ (looseId a) m
  change ((leftUnitor m).hom.op ≫ (compApexIso (looseId a) m).inv) ≫ hW =
    (@CategoryTheory.Bicategory.leftUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩ m').inv.hom
  apply SpanBicat.comp_hom_ext_apex (S₁ := 𝟙 _) (S₂ := m')
  · rw [Category.assoc, Category.assoc, hW_πₗ, hcₗ, ← op_comp, leftUnitor_hom, pushout.inl_desc]
    exact (SpanBicat.leftUnitor_inv_hom_πₗ m').symm
  · rw [Category.assoc, Category.assoc, hW_πᵣ, hcᵣ, ← op_comp, leftUnitor_hom, pushout.inr_desc,
      op_id]
    exact (SpanBicat.leftUnitor_inv_hom_πᵣ m').symm

private theorem toSpanOp_mapUnit_right {a b : CospanDbl C} (m : Loose a b) :
    Globular.comp
        (Globular.whiskerLeft (toSpanOpPrelax.mapLoose m) (toSpanOpMapUnit b).hom)
        (Globular.comp (toSpanOpMapComp m (looseId b)).hom
          (toSpanOpPrelax.mapGlobular (rightUnitor m))) =
      rightUnitor (toSpanOpPrelax.mapLoose m) := by
  apply TightOp.cell_ext; apply SpanDbl.cell_ext
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_vcomp,
    TightOp.unop_rightUnitor, TightOp.unop_cast, SpanDbl.vcomp_hom, SpanDbl.cell_cast_hom,
    SpanDbl.rightUnitorInv_hom, toSpanOpPrelax_mapCell, toSpanOpMapUnit, CellIso.refl_hom]
  let m' : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op b.obj⟩ := m.toSpanOp
  let hW : (m' ≫ (looseId b).toSpanOp).apex ⟶ (m' ≫ 𝟙 (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)).apex :=
    (Globular.whiskerLeft (toSpanOpPrelax.mapLoose m)
      (cellId (looseId (toSpanOpPrelax.obj b)))).unop.hom
  have hW_eq : hW = FramedHom.hom (hcomp (cellId (toSpanOpPrelax.mapLoose m).unop)
      (cellId (looseId (toSpanOpPrelax.obj b)).unop)) := by
    dsimp only [hW]
    rw [Globular.whiskerLeft_def, TightOp.unop_hcomp, TightOp.unop_cellId, TightOp.unop_cellId]
  have hW_πₗ : hW ≫ SpanBicat.πₗ m' (𝟙 _) = SpanBicat.πₗ m' (looseId b).toSpanOp :=
    (congrArg (· ≫ _) hW_eq).trans ((SpanDbl.hcomp_hom_πₗ _ _).trans (Category.comp_id _))
  have hW_πᵣ : hW ≫ SpanBicat.πᵣ m' (𝟙 _) = SpanBicat.πᵣ m' (looseId b).toSpanOp :=
    (congrArg (· ≫ _) hW_eq).trans ((SpanDbl.hcomp_hom_πᵣ _ _).trans (Category.comp_id _))
  have hcₗ : (compApexIso m (looseId b)).inv ≫ SpanBicat.πₗ m' (looseId b).toSpanOp =
      (pushout.inl m.right (looseId b).left).op := compApexIso_inv_πₗ m (looseId b)
  have hcᵣ : (compApexIso m (looseId b)).inv ≫ SpanBicat.πᵣ m' (looseId b).toSpanOp =
      (pushout.inr m.right (looseId b).left).op := compApexIso_inv_πᵣ m (looseId b)
  change ((rightUnitor m).hom.op ≫ (compApexIso m (looseId b)).inv) ≫ hW =
    (@CategoryTheory.Bicategory.rightUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩ m').inv.hom
  apply SpanBicat.comp_hom_ext_apex (S₁ := m') (S₂ := 𝟙 _)
  · rw [Category.assoc, Category.assoc, hW_πₗ, hcₗ, ← op_comp, rightUnitor_hom, pushout.inl_desc,
      op_id]
    exact (SpanBicat.rightUnitor_inv_hom_πₗ m').symm
  · rw [Category.assoc, Category.assoc, hW_πᵣ, hcᵣ, ← op_comp, rightUnitor_hom, pushout.inr_desc]
    exact (SpanBicat.rightUnitor_inv_hom_πᵣ m').symm

/-- The normal pseudo double functor identifying `CospanDbl C` with `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
noncomputable def toSpanOp : PseudoDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  toPrelaxDoubleFunctor := toSpanOpPrelax
  mapUnit := toSpanOpMapUnit
  mapComp m n := toSpanOpMapComp m n
  mapUnit_naturality := toSpanOp_mapUnit_naturality
  mapComp_naturality := toSpanOp_mapComp_naturality
  mapComp_assoc := toSpanOp_mapComp_assoc
  mapUnit_left := toSpanOp_mapUnit_left
  mapUnit_right := toSpanOp_mapUnit_right

@[simp]
theorem toSpanOp_toPrelaxDoubleFunctor :
    (toSpanOp (C := C)).toPrelaxDoubleFunctor = toSpanOpPrelax := (rfl)

/-! ### Inverse normal pseudo double functor `ofSpanOp` -/

private noncomputable def ofSpanOpMapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    GlobularIso (looseId (ofSpanOpPrelax.obj a)) (ofSpanOpPrelax.mapLoose (looseId a)) :=
  CellIso.refl _

private noncomputable def ofSpanOpMapComp {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    GlobularIso (ofSpanOpPrelax.mapLoose S ⊙ ofSpanOpPrelax.mapLoose T)
      (ofSpanOpPrelax.mapLoose (S ⊙ T)) :=
  (ofSpanOpPrelax.mapGlobularIso
    (toSpanOpMapComp (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T))).symm

private theorem ofSpanOpMapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    (ofSpanOpMapComp S T).hom.hom =
      (compApexIso (Cospan.ofSpanOp S.unop) (Cospan.ofSpanOp T.unop)).hom.unop := by
  rw [ofSpanOpMapComp, CellIso.symm_hom, PrelaxDoubleFunctor.mapGlobularIso_inv,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell]
  rfl

private theorem ofSpanOp_mapUnit_naturality {a c : (SpanDbl Cᵒᵖ)ᵒᵖ} (f : a ⟶ c) :
    vcomp (unitCell (ofSpanOpPrelax.map f)) (ofSpanOpMapUnit c).hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofSpanOpMapUnit a).hom (ofSpanOpPrelax.mapCell (unitCell f))
        (Category.id_comp _) (Category.id_comp _) := by
  apply cell_ext
  rw [vcomp_hom, vcomp_hom]
  simp only [ofSpanOpMapUnit, CellIso.refl_hom, unitCell_hom, cellId_hom,
    ofSpanOpPrelax_mapCell, ofSpanOpPrelax_map, TightOp.unop_unitCell, SpanDbl.unitCell_hom]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem inl_ofSpanOpMapComp_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    pushout.inl (ofSpanOpPrelax.mapLoose S).right (ofSpanOpPrelax.mapLoose T).left ≫
        (ofSpanOpMapComp S T).hom.hom =
      (SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S.unop T.unop).unop := by
  rw [ofSpanOpMapComp_hom_hom]
  exact inl_compApexIso_hom_unop (Cospan.ofSpanOp S.unop) (Cospan.ofSpanOp T.unop)

private theorem inr_ofSpanOpMapComp_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) :
    pushout.inr (ofSpanOpPrelax.mapLoose S).right (ofSpanOpPrelax.mapLoose T).left ≫
        (ofSpanOpMapComp S T).hom.hom =
      (SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S.unop T.unop).unop := by
  rw [ofSpanOpMapComp_hom_hom]
  exact inr_compApexIso_hom_unop (Cospan.ofSpanOp S.unop) (Cospan.ofSpanOp T.unop)

private theorem ofSpanOp_mapComp_naturality {a b c a' b' c' : (SpanDbl Cᵒᵖ)ᵒᵖ}
    {S : Loose a b} {S' : Loose b c} {T : Loose a' b'} {T' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell S T f g)
    (β : PseudoDoubleCategoryStruct.Cell S' T' g h) :
    vcomp (hcomp (ofSpanOpPrelax.mapCell α) (ofSpanOpPrelax.mapCell β))
        (ofSpanOpMapComp T T').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofSpanOpMapComp S S').hom (ofSpanOpPrelax.mapCell (hcomp α β))
        (Category.id_comp _) (Category.id_comp _) := by
  apply cell_ext
  apply pushout.hom_ext
  · rw [vcomp_hom, vcomp_hom, ← Category.assoc, hcomp_hom, pushout.inl_desc, Category.assoc,
      inl_ofSpanOpMapComp_hom, ← Category.assoc, inl_ofSpanOpMapComp_hom,
      ofSpanOpPrelax_mapCell, ofSpanOpPrelax_mapCell]
    exact (unop_comp ..).symm.trans
      ((congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πₗ α.unop β.unop).symm).trans
        (unop_comp ..))
  · rw [vcomp_hom, vcomp_hom, ← Category.assoc, hcomp_hom, pushout.inr_desc, Category.assoc,
      inr_ofSpanOpMapComp_hom, ← Category.assoc, inr_ofSpanOpMapComp_hom,
      ofSpanOpPrelax_mapCell, ofSpanOpPrelax_mapCell]
    exact (unop_comp ..).symm.trans
      ((congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πᵣ α.unop β.unop).symm).trans
        (unop_comp ..))

private theorem ofSpanOp_mapComp_hR_inl {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) (U : Loose c d) :
    let s : Cospan a.unop.of.unop b.unop.of.unop := Cospan.ofSpanOp S.unop
    let t : Cospan b.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp T.unop
    let u : Cospan c.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp U.unop
    let st : Cospan a.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp (S ⊙ T).unop
    let S' : (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨b.unop.of⟩ := s.toSpanOp
    let T' : (⟨b.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨c.unop.of⟩ := t.toSpanOp
    let U' : (⟨c.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨d.unop.of⟩ := u.toSpanOp
    let α := (@CategoryTheory.Bicategory.associator (SpanBicat Cᵒᵖ ⊤ ⊤) _
      ⟨a.unop.of⟩ ⟨b.unop.of⟩ ⟨c.unop.of⟩ ⟨d.unop.of⟩ S' T' U').inv.hom.unop
    pushout.inl (s.comp t).right u.left ≫
        (hcomp (ofSpanOpMapComp S T).hom (cellId (ofSpanOpPrelax.mapLoose U))).hom ≫
        (compApexIso st u).hom.unop ≫ α =
      (compApexIso s t).hom.unop ≫ (SpanBicat.πₗ (S' ≫ T') U').unop ≫ α := by
  intro s t u st S' T' U' α
  have h : pushout.inl (s.comp t).right u.left ≫
        (hcomp (ofSpanOpMapComp S T).hom (cellId (ofSpanOpPrelax.mapLoose U))).hom ≫
        (compApexIso st u).hom.unop =
      (compApexIso s t).hom.unop ≫ (SpanBicat.πₗ (S' ≫ T') U').unop :=
    ((Category.assoc ..).symm.trans
        (congrArg (· ≫ (compApexIso st u).hom.unop)
          ((pushout.inl_desc ..).trans (congrArg (· ≫ _) (ofSpanOpMapComp_hom_hom S T))))).trans
      ((Category.assoc ..).trans (congrArg _ (inl_compApexIso_hom_unop st u)))
  exact (congrArg (pushout.inl (s.comp t).right u.left ≫ ·) (Category.assoc ..).symm).trans
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ α) h).trans (Category.assoc ..)))

private theorem ofSpanOp_mapComp_hR_inr {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) (U : Loose c d) :
    let s : Cospan a.unop.of.unop b.unop.of.unop := Cospan.ofSpanOp S.unop
    let t : Cospan b.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp T.unop
    let u : Cospan c.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp U.unop
    let st : Cospan a.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp (S ⊙ T).unop
    let S' : (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨b.unop.of⟩ := s.toSpanOp
    let T' : (⟨b.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨c.unop.of⟩ := t.toSpanOp
    let U' : (⟨c.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨d.unop.of⟩ := u.toSpanOp
    let α := (@CategoryTheory.Bicategory.associator (SpanBicat Cᵒᵖ ⊤ ⊤) _
      ⟨a.unop.of⟩ ⟨b.unop.of⟩ ⟨c.unop.of⟩ ⟨d.unop.of⟩ S' T' U').inv.hom.unop
    pushout.inr (s.comp t).right u.left ≫
        (hcomp (ofSpanOpMapComp S T).hom (cellId (ofSpanOpPrelax.mapLoose U))).hom ≫
        (compApexIso st u).hom.unop ≫ α =
      (SpanBicat.πᵣ (S' ≫ T') U').unop ≫ α := by
  intro s t u st S' T' U' α
  have h : pushout.inr (s.comp t).right u.left ≫
        (hcomp (ofSpanOpMapComp S T).hom (cellId (ofSpanOpPrelax.mapLoose U))).hom ≫
        (compApexIso st u).hom.unop =
      (SpanBicat.πᵣ (S' ≫ T') U').unop :=
    ((Category.assoc ..).symm.trans
        (congrArg (· ≫ _) ((pushout.inr_desc ..).trans (Category.id_comp _)))).trans
      (inr_compApexIso_hom_unop st u)
  exact (congrArg (pushout.inr (s.comp t).right u.left ≫ ·) (Category.assoc ..).symm).trans
    ((Category.assoc ..).symm.trans (congrArg (· ≫ α) h))

private theorem ofSpanOp_mapComp_hL_inl {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) (U : Loose c d) :
    let s : Cospan a.unop.of.unop b.unop.of.unop := Cospan.ofSpanOp S.unop
    let t : Cospan b.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp T.unop
    let u : Cospan c.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp U.unop
    let tu : Cospan b.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp (T ⊙ U).unop
    let S' : (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨b.unop.of⟩ := s.toSpanOp
    let T' : (⟨b.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨c.unop.of⟩ := t.toSpanOp
    let U' : (⟨c.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨d.unop.of⟩ := u.toSpanOp
    pushout.inl s.right (t.comp u).left ≫
        (hcomp (cellId (ofSpanOpPrelax.mapLoose S)) (ofSpanOpMapComp T U).hom).hom ≫
        (compApexIso s tu).hom.unop =
      (SpanBicat.πₗ S' (T' ≫ U')).unop := by
  intro s t u tu S' T' U'
  exact ((Category.assoc ..).symm.trans
      (congrArg (· ≫ _) ((pushout.inl_desc ..).trans (Category.id_comp _)))).trans
    (inl_compApexIso_hom_unop s tu)

private theorem ofSpanOp_mapComp_hL_inr {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) (U : Loose c d) :
    let s : Cospan a.unop.of.unop b.unop.of.unop := Cospan.ofSpanOp S.unop
    let t : Cospan b.unop.of.unop c.unop.of.unop := Cospan.ofSpanOp T.unop
    let u : Cospan c.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp U.unop
    let tu : Cospan b.unop.of.unop d.unop.of.unop := Cospan.ofSpanOp (T ⊙ U).unop
    let S' : (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨b.unop.of⟩ := s.toSpanOp
    let T' : (⟨b.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨c.unop.of⟩ := t.toSpanOp
    let U' : (⟨c.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨d.unop.of⟩ := u.toSpanOp
    pushout.inr s.right (t.comp u).left ≫
        (hcomp (cellId (ofSpanOpPrelax.mapLoose S)) (ofSpanOpMapComp T U).hom).hom ≫
        (compApexIso s tu).hom.unop =
      (compApexIso t u).hom.unop ≫ (SpanBicat.πᵣ S' (T' ≫ U')).unop := by
  intro s t u tu S' T' U'
  exact ((Category.assoc ..).symm.trans
      (congrArg (· ≫ (compApexIso s tu).hom.unop)
        ((pushout.inr_desc ..).trans (congrArg (· ≫ _) (ofSpanOpMapComp_hom_hom T U))))).trans
    ((Category.assoc ..).trans (congrArg _ (inr_compApexIso_hom_unop s tu)))

private theorem ofSpanOp_mapComp_assoc {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S : Loose a b) (T : Loose b c) (U : Loose c d) :
    Globular.comp (Globular.whiskerRight (ofSpanOpMapComp S T).hom (ofSpanOpPrelax.mapLoose U))
        (Globular.comp (ofSpanOpMapComp (S ⊙ T) U).hom
          (ofSpanOpPrelax.mapGlobular (associator S T U))) =
      Globular.comp (associator (ofSpanOpPrelax.mapLoose S) (ofSpanOpPrelax.mapLoose T)
          (ofSpanOpPrelax.mapLoose U))
        (Globular.comp (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose S)
            (ofSpanOpMapComp T U).hom)
          (ofSpanOpMapComp S (T ⊙ U)).hom) := by
  apply cell_ext
  simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    PrelaxDoubleFunctor.mapGlobular_def, vcomp_hom, cast_hom, ofSpanOpMapComp_hom_hom,
    ofSpanOpPrelax_mapCell, TightOp.unop_associator, SpanDbl.associatorInv_hom]
  let s : Loose (CospanDbl.mk a.unop.of.unop) ⟨b.unop.of.unop⟩ := Cospan.ofSpanOp S.unop
  let t : Loose (CospanDbl.mk b.unop.of.unop) ⟨c.unop.of.unop⟩ := Cospan.ofSpanOp T.unop
  let u : Loose (CospanDbl.mk c.unop.of.unop) ⟨d.unop.of.unop⟩ := Cospan.ofSpanOp U.unop
  let st : Loose (CospanDbl.mk a.unop.of.unop) ⟨c.unop.of.unop⟩ := Cospan.ofSpanOp (S ⊙ T).unop
  let tu : Loose (CospanDbl.mk b.unop.of.unop) ⟨d.unop.of.unop⟩ := Cospan.ofSpanOp (T ⊙ U).unop
  let S' : (⟨a.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨b.unop.of⟩ := s.toSpanOp
  let T' : (⟨b.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨c.unop.of⟩ := t.toSpanOp
  let U' : (⟨c.unop.of⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨d.unop.of⟩ := u.toSpanOp
  let hR : pushout (s ⊙ t).right u.left ⟶ pushout st.right u.left :=
    (hcomp (ofSpanOpMapComp S T).hom (cellId (ofSpanOpPrelax.mapLoose U))).hom
  let hL : pushout s.right (t ⊙ u).left ⟶ pushout s.right tu.left :=
    (hcomp (cellId (ofSpanOpPrelax.mapLoose S)) (ofSpanOpMapComp T U).hom).hom
  let α := (@CategoryTheory.Bicategory.associator (SpanBicat Cᵒᵖ ⊤ ⊤) _
    ⟨a.unop.of⟩ ⟨b.unop.of⟩ ⟨c.unop.of⟩ ⟨d.unop.of⟩ S' T' U').inv.hom.unop
  have hR_inl : pushout.inl (s ⊙ t).right u.left ≫ hR ≫ (compApexIso st u).hom.unop ≫ α =
      (compApexIso s t).hom.unop ≫ (SpanBicat.πₗ (S' ≫ T') U').unop ≫ α :=
    ofSpanOp_mapComp_hR_inl S T U
  have hR_inr : pushout.inr (s ⊙ t).right u.left ≫ hR ≫ (compApexIso st u).hom.unop ≫ α =
      (SpanBicat.πᵣ (S' ≫ T') U').unop ≫ α := ofSpanOp_mapComp_hR_inr S T U
  have hL_inl : pushout.inl s.right (t ⊙ u).left ≫ hL ≫ (compApexIso s tu).hom.unop =
      (SpanBicat.πₗ S' (T' ≫ U')).unop := ofSpanOp_mapComp_hL_inl S T U
  have hL_inr : pushout.inr s.right (t ⊙ u).left ≫ hL ≫ (compApexIso s tu).hom.unop =
      (compApexIso t u).hom.unop ≫ (SpanBicat.πᵣ S' (T' ≫ U')).unop :=
    ofSpanOp_mapComp_hL_inr S T U
  change hR ≫ (compApexIso st u).hom.unop ≫ α = (associator s t u).hom ≫ hL ≫
    (compApexIso s tu).hom.unop
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · rw [hR_inl, ← Category.assoc (pushout.inl s.right t.left), inl_compApexIso_hom_unop s t,
        ← unop_comp, ← unop_comp, Category.assoc, SpanBicat.associator_inv_hom_πₗ_πₗ S' T' U',
        ← Category.assoc (pushout.inl (s ⊙ t).right u.left),
        ← Category.assoc (pushout.inl s.right t.left), associator_hom, pushout.inl_desc,
        pushout.inl_desc, hL_inl]
    · rw [hR_inl, ← Category.assoc (pushout.inr s.right t.left), inr_compApexIso_hom_unop s t,
        ← unop_comp, ← unop_comp, Category.assoc, SpanBicat.associator_inv_hom_πₗ_πᵣ S' T' U',
        ← Category.assoc (pushout.inl (s ⊙ t).right u.left),
        ← Category.assoc (pushout.inr s.right t.left), associator_hom, pushout.inl_desc,
        pushout.inr_desc, Category.assoc, hL_inr, inl_compApexIso_hom_unop_assoc t u, ← unop_comp]
  · rw [hR_inr, ← unop_comp, SpanBicat.associator_inv_hom_πᵣ S' T' U',
      ← Category.assoc (pushout.inr (s ⊙ t).right u.left), associator_hom, pushout.inr_desc,
      Category.assoc, hL_inr, inr_compApexIso_hom_unop_assoc t u, ← unop_comp]

private theorem ofSpanOp_mapUnit_left {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) :
    Globular.comp
        (Globular.whiskerRight (ofSpanOpMapUnit a).hom (ofSpanOpPrelax.mapLoose S))
        (Globular.comp (ofSpanOpMapComp (looseId a) S).hom
          (ofSpanOpPrelax.mapGlobular (leftUnitor S))) =
      leftUnitor (ofSpanOpPrelax.mapLoose S) := by
  apply cell_ext
  simp only [Globular.comp_def, Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def,
    vcomp_hom, cast_hom, ofSpanOpMapComp_hom_hom, ofSpanOpPrelax_mapCell,
    TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom]
  let a' : CospanDbl C := ⟨a.unop.of.unop⟩
  let b' : CospanDbl C := ⟨b.unop.of.unop⟩
  let s : Loose a' b' := Cospan.ofSpanOp S.unop
  let hW : pushout (looseId a').right s.left ⟶ pushout (looseId a').right s.left :=
    (hcomp (ofSpanOpMapUnit a).hom (cellId (ofSpanOpPrelax.mapLoose S))).hom
  have hW_inl : pushout.inl (looseId a').right s.left ≫ hW =
      pushout.inl (looseId a').right s.left :=
    (pushout.inl_desc ..).trans
      ((congrArg (· ≫ _) (by rw [ofSpanOpMapUnit, CellIso.refl_hom, cellId_hom] :
        (ofSpanOpMapUnit a).hom.hom = 𝟙 _)).trans (Category.id_comp _))
  have hW_inr : pushout.inr (looseId a').right s.left ≫ hW =
      pushout.inr (looseId a').right s.left :=
    (pushout.inr_desc ..).trans (Category.id_comp _)
  have hcₗ : pushout.inl (looseId a').right s.left ≫ (compApexIso (looseId a') s).hom.unop =
      (SpanBicat.πₗ (𝟙 (⟨op a'.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) s.toSpanOp).unop :=
    inl_compApexIso_hom_unop (looseId a') s
  have hcᵣ : pushout.inr (looseId a').right s.left ≫ (compApexIso (looseId a') s).hom.unop =
      (SpanBicat.πᵣ (𝟙 (⟨op a'.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) s.toSpanOp).unop :=
    inr_compApexIso_hom_unop (looseId a') s
  change hW ≫ (compApexIso (looseId a') s).hom.unop ≫
      (@CategoryTheory.Bicategory.leftUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _
        ⟨op a'.obj⟩ ⟨op b'.obj⟩ s.toSpanOp).inv.hom.unop = (leftUnitor s).hom
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, hW_inl, hcₗ, ← unop_comp, leftUnitor_hom,
      pushout.inl_desc]
    exact congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πₗ s.toSpanOp)
  · rw [← Category.assoc, ← Category.assoc, hW_inr, hcᵣ, ← unop_comp, leftUnitor_hom,
      pushout.inr_desc]
    exact congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πᵣ s.toSpanOp)

private theorem ofSpanOp_mapUnit_right {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (S : Loose a b) :
    Globular.comp
        (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose S) (ofSpanOpMapUnit b).hom)
        (Globular.comp (ofSpanOpMapComp S (looseId b)).hom
          (ofSpanOpPrelax.mapGlobular (rightUnitor S))) =
      rightUnitor (ofSpanOpPrelax.mapLoose S) := by
  apply cell_ext
  simp only [Globular.comp_def, Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_def,
    vcomp_hom, cast_hom, ofSpanOpMapComp_hom_hom, ofSpanOpPrelax_mapCell,
    TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom]
  let a' : CospanDbl C := ⟨a.unop.of.unop⟩
  let b' : CospanDbl C := ⟨b.unop.of.unop⟩
  let s : Loose a' b' := Cospan.ofSpanOp S.unop
  let hW : pushout s.right (looseId b').left ⟶ pushout s.right (looseId b').left :=
    (hcomp (cellId (ofSpanOpPrelax.mapLoose S)) (ofSpanOpMapUnit b).hom).hom
  have hW_inl : pushout.inl s.right (looseId b').left ≫ hW =
      pushout.inl s.right (looseId b').left :=
    (pushout.inl_desc ..).trans (Category.id_comp _)
  have hW_inr : pushout.inr s.right (looseId b').left ≫ hW =
      pushout.inr s.right (looseId b').left :=
    (pushout.inr_desc ..).trans
      ((congrArg (· ≫ _) (by rw [ofSpanOpMapUnit, CellIso.refl_hom, cellId_hom] :
        (ofSpanOpMapUnit b).hom.hom = 𝟙 _)).trans (Category.id_comp _))
  have hcₗ : pushout.inl s.right (looseId b').left ≫ (compApexIso s (looseId b')).hom.unop =
      (SpanBicat.πₗ s.toSpanOp (𝟙 (⟨op b'.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).unop :=
    inl_compApexIso_hom_unop s (looseId b')
  have hcᵣ : pushout.inr s.right (looseId b').left ≫ (compApexIso s (looseId b')).hom.unop =
      (SpanBicat.πᵣ s.toSpanOp (𝟙 (⟨op b'.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))).unop :=
    inr_compApexIso_hom_unop s (looseId b')
  change hW ≫ (compApexIso s (looseId b')).hom.unop ≫
      (@CategoryTheory.Bicategory.rightUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _
        ⟨op a'.obj⟩ ⟨op b'.obj⟩ s.toSpanOp).inv.hom.unop = (rightUnitor s).hom
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, hW_inl, hcₗ, ← unop_comp, rightUnitor_hom,
      pushout.inl_desc]
    exact congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πₗ s.toSpanOp)
  · rw [← Category.assoc, ← Category.assoc, hW_inr, hcᵣ, ← unop_comp, rightUnitor_hom,
      pushout.inr_desc]
    exact congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πᵣ s.toSpanOp)

/-- The inverse normal pseudo double functor identifying `(SpanDbl Cᵒᵖ)ᵒᵖ` with `CospanDbl C`. -/
noncomputable def ofSpanOp : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) where
  toPrelaxDoubleFunctor := ofSpanOpPrelax
  mapUnit := ofSpanOpMapUnit
  mapComp S T := ofSpanOpMapComp S T
  mapUnit_naturality := ofSpanOp_mapUnit_naturality
  mapComp_naturality := ofSpanOp_mapComp_naturality
  mapComp_assoc := ofSpanOp_mapComp_assoc
  mapUnit_left := ofSpanOp_mapUnit_left
  mapUnit_right := ofSpanOp_mapUnit_right

@[simp]
theorem ofSpanOp_toPrelaxDoubleFunctor :
    (ofSpanOp (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

/-! ### Strict inverse laws and `DblCat` equivalence -/

/-- The composite `toSpanOp.comp ofSpanOp` is strictly equal to the identity pseudo double
functor on `CospanDbl C`. -/
@[simp]
theorem toSpanOp_comp_ofSpanOp :
    (toSpanOp (C := C)).comp ofSpanOp = PseudoDoubleFunctor.id (CospanDbl C) := by
  apply PseudoDoubleFunctor.hext toSpanOpPrelax_comp_ofSpanOpPrelax
  · intro a
    apply heq_of_eq
    apply CellIso.ext_hom
    apply cell_ext
    rw [PseudoDoubleFunctor.comp_mapUnit, PseudoDoubleFunctor.id_mapUnit, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def, vcomp_hom,
      cast_hom]
    simp only [toSpanOp, ofSpanOp, toSpanOpMapUnit, ofSpanOpMapUnit, CellIso.refl_hom, cellId_hom]
    exact Category.id_comp _
  · intro a b c m n
    apply heq_of_eq
    apply CellIso.ext_hom
    apply cell_ext
    rw [PseudoDoubleFunctor.comp_mapComp, PseudoDoubleFunctor.id_mapComp,
      CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
      PrelaxDoubleFunctor.mapGlobular_def, vcomp_hom, cast_hom]
    simp only [toSpanOp, ofSpanOp, CellIso.refl_hom, ofSpanOpPrelax_mapCell,
      ofSpanOpMapComp_hom_hom, cellId_hom]
    exact (unop_comp ..).symm.trans (congrArg Quiver.Hom.unop (compApexIso m n).inv_hom_id)

/-- The composite `ofSpanOp.comp toSpanOp` is strictly equal to the identity pseudo double
functor on `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_comp_toSpanOp :
    (ofSpanOp (C := C)).comp toSpanOp = PseudoDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ := by
  apply PseudoDoubleFunctor.hext ofSpanOpPrelax_comp_toSpanOpPrelax
  · intro a
    apply heq_of_eq
    apply CellIso.ext_hom
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    rw [PseudoDoubleFunctor.comp_mapUnit, PseudoDoubleFunctor.id_mapUnit, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobular_def,
      TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cast, SpanDbl.cell_cast_hom]
    simp only [toSpanOp, ofSpanOp, toSpanOpMapUnit, ofSpanOpMapUnit, CellIso.refl_hom,
      TightOp.unop_cellId, SpanDbl.cellId_hom]
    exact Category.id_comp _
  · intro a b c S T
    apply heq_of_eq
    apply CellIso.ext_hom
    apply TightOp.cell_ext
    apply SpanDbl.cell_ext
    rw [PseudoDoubleFunctor.comp_mapComp, PseudoDoubleFunctor.id_mapComp,
      CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_vcomp, SpanDbl.vcomp_hom,
      TightOp.unop_cast, SpanDbl.cell_cast_hom]
    simp only [toSpanOp, ofSpanOp, toSpanOpMapComp, CellIso.refl_hom,
      toSpanOpPrelax_mapCell, ofSpanOpMapComp_hom_hom,
      TightOp.unop_cellId, SpanDbl.cellId_hom]
    exact (compApexIso (Cospan.ofSpanOp S.unop) (Cospan.ofSpanOp T.unop)).hom_inv_id

/-- The induced pseudofunctors on loose bicategories compose strictly to the identity on
`LooseBicat (CospanDbl C)`. -/
@[simp]
theorem toSpanOp_toPseudofunctor_comp_ofSpanOp :
    (toSpanOp (C := C)).toPseudofunctor.comp ofSpanOp.toPseudofunctor =
      Pseudofunctor.id (LooseBicat (CospanDbl C)) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, toSpanOp_comp_ofSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

/-- The induced pseudofunctors on loose bicategories compose strictly to the identity on
`LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_toPseudofunctor_comp_toSpanOp :
    (ofSpanOp (C := C)).toPseudofunctor.comp toSpanOp.toPseudofunctor =
      Pseudofunctor.id (LooseBicat (SpanDbl Cᵒᵖ)ᵒᵖ) := by
  rw [← PseudoDoubleFunctor.comp_toPseudofunctor, ofSpanOp_comp_toSpanOp,
    PseudoDoubleFunctor.id_toPseudofunctor]

/-- The isomorphism between `CospanDbl C` and `(SpanDbl Cᵒᵖ)ᵒᵖ` in `DblCat`, packaged as an
adjoint equivalence with equality unit and counit. -/
-- Exposed so `hom` and `inv` compute in the dependent types of the unit and counit lemmas.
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
theorem spanOpEquivalence_hom : (spanOpEquivalence (C := C)).hom = toSpanOp := (rfl)

@[simp]
theorem spanOpEquivalence_inv : (spanOpEquivalence (C := C)).inv = ofSpanOp := (rfl)

@[simp]
theorem spanOpEquivalence_unit :
    (spanOpEquivalence (C := C)).unit = eqToIso toSpanOp_comp_ofSpanOp.symm := (rfl)

@[simp]
theorem spanOpEquivalence_counit :
    (spanOpEquivalence (C := C)).counit = eqToIso ofSpanOp_comp_toSpanOp := (rfl)

end PseudoEquivalence

end TauCeti.CospanDbl
