/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Inverse
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks

/-!
# Cospans and the tight opposite of spans

Cospans in a category `C` with pushouts correspond to spans in `Cᵒᵖ`. On arbitrary framed
cells this reverses tight composition, so the target pseudo double category is the tight
opposite `(SpanDbl Cᵒᵖ)ᵒᵖ` of the span double category.

The mutually inverse prelax double functors `toSpanOpPrelax` and `ofSpanOpPrelax` identify
the tight categories, loose arrows, and all framed cells strictly, independently of the
choices of pushouts and pullbacks. Their induced isomorphism of categories of loose arrows
(`looseArrowIsoSpanOp`) commutes strictly with the source–target functors.

Because pushouts in `C` and pullbacks in `Cᵒᵖ` are chosen independently, the two loose
compositions agree up to the canonical isomorphism `compApexIso` in `Cᵒᵖ` identifying the
pullback projections `πₗ` and `πᵣ` with `(pushout.inl _ _).op` and `(pushout.inr _ _).op`.
Endowing `toSpanOpPrelax` with identity unit comparisons (`CellIso.refl`) and composition
comparisons induced by `compApexIso` yields a pseudo double functor `toSpanOp`. Applying
`PseudoDoubleFunctor.ofPrelaxInverse` equips `ofSpanOpPrelax` with the strictly inverse
pseudo double functor structure `ofSpanOp`, yielding an adjoint equivalence
`spanOpEquivalence` in `DblCat` whose unit and counit are equality isomorphisms.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories 26 (2012), no. 26, 729–742, Example 2.7 and §3.
-/

public section

namespace TauCeti.CospanDbl

open CategoryTheory CategoryTheory.Span Opposite PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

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

/-! ### Pseudo double functor structure and isomorphism in `DblCat` -/

/-- Canonical isomorphism in `Cᵒᵖ` between the chosen pullback apex of the composite span
`m.toSpanOp ≫ n.toSpanOp` and `op (pushout m.right n.left)`. -/
noncomputable def compApexIso {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (m.toSpanOp ≫ n.toSpanOp :
      (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).apex ≅
      op (Limits.pushout m.right n.left) :=
  (SpanBicat.isPullback_compPullbackCone
    (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
    m.toSpanOp n.toSpanOp).isoPullback ≪≫
    Limits.pullbackIsoOpPushout m.right.op n.left.op

@[reassoc (attr := simp)]
theorem compApexIso_inv_πₗ {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).inv ≫
      SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp =
      (Limits.pushout.inl m.right n.left).op := by
  simp only [compApexIso, Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_fst]
  exact Limits.pullbackIsoOpPushout_inv_fst m.right.op n.left.op

@[reassoc (attr := simp)]
theorem compApexIso_inv_πᵣ {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).inv ≫
      SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp =
      (Limits.pushout.inr m.right n.left).op := by
  simp only [compApexIso, Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_snd]
  exact Limits.pullbackIsoOpPushout_inv_snd m.right.op n.left.op

@[reassoc (attr := simp)]
theorem compApexIso_hom_inl_op {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).hom ≫ (Limits.pushout.inl m.right n.left).op =
      SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp := by
  rw [← compApexIso_inv_πₗ m n, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem compApexIso_hom_inr_op {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).hom ≫ (Limits.pushout.inr m.right n.left).op =
      SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp := by
  rw [← compApexIso_inv_πᵣ m n, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem inl_compApexIso_hom_unop {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    Limits.pushout.inl m.right n.left ≫ (compApexIso m n).hom.unop =
      (SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp).unop := by
  simpa only [unop_comp, Quiver.Hom.unop_op] using
    congrArg Quiver.Hom.unop (compApexIso_hom_inl_op m n)

@[reassoc (attr := simp)]
theorem inr_compApexIso_hom_unop {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    Limits.pushout.inr m.right n.left ≫ (compApexIso m n).hom.unop =
      (SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        m.toSpanOp n.toSpanOp).unop := by
  simpa only [unop_comp, Quiver.Hom.unop_op] using
    congrArg Quiver.Hom.unop (compApexIso_hom_inr_op m n)

private theorem toSpanOp_mapComp_naturality {a b c a' b' c' : CospanDbl C}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    let hα : FramedHom n.toSpanOp m.toSpanOp f.hom.op g.hom.op :=
      { hom := α.hom.op
        hom_l := Quiver.Hom.unop_inj (by simp)
        hom_r := Quiver.Hom.unop_inj (by simp) }
    let hβ : FramedHom n'.toSpanOp m'.toSpanOp g.hom.op h.hom.op :=
      { hom := β.hom.op
        hom_l := Quiver.Hom.unop_inj (by simp)
        hom_r := Quiver.Hom.unop_inj (by simp) }
    (compApexIso n n').inv ≫ (FramedHom.hcomp hα hβ).hom =
      (hcomp α β).hom.op ≫ (compApexIso m m').inv := by
  intro hα hβ
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
  · simp only [Category.assoc, FramedHom.hcomp_hom_πₗ, compApexIso_inv_πₗ_assoc,
      compApexIso_inv_πₗ, hα, hcomp_hom, Limits.pushout.map,
      ← op_comp, Limits.pushout.inl_desc]
  · simp only [Category.assoc, FramedHom.hcomp_hom_πᵣ, compApexIso_inv_πᵣ_assoc,
      compApexIso_inv_πᵣ, hβ, hcomp_hom, Limits.pushout.map,
      ← op_comp, Limits.pushout.inr_desc]

private theorem toSpanOp_mapUnit_left {a b : CospanDbl C} (m : Loose a b) :
    (leftUnitor m).hom.op ≫ (compApexIso (looseId a) m).inv =
      (@CategoryTheory.Bicategory.leftUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩
        m.toSpanOp).inv.hom := by
  have hπₗ : (compApexIso (looseId a) m).inv ≫
      SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
        (𝟙 (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) m.toSpanOp =
      (Limits.pushout.inl (looseId a).right m.left).op :=
    compApexIso_inv_πₗ (looseId a) m
  have hπᵣ : (compApexIso (looseId a) m).inv ≫
      SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
        (𝟙 (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) m.toSpanOp =
      (Limits.pushout.inr (looseId a).right m.left).op :=
    compApexIso_inv_πᵣ (looseId a) m
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
    (S₁ := 𝟙 (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) (S₂ := m.toSpanOp)
  · simp only [Category.assoc, hπₗ, leftUnitor_hom, ← op_comp, Limits.pushout.inl_desc]
    exact (SpanBicat.leftUnitor_inv_hom_πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) m.toSpanOp).symm
  · simp only [Category.assoc, hπᵣ, leftUnitor_hom, ← op_comp, Limits.pushout.inr_desc, op_id]
    exact (SpanBicat.leftUnitor_inv_hom_πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) m.toSpanOp).symm

private theorem toSpanOp_mapUnit_right {a b : CospanDbl C} (m : Loose a b) :
    (rightUnitor m).hom.op ≫ (compApexIso m (looseId b)).inv =
      (@CategoryTheory.Bicategory.rightUnitor (SpanBicat Cᵒᵖ ⊤ ⊤) _ ⟨op a.obj⟩ ⟨op b.obj⟩
        m.toSpanOp).inv.hom := by
  have hπₗ : (compApexIso m (looseId b)).inv ≫
      SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
        m.toSpanOp (𝟙 (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) =
      (Limits.pushout.inl m.right (looseId b).left).op :=
    compApexIso_inv_πₗ m (looseId b)
  have hπᵣ : (compApexIso m (looseId b)).inv ≫
      SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
        m.toSpanOp (𝟙 (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤)) =
      (Limits.pushout.inr m.right (looseId b).left).op :=
    compApexIso_inv_πᵣ m (looseId b)
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
    (S₁ := m.toSpanOp) (S₂ := 𝟙 (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤))
  · simp only [Category.assoc, hπₗ, rightUnitor_hom, ← op_comp, Limits.pushout.inl_desc, op_id]
    exact (SpanBicat.rightUnitor_inv_hom_πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) m.toSpanOp).symm
  · simp only [Category.assoc, hπᵣ, rightUnitor_hom, ← op_comp, Limits.pushout.inr_desc]
    exact (SpanBicat.rightUnitor_inv_hom_πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) m.toSpanOp).symm

private theorem toSpanOp_mapComp_hom_l {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).inv ≫
        (m.toSpanOp ≫ n.toSpanOp :
          (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l =
      (m ⊙ n).toSpanOp.l ≫ 𝟙 (op a.obj) := by
  simp only [SpanBicat.comp_l, Category.comp_id, looseComp_left, Cospan.toSpanOp_l, op_comp,
    compApexIso_inv_πₗ_assoc]

private theorem toSpanOp_mapComp_hom_r {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).inv ≫
        (m.toSpanOp ≫ n.toSpanOp :
          (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).r =
      (m ⊙ n).toSpanOp.r ≫ 𝟙 (op c.obj) := by
  simp only [SpanBicat.comp_r, Category.comp_id, looseComp_right, Cospan.toSpanOp_r, op_comp,
    compApexIso_inv_πᵣ_assoc]

private theorem toSpanOp_mapComp_inv_l {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).hom ≫ (m ⊙ n).toSpanOp.l =
      (m.toSpanOp ≫ n.toSpanOp :
        (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).l ≫ 𝟙 (op a.obj) := by
  simp only [SpanBicat.comp_l, Category.comp_id, looseComp_left, Cospan.toSpanOp_l, op_comp,
    compApexIso_hom_inl_op_assoc]

private theorem toSpanOp_mapComp_inv_r {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    (compApexIso m n).hom ≫ (m ⊙ n).toSpanOp.r =
      (m.toSpanOp ≫ n.toSpanOp :
        (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩).r ≫ 𝟙 (op c.obj) := by
  simp only [SpanBicat.comp_r, Category.comp_id, looseComp_right, Cospan.toSpanOp_r, op_comp,
    compApexIso_hom_inr_op_assoc]

private theorem toSpanOp_mapComp_assoc_apex {a b c d : CospanDbl C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    let hmn : FramedHom (m ⊙ n).toSpanOp
        (m.toSpanOp ≫ n.toSpanOp : (⟨op a.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op c.obj⟩)
        (𝟙 (op a.obj)) (𝟙 (op c.obj)) :=
      { hom := (compApexIso m n).inv
        hom_l := toSpanOp_mapComp_hom_l m n
        hom_r := toSpanOp_mapComp_hom_r m n }
    let hnp : FramedHom (n ⊙ p).toSpanOp
        (n.toSpanOp ≫ p.toSpanOp : (⟨op b.obj⟩ : SpanBicat Cᵒᵖ ⊤ ⊤) ⟶ ⟨op d.obj⟩)
        (𝟙 (op b.obj)) (𝟙 (op d.obj)) :=
      { hom := (compApexIso n p).inv
        hom_l := toSpanOp_mapComp_hom_l n p
        hom_r := toSpanOp_mapComp_hom_r n p }
    (associator m n p).hom.op ≫
        (compApexIso (m ⊙ n) p).inv ≫
        (FramedHom.hcomp hmn (FramedHom.id p.toSpanOp)).hom =
      (compApexIso m (n ⊙ p)).inv ≫
        (FramedHom.hcomp (FramedHom.id m.toSpanOp) hnp).hom ≫
        (@CategoryTheory.Bicategory.associator (SpanBicat Cᵒᵖ ⊤ ⊤) _
          ⟨op a.obj⟩ ⟨op b.obj⟩ ⟨op c.obj⟩ ⟨op d.obj⟩
          m.toSpanOp n.toSpanOp p.toSpanOp).inv.hom := by
  intro hmn hnp
  apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
  · apply SpanBicat.comp_hom_ext_apex (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
    · simp only [associator_hom, Category.assoc,
        FramedHom.hcomp_hom_πₗ,
        SpanBicat.associator_inv_hom_πₗ_πₗ, FramedHom.id_hom, Category.comp_id,
        hmn, compApexIso_inv_πₗ_assoc, compApexIso_inv_πₗ,
        ← op_comp, Limits.pushout.inl_desc]
    · simp only [associator_hom, Category.assoc,
        FramedHom.hcomp_hom_πₗ_assoc,
        FramedHom.hcomp_hom_πᵣ_assoc,
        SpanBicat.associator_inv_hom_πₗ_πᵣ,
        hmn, hnp, compApexIso_inv_πₗ_assoc, compApexIso_inv_πₗ,
        compApexIso_inv_πᵣ_assoc, compApexIso_inv_πᵣ,
        ← op_comp, Limits.pushout.inl_desc, Limits.pushout.inr_desc]
  · simp only [associator_hom, Category.assoc,
      FramedHom.hcomp_hom_πᵣ_assoc, FramedHom.hcomp_hom_πᵣ,
      FramedHom.id_hom, Category.comp_id, SpanBicat.associator_inv_hom_πᵣ,
      hnp, compApexIso_inv_πᵣ_assoc, compApexIso_inv_πᵣ,
      ← op_comp, Limits.pushout.inr_desc]

/-- The pseudo double functor from `CospanDbl C` to the tight opposite `(SpanDbl Cᵒᵖ)ᵒᵖ`, with
identity unit comparisons and composition comparisons induced by `compApexIso`. -/
-- Exposed so its underlying prelax functor, unit comparisons, and composition comparisons compute.
@[expose]
noncomputable def toSpanOp : PseudoDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  __ := toSpanOpPrelax
  mapUnit a := CellIso.refl (looseId (toSpanOpPrelax.obj a))
  mapComp m n :=
    { hom := ⟨{
        hom := (compApexIso m n).inv
        hom_l := by exact toSpanOp_mapComp_hom_l m n
        hom_r := by exact toSpanOp_mapComp_hom_r m n }⟩
      inv := ⟨{
        hom := (compApexIso m n).hom
        hom_l := by exact toSpanOp_mapComp_inv_l m n
        hom_r := by exact toSpanOp_mapComp_inv_r m n }⟩
      hom_inv_id := by
        apply TightOp.cell_ext
        apply Span.FramedHom.ext
        exact (compApexIso m n).hom_inv_id
      inv_hom_id := by
        apply TightOp.cell_ext
        apply Span.FramedHom.ext
        exact (compApexIso m n).inv_hom_id }
  mapUnit_naturality f := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp only [CellIso.refl_hom]
    dsimp only [vcomp, unitCell, cellId, TightOp.instPseudoDoubleCategoryStruct,
      FramedHom.vcomp, FramedHom.unitCell, FramedHom.id, toSpanOpPrelax]
    exact (Category.id_comp f.hom.op).trans (Category.comp_id f.hom.op).symm
  mapComp_naturality α β := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    exact toSpanOp_mapComp_naturality α β
  mapComp_assoc m n p := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def]
    dsimp only [vcomp, hcomp, associator, cellId, TightOp.instPseudoDoubleCategoryStruct]
    simp only [FramedHom.vcomp_hom, SpanDbl.associatorInv_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
      toSpanOpPrelax_mapCell]
    exact (Category.assoc _ _ _).trans
      ((toSpanOp_mapComp_assoc_apex m n p).trans (Category.assoc _ _ _).symm)
  mapUnit_left {a b} m := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerRight_def]
    dsimp only [vcomp, hcomp, leftUnitor, TightOp.instPseudoDoubleCategoryStruct]
    simp only [CellIso.refl_hom, TightOp.unop_cellId, FramedHom.vcomp_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
      toSpanOpPrelax_mapCell, SpanDbl.leftUnitorInv_hom]
    have hid :
        (FramedHom.hcomp (FramedHom.id (looseId a).toSpanOp) (FramedHom.id m.toSpanOp)).hom =
          𝟙 _ := by
      rw [FramedHom.id_hcomp_id, FramedHom.id_hom]
    exact (congrArg (((leftUnitor m).hom.op ≫ (compApexIso (looseId a) m).inv) ≫ ·) hid).trans
      ((Category.comp_id _).trans (toSpanOp_mapUnit_left m))
  mapUnit_right {a b} m := by
    apply TightOp.cell_ext
    apply Span.FramedHom.ext
    rw [Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def]
    dsimp only [vcomp, hcomp, rightUnitor, TightOp.instPseudoDoubleCategoryStruct]
    simp only [CellIso.refl_hom, TightOp.unop_cellId, FramedHom.vcomp_hom,
      PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
      toSpanOpPrelax_mapCell, SpanDbl.rightUnitorInv_hom]
    have hid :
        (FramedHom.hcomp (FramedHom.id m.toSpanOp) (FramedHom.id (looseId b).toSpanOp)).hom =
          𝟙 _ := by
      rw [FramedHom.id_hcomp_id, FramedHom.id_hom]
    exact (congrArg (((rightUnitor m).hom.op ≫ (compApexIso m (looseId b)).inv) ≫ ·) hid).trans
      ((Category.comp_id _).trans (toSpanOp_mapUnit_right m))

@[simp]
theorem toSpanOp_toPrelaxDoubleFunctor :
    (toSpanOp (C := C)).toPrelaxDoubleFunctor = toSpanOpPrelax := (rfl)

@[simp]
theorem toSpanOp_mapUnit (a : CospanDbl C) :
    (toSpanOp (C := C)).mapUnit a = CellIso.refl (looseId (toSpanOpPrelax.obj a)) := (rfl)

@[simp]
theorem toSpanOp_mapComp_hom {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    ((toSpanOp (C := C)).mapComp m n).hom.unop.hom = (compApexIso m n).inv := (rfl)

@[simp]
theorem toSpanOp_mapComp_inv {a b c : CospanDbl C} (m : Loose a b) (n : Loose b c) :
    ((toSpanOp (C := C)).mapComp m n).inv.unop.hom = (compApexIso m n).hom := (rfl)

/-- The strictly inverse pseudo double functor from `(SpanDbl Cᵒᵖ)ᵒᵖ` to `CospanDbl C`, obtained
via `PseudoDoubleFunctor.ofPrelaxInverse`. -/
-- Exposed so its underlying prelax functor, object map, and loose-arrow map compute.
@[expose]
noncomputable def ofSpanOp : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) :=
  PseudoDoubleFunctor.ofPrelaxInverse toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem ofSpanOp_toPrelaxDoubleFunctor :
    (ofSpanOp (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

@[simp]
theorem toSpanOp_comp_ofSpanOp :
    (toSpanOp (C := C)).comp ofSpanOp = PseudoDoubleFunctor.id (CospanDbl C) :=
  PseudoDoubleFunctor.comp_ofPrelaxInverse toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem ofSpanOp_comp_toSpanOp :
    (ofSpanOp (C := C)).comp toSpanOp = PseudoDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ :=
  PseudoDoubleFunctor.ofPrelaxInverse_comp toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem ofSpanOp_mapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    (ofSpanOp (C := C)).mapUnit a = CellIso.refl (looseId (ofSpanOpPrelax.obj a)) := by
  have hhom : ((ofSpanOp (C := C)).mapUnit a).hom =
      ofSpanOpPrelax.mapGlobular
        ((toSpanOp (C := C)).mapUnit (ofSpanOpPrelax.obj a)).inv :=
    eq_of_heq (PseudoDoubleFunctor.ofPrelaxInverse_mapUnit_hom_heq
      toSpanOp ofSpanOpPrelax toSpanOpPrelax_comp_ofSpanOpPrelax
      ofSpanOpPrelax_comp_toSpanOpPrelax a)
  have hinv : ((ofSpanOp (C := C)).mapUnit a).inv =
      ofSpanOpPrelax.mapGlobular
        ((toSpanOp (C := C)).mapUnit (ofSpanOpPrelax.obj a)).hom :=
    eq_of_heq (PseudoDoubleFunctor.ofPrelaxInverse_mapUnit_inv_heq
      toSpanOp ofSpanOpPrelax toSpanOpPrelax_comp_ofSpanOpPrelax
      ofSpanOpPrelax_comp_toSpanOpPrelax a)
  apply CellIso.ext
  · apply cell_ext
    rw [hhom, CellIso.refl_hom, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      ofSpanOpPrelax_mapCell, toSpanOp_mapUnit, CellIso.refl_inv, TightOp.unop_cellId,
      SpanDbl.cellId_hom]
    rfl
  · apply cell_ext
    rw [hinv, CellIso.refl_inv, PrelaxDoubleFunctor.mapGlobular_def, cast_hom,
      ofSpanOpPrelax_mapCell, toSpanOp_mapUnit, CellIso.refl_hom, TightOp.unop_cellId,
      SpanDbl.cellId_hom]
    rfl

@[simp]
theorem ofSpanOp_mapComp_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) (n : Loose b c) :
    ((ofSpanOp (C := C)).mapComp m n).hom.hom =
      (compApexIso (ofSpanOpPrelax.mapLoose m) (ofSpanOpPrelax.mapLoose n)).hom.unop := by
  have h := PseudoDoubleFunctor.ofPrelaxInverse_mapComp_hom_heq
    toSpanOp ofSpanOpPrelax toSpanOpPrelax_comp_ofSpanOpPrelax
    ofSpanOpPrelax_comp_toSpanOpPrelax m n
  have heq : ((ofSpanOp (C := C)).mapComp m n).hom =
      ofSpanOpPrelax.mapGlobular
        ((toSpanOp (C := C)).mapComp (ofSpanOpPrelax.mapLoose m)
          (ofSpanOpPrelax.mapLoose n)).inv := eq_of_heq h
  rw [heq, PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    toSpanOp_mapComp_inv]
  rfl

@[simp]
theorem ofSpanOp_mapComp_inv {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) (n : Loose b c) :
    ((ofSpanOp (C := C)).mapComp m n).inv.hom =
      (compApexIso (ofSpanOpPrelax.mapLoose m) (ofSpanOpPrelax.mapLoose n)).inv.unop := by
  have h := PseudoDoubleFunctor.ofPrelaxInverse_mapComp_inv_heq
    toSpanOp ofSpanOpPrelax toSpanOpPrelax_comp_ofSpanOpPrelax
    ofSpanOpPrelax_comp_toSpanOpPrelax m n
  have heq : ((ofSpanOp (C := C)).mapComp m n).inv =
      ofSpanOpPrelax.mapGlobular
        ((toSpanOp (C := C)).mapComp (ofSpanOpPrelax.mapLoose m)
          (ofSpanOpPrelax.mapLoose n)).hom := eq_of_heq h
  rw [heq, PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    toSpanOp_mapComp_hom]
  rfl

/-- The strictly inverse pseudo double functors `toSpanOp` and `ofSpanOp` exhibit `CospanDbl C`
and `(SpanDbl Cᵒᵖ)ᵒᵖ` as isomorphic in `DblCat` via an adjoint equivalence with equality unit
and counit. -/
-- Exposed so `hom`, `inv`, `unit`, and `counit` compute definitionally.
@[expose]
noncomputable def spanOpEquivalence :
    Bicategory.Equivalence (DblCat.of (CospanDbl C)) (DblCat.of (SpanDbl Cᵒᵖ)ᵒᵖ) :=
  Bicategory.Equivalence.ofEq toSpanOp ofSpanOp
    toSpanOp_comp_ofSpanOp ofSpanOp_comp_toSpanOp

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

end TauCeti.CospanDbl
