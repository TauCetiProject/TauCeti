/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Cospans and the tight opposite of spans

Cospans in a category correspond to spans in its opposite category. On arbitrary framed
cells this reverses tight composition, so the target double category is the tight opposite
of the span double category. The mutually inverse prelax double functors below identify
the tight categories, loose arrows and all framed cells, independently of the choices
of pushouts and pullbacks. Their induced isomorphism of
categories of loose arrows commutes strictly with the source–target functors.
The span-to-cospan construction preserves loose composition by the canonical isomorphism
between the pushout of opposite legs and the opposite pullback apex. Naturality in arbitrary
framed cells and the associativity and unit coherence laws give the pseudo double functor
`ofSpanOpPseudo`. The existing unpacked equivalence criterion then gives `spanOpEquivalence`
in `DblCat`, with inverse acting on objects, arrows and cells by taking opposites.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories 26 (2012), no. 26, 729–742, Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, Theorem 7.8.
-/

public section

namespace TauCeti.CospanDbl

open CategoryTheory Limits Opposite PseudoDoubleCategoryStruct Span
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

/-! ### Loose composition and coherence -/

/-- The pushout composing the cospans of two opposite spans is canonically isomorphic to
the opposite of their composite apex. -/
noncomputable def ofSpanOpCompApexIso {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    ((ofSpanOpPrelax.mapLoose m).comp (ofSpanOpPrelax.mapLoose n)).apex ≅
      (ofSpanOpPrelax.mapLoose (m ⊙ n)).apex :=
  (IsPullback.of_isLimit (SpanBicat.isLimitCompPullbackCone
    (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
    m.unop n.unop)).unop.flip.isoPushout.symm

@[reassoc (attr := simp)]
theorem inl_ofSpanOpCompApexIso_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    pushout.inl (ofSpanOpPrelax.mapLoose m).right (ofSpanOpPrelax.mapLoose n).left ≫
        (ofSpanOpCompApexIso m n).hom =
      (SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        m.unop n.unop).unop := by
  simp only [ofSpanOpCompApexIso, Iso.symm_hom]
  erw [IsPushout.inl_isoPushout_inv]
  simp only [SpanBicat.compPullbackCone_fst]
  rfl

@[reassoc (attr := simp)]
theorem inr_ofSpanOpCompApexIso_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    pushout.inr (ofSpanOpPrelax.mapLoose m).right (ofSpanOpPrelax.mapLoose n).left ≫
        (ofSpanOpCompApexIso m n).hom =
      (SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        m.unop n.unop).unop := by
  simp only [ofSpanOpCompApexIso, Iso.symm_hom]
  erw [IsPushout.inr_isoPushout_inv]
  simp only [SpanBicat.compPullbackCone_snd]
  rfl

/-- The invertible loose composition comparison for the span-to-cospan construction. -/
noncomputable def ofSpanOpMapComp {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    GlobularIso (ofSpanOpPrelax.mapLoose m ⊙ ofSpanOpPrelax.mapLoose n)
      (ofSpanOpPrelax.mapLoose (m ⊙ n)) where
  hom := {
    hom := (ofSpanOpCompApexIso m n).hom
    left_hom := by
      simp only [looseComp_left, Iso.refl_hom, hom_id, Category.id_comp, Category.assoc,
        inl_ofSpanOpCompApexIso_hom]
      -- The tight-opposite wrapper hides the span composite from reducible rewriting.
      dsimp only [ofSpanOpPrelax, Cospan.ofSpanOp]
      erw [SpanBicat.comp_l]
      rfl
    right_hom := by
      simp only [looseComp_right, Iso.refl_hom, hom_id, Category.id_comp, Category.assoc,
        inr_ofSpanOpCompApexIso_hom]
      -- The tight-opposite wrapper hides the span composite from reducible rewriting.
      dsimp only [ofSpanOpPrelax, Cospan.ofSpanOp]
      erw [SpanBicat.comp_r]
      rfl }
  inv := {
    hom := (ofSpanOpCompApexIso m n).inv
    left_hom := by
      rw [← cancel_mono (ofSpanOpCompApexIso m n).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_inv, hom_id,
        Category.id_comp, looseComp_left, inl_ofSpanOpCompApexIso_hom]
      -- The tight-opposite wrapper hides the span composite from reducible rewriting.
      dsimp only [ofSpanOpPrelax, Cospan.ofSpanOp]
      erw [SpanBicat.comp_l]
      rfl
    right_hom := by
      rw [← cancel_mono (ofSpanOpCompApexIso m n).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_inv, hom_id,
        Category.id_comp, looseComp_right, inr_ofSpanOpCompApexIso_hom]
      -- The tight-opposite wrapper hides the span composite from reducible rewriting.
      dsimp only [ofSpanOpPrelax, Cospan.ofSpanOp]
      erw [SpanBicat.comp_r]
      rfl }
  hom_inv_id := cell_ext (by simp)
  inv_hom_id := cell_ext (by simp)

@[simp]
theorem ofSpanOpMapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    (ofSpanOpMapComp m n).hom.hom = (ofSpanOpCompApexIso m n).hom := (rfl)

@[simp]
theorem ofSpanOpMapComp_inv_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    (ofSpanOpMapComp m n).inv.hom = (ofSpanOpCompApexIso m n).inv := (rfl)

/-- The composition comparison is natural in arbitrary framed cells, not just globular ones. -/
theorem ofSpanOpMapComp_naturality {a b c a' b' c' : (SpanDbl Cᵒᵖ)ᵒᵖ}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : PseudoDoubleCategoryStruct.Cell m n f g)
    (β : PseudoDoubleCategoryStruct.Cell m' n' g h) :
    vcomp (hcomp (ofSpanOpPrelax.mapCell α) (ofSpanOpPrelax.mapCell β))
        (ofSpanOpMapComp n n').hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofSpanOpMapComp m m').hom (ofSpanOpPrelax.mapCell (hcomp α β))
        (Category.id_comp _) (Category.id_comp _) := by
  apply cell_ext
  simp only [vcomp_hom, hcomp_hom, ofSpanOpMapComp_hom_hom]
  apply pushout.hom_ext
  · simp only [pushout.inl_desc_assoc, ofSpanOpPrelax_mapCell, TightOp.unop_hcomp]
    erw [Category.assoc, inl_ofSpanOpCompApexIso_hom, inl_ofSpanOpCompApexIso_hom_assoc]
    -- Compute the opposite wrappers, including the chosen span-composition instance.
    convert congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πₗ α.unop β.unop).symm using 1 <;>
      rfl
  · simp only [pushout.inr_desc_assoc, ofSpanOpPrelax_mapCell, TightOp.unop_hcomp]
    erw [Category.assoc, inr_ofSpanOpCompApexIso_hom, inr_ofSpanOpCompApexIso_hom_assoc]
    -- Compute the opposite wrappers, including the chosen span-composition instance.
    convert congrArg Quiver.Hom.unop (SpanDbl.hcomp_hom_πᵣ α.unop β.unop).symm using 1 <;>
      rfl

/-- The identity span becomes the identity cospan; its unit comparison has identity apex map. -/
noncomputable def ofSpanOpMapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    GlobularIso (looseId (ofSpanOpPrelax.obj a)) (ofSpanOpPrelax.mapLoose (looseId a)) :=
  GlobularIso.eqToIso (by rfl)

@[simp]
theorem ofSpanOpMapUnit_hom_hom (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    (ofSpanOpMapUnit a).hom.hom = 𝟙 (looseId (ofSpanOpPrelax.obj a)).apex := by
  unfold ofSpanOpMapUnit
  erw [GlobularIso.eqToIso_rfl, CellIso.refl_hom, cellId_hom]

@[simp]
theorem ofSpanOpMapUnit_inv_hom (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    (ofSpanOpMapUnit a).inv.hom = 𝟙 (ofSpanOpPrelax.mapLoose (looseId a)).apex := by
  unfold ofSpanOpMapUnit
  erw [GlobularIso.eqToIso_rfl, CellIso.refl_inv, cellId_hom]

private theorem ofSpanOp_mapUnit_naturality {a c : (SpanDbl Cᵒᵖ)ᵒᵖ} (f : a ⟶ c) :
    vcomp (unitCell (ofSpanOpPrelax.map f)) (ofSpanOpMapUnit c).hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofSpanOpMapUnit a).hom (ofSpanOpPrelax.mapCell (unitCell f))
        (Category.id_comp _) (Category.id_comp _) := by
  apply cell_ext
  simp only [vcomp_hom, unitCell_hom, ofSpanOpMapUnit_hom_hom,
    ofSpanOpPrelax_mapCell, TightOp.unop_unitCell, SpanDbl.unitCell_hom]
  -- The tight maps are induced morphisms with the specified underlying opposite map.
  dsimp only [ofSpanOpPrelax]
  erw [Category.comp_id, Category.id_comp]
  rfl

private theorem ofSpanOp_mapComp_assoc {a b c d : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp (Globular.whiskerRight (ofSpanOpMapComp m n).hom (ofSpanOpPrelax.mapLoose p))
        (Globular.comp (ofSpanOpMapComp (m ⊙ n) p).hom
          (ofSpanOpPrelax.mapGlobular (associator m n p))) =
      Globular.comp (associator (ofSpanOpPrelax.mapLoose m) (ofSpanOpPrelax.mapLoose n)
          (ofSpanOpPrelax.mapLoose p))
        (Globular.comp (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose m)
          (ofSpanOpMapComp n p).hom) (ofSpanOpMapComp m (n ⊙ p)).hom) := by
  apply cell_ext
  simp only [Globular.comp_def, vcomp_hom, Globular.whiskerRight_def,
    Globular.whiskerLeft_def, hcomp_hom, ofSpanOpMapComp_hom_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    TightOp.unop_associator, SpanDbl.associatorInv_hom, associator_hom]
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simp only [cellId_hom, hom_id, colimit.ι_desc_assoc, span_left,
        PushoutCocone.mk_pt, PushoutCocone.mk_ι_app, Category.assoc,
        inl_ofSpanOpCompApexIso_hom_assoc, Category.id_comp, inl_ofSpanOpCompApexIso_hom]
      erw [inl_ofSpanOpCompApexIso_hom_assoc]
      -- The three legs are the opposite of the span associator projection equations.
      convert congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πₗ_πₗ
        (W := ⟨a.unop.of⟩) (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩)
        m.unop n.unop p.unop) using 1
      simp only [unop_comp, Category.assoc]
      rfl
    · simp only [cellId_hom, hom_id, colimit.ι_desc_assoc, span_left,
        PushoutCocone.mk_pt, PushoutCocone.mk_ι_app, Category.assoc,
        inr_ofSpanOpCompApexIso_hom_assoc, span_right, inr_ofSpanOpCompApexIso_hom]
      erw [inl_ofSpanOpCompApexIso_hom_assoc, inl_ofSpanOpCompApexIso_hom_assoc]
      convert congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πₗ_πᵣ
        (W := ⟨a.unop.of⟩) (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩)
        m.unop n.unop p.unop) using 1 <;>
        simp only [unop_comp, Category.assoc] <;> rfl
  · simp only [cellId_hom, hom_id, colimit.ι_desc_assoc, span_right,
      PushoutCocone.mk_pt, PushoutCocone.mk_ι_app, Category.id_comp, Category.assoc,
      inr_ofSpanOpCompApexIso_hom]
    erw [inr_ofSpanOpCompApexIso_hom_assoc, inr_ofSpanOpCompApexIso_hom_assoc]
    convert congrArg Quiver.Hom.unop (SpanBicat.associator_inv_hom_πᵣ
        (W := ⟨a.unop.of⟩) (X := ⟨b.unop.of⟩) (Y := ⟨c.unop.of⟩) (Z := ⟨d.unop.of⟩)
      m.unop n.unop p.unop) using 1 <;>
      simp only [unop_comp] <;> rfl

private theorem ofSpanOp_mapUnit_left {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (ofSpanOpMapUnit a).hom (ofSpanOpPrelax.mapLoose m))
        (Globular.comp (ofSpanOpMapComp (looseId a) m).hom
          (ofSpanOpPrelax.mapGlobular (leftUnitor m))) =
      leftUnitor (ofSpanOpPrelax.mapLoose m) := by
  apply cell_ext
  simp only [Globular.comp_def, vcomp_hom, Globular.whiskerRight_def,
    hcomp_hom, ofSpanOpMapComp_hom_hom, ofSpanOpMapUnit_hom_hom, cellId_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom, leftUnitor_hom]
  apply pushout.hom_ext
  · simp only [hom_id, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, colimit.ι_desc]
    erw [Category.id_comp, inl_ofSpanOpCompApexIso_hom_assoc]
    convert congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πₗ
      (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) m.unop) using 1
    rfl
  · simp only [hom_id, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, colimit.ι_desc]
    erw [inr_ofSpanOpCompApexIso_hom_assoc]
    convert congrArg Quiver.Hom.unop (SpanBicat.leftUnitor_inv_hom_πᵣ
      (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) m.unop) using 1 <;> rfl

private theorem ofSpanOp_mapUnit_right {a b : (SpanDbl Cᵒᵖ)ᵒᵖ} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (ofSpanOpPrelax.mapLoose m) (ofSpanOpMapUnit b).hom)
        (Globular.comp (ofSpanOpMapComp m (looseId b)).hom
          (ofSpanOpPrelax.mapGlobular (rightUnitor m))) =
      rightUnitor (ofSpanOpPrelax.mapLoose m) := by
  apply cell_ext
  simp only [Globular.comp_def, vcomp_hom, Globular.whiskerLeft_def,
    hcomp_hom, ofSpanOpMapComp_hom_hom, ofSpanOpMapUnit_hom_hom, cellId_hom,
    PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom, rightUnitor_hom]
  apply pushout.hom_ext
  · simp only [hom_id, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, colimit.ι_desc]
    erw [inl_ofSpanOpCompApexIso_hom_assoc]
    convert congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πₗ
      (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) m.unop) using 1 <;> rfl
  · simp only [hom_id, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, colimit.ι_desc]
    erw [Category.id_comp, inr_ofSpanOpCompApexIso_hom_assoc]
    convert congrArg Quiver.Hom.unop (SpanBicat.rightUnitor_inv_hom_πᵣ
      (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) m.unop) using 1
    rfl

/-- Taking opposite spans to cospans preserves loose composition up to the canonical
pushout comparison, and defines a pseudo double functor. -/
-- Exposed so the object and loose-arrow maps compute in dependent comparison-cell types.
@[expose]
noncomputable def ofSpanOpPseudo : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) where
  __ := ofSpanOpPrelax
  mapUnit := ofSpanOpMapUnit
  mapComp := ofSpanOpMapComp
  mapUnit_naturality := by exact ofSpanOp_mapUnit_naturality
  mapComp_naturality := ofSpanOpMapComp_naturality
  mapComp_assoc := by exact ofSpanOp_mapComp_assoc
  mapUnit_left := by exact ofSpanOp_mapUnit_left
  mapUnit_right := by exact ofSpanOp_mapUnit_right

@[simp]
theorem ofSpanOpPseudo_toPrelaxDoubleFunctor :
    (ofSpanOpPseudo (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

@[simp]
theorem ofSpanOpPseudo_mapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOpPseudo.mapUnit a = ofSpanOpMapUnit a := (rfl)

@[simp]
theorem ofSpanOpPseudo_mapComp {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (m : Loose a b) (n : Loose b c) :
    ofSpanOpPseudo.mapComp m n = ofSpanOpMapComp m n := (rfl)

/-! ### The pseudo double equivalence -/

/-- Taking opposites identifies the tight category of cospans with that of the tight
opposite span double category. -/
def tightIsoSpanOp : IsoCat (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ where
  functor := toSpanOpPrelax.toFunctor
  inverse := ofSpanOpPrelax.toFunctor
  unit_eq := (congrArg PrelaxDoubleFunctor.toFunctor
    (toSpanOpPrelax_comp_ofSpanOpPrelax (C := C))).symm
  counit_eq := congrArg PrelaxDoubleFunctor.toFunctor
    (ofSpanOpPrelax_comp_toSpanOpPrelax (C := C))

@[simp]
theorem tightIsoSpanOp_functor :
    (tightIsoSpanOp (C := C)).functor = toSpanOpPrelax.toFunctor := (rfl)

@[simp]
theorem tightIsoSpanOp_inverse :
    (tightIsoSpanOp (C := C)).inverse = ofSpanOpPrelax.toFunctor := (rfl)

private noncomputable def spanOpCompatibleEquivalences :
    DblCat.CompatibleEquivalences
      (D := DblCat.of ((SpanDbl Cᵒᵖ)ᵒᵖ)) (E := DblCat.of (CospanDbl C))
      ofSpanOpPseudo where
  tight := (tightIsoSpanOp (C := C)).symm.toEquivalence
  looseArrow := (looseArrowIsoSpanOp (C := C)).symm.toEquivalence
  tight_functor := rfl
  looseArrow_functor := by
    simpa only [IsoCat.toEquivalence, IsoCat.symm, ofSpanOpPseudo_toPrelaxDoubleFunctor]
      using looseArrowIsoSpanOp_inverse (C := C)
  inverse_src := by
    simp only [IsoCat.toEquivalence, IsoCat.symm, looseArrowIsoSpanOp_functor]
    exact toSpanOpPrelax.mapLooseArrow_comp_src
  inverse_tgt := by
    simp only [IsoCat.toEquivalence, IsoCat.symm, looseArrowIsoSpanOp_functor]
    exact toSpanOpPrelax.mapLooseArrow_comp_tgt
  unitIso_hom_left X := by
    simp only [IsoCat.toEquivalence, IsoCat.symm, eqToIso.hom, eqToHom_app,
      LooseArrow.eqToHom_left]
    exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm
  unitIso_hom_right X := by
    simp only [IsoCat.toEquivalence, IsoCat.symm, eqToIso.hom, eqToHom_app,
      LooseArrow.eqToHom_right]
    exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm

/-- Cospans are equivalent as a pseudo double category to the tight opposite of spans in
the opposite base category. No compatibility of chosen pushouts and pullbacks is required. -/
noncomputable def spanOpEquivalence :
    Bicategory.Equivalence (DblCat.of ((SpanDbl Cᵒᵖ)ᵒᵖ)) (DblCat.of (CospanDbl C)) :=
  spanOpCompatibleEquivalences.toEquivalence

@[simp]
theorem spanOpEquivalence_hom : (spanOpEquivalence (C := C)).hom = ofSpanOpPseudo :=
  DblCat.CompatibleEquivalences.toEquivalence_hom _

/-- The pseudo inverse acts on tight arrows by taking opposites. -/
@[simp]
theorem spanOpEquivalence_inv_toFunctor :
    (spanOpEquivalence (C := C)).inv.toFunctor = toSpanOpPrelax.toFunctor := by
  unfold spanOpEquivalence
  rw [DblCat.CompatibleEquivalences.toEquivalence_inv,
    DblCat.CompatibleEquivalences.pseudoInverse_toFunctor]
  rfl

/-- On all loose arrows and framed cells, the pseudo inverse is the cospan-to-span functor. -/
@[simp]
theorem spanOpEquivalence_inv_mapLooseArrow :
    (spanOpEquivalence (C := C)).inv.toPrelaxDoubleFunctor.mapLooseArrow =
      toSpanOpPrelax.mapLooseArrow := by
  unfold spanOpEquivalence
  rw [DblCat.CompatibleEquivalences.toEquivalence_inv,
    DblCat.CompatibleEquivalences.pseudoInverse_mapLooseArrow]
  exact looseArrowIsoSpanOp_functor

end TauCeti.CospanDbl
