/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Doctrinal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict

/-!
# Cospans and the tight opposite of spans

Cospans in a category `C` with pushouts correspond to spans in `Cᵒᵖ`. On arbitrary framed cells
this reverses tight composition, so the target pseudo double category is the tight opposite
`(SpanDbl Cᵒᵖ)ᵒᵖ` of the span double category over `Cᵒᵖ`.

This module upgrades the mutually inverse prelax double functors `toSpanOpPrelax` and
`ofSpanOpPrelax` to mutually strictly inverse pseudo double functors `toSpanOp` and `ofSpanOp`,
yielding an adjoint equivalence `spanOpEquivalence` in `DblCat` (whose unit and counit are
equality isomorphisms) and the induced isomorphism of loose-arrow categories `looseArrowIsoSpanOp`:

* Loose identities are preserved strictly (`toSpanOp_mapUnit`, `ofSpanOp_mapUnit`).
* The composition comparison `toSpanOp.mapComp S₁ S₂` is the canonical isomorphism between the
  opposite of the chosen pushout in `C` and the chosen pullback in `Cᵒᵖ`, characterized by
  sending the pullback projections `πₗ`, `πᵣ` to the opposites of `pushout.inl`, `pushout.inr`
  (`toSpanOp_mapComp_hom_unop_hom_πₗ`, `toSpanOp_mapComp_hom_unop_hom_πᵣ`,
  `toSpanOp_mapComp_inv_unop_hom_inl`, `toSpanOp_mapComp_inv_unop_hom_inr`).
* `ofSpanOp` is obtained by transferring the pseudo double functor structure of `toSpanOp` to its
  strict prelax inverse `ofSpanOpPrelax` via `PseudoDoubleFunctor.ofStrictPrelaxInverse`. Its
  composition comparison is characterized dually (`inl_ofSpanOp_mapComp_hom_hom`,
  `inr_ofSpanOp_mapComp_hom_hom`, `πₗ_unop_ofSpanOp_mapComp_inv_hom`,
  `πᵣ_unop_ofSpanOp_mapComp_inv_hom`).
* On each globular hom-category, `toSpanOp` and `ofSpanOp` recover the functors
  `looseHomToSpanOp` and `looseHomOfSpanOp`.

## References

* S. Niefield, *Span, cospan, and other double categories*, Theory and Applications of
  Categories 26 (2012), no. 26, 729–742, Example 2.7 and §3.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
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

/-! ### Preservation of loose identities -/

/-- `toSpanOpPrelax` preserves loose identities strictly. -/
@[simp]
theorem toSpanOpPrelax_mapLoose_looseId (a : CospanDbl C) :
    toSpanOpPrelax.mapLoose (looseId a) = looseId (toSpanOpPrelax.obj a) :=
  rfl

/-- `ofSpanOpPrelax` preserves loose identities strictly. -/
@[simp]
theorem ofSpanOpPrelax_mapLoose_looseId (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    ofSpanOpPrelax.mapLoose (looseId a) = looseId (ofSpanOpPrelax.obj a) :=
  rfl

/-! ### Upgrade to mutually strictly inverse pseudo double functors -/

section Pseudo

/-- The pseudo double functor from `CospanDbl C` to the tight opposite `(SpanDbl Cᵒᵖ)ᵒᵖ`.
Loose identities are preserved strictly, and `mapComp S₁ S₂` is the canonical isomorphism
between the opposite of the chosen pushout in `C` and the chosen pullback in `Cᵒᵖ`, sending the
pullback projections `πₗ`, `πᵣ` to the opposites of `pushout.inl`, `pushout.inr`. -/
-- Exposed so the underlying prelax functor reduces in the dependent comparison-cell types.
@[expose]
noncomputable def toSpanOp : PseudoDoubleFunctor (CospanDbl C) (SpanDbl Cᵒᵖ)ᵒᵖ :=
  let iso {x y z : CospanDbl C} (S₁ : Loose x y) (S₂ : Loose y z) :
      op (S₁ ⊙ S₂).apex ≅
        (@CategoryStruct.comp (Span.SpanBicat Cᵒᵖ ⊤ ⊤) _
          ⟨op x.obj⟩ ⟨op y.obj⟩ ⟨op z.obj⟩ S₁.toSpanOp S₂.toSpanOp).apex :=
    (IsPushout.of_hasPushout S₁.right S₂.left).flip.op.isoIsPullback _ _
      (Span.SpanBicat.isPullback_compPullbackCone
        (X := ⟨op x.obj⟩) (Y := ⟨op y.obj⟩) (Z := ⟨op z.obj⟩) S₁.toSpanOp S₂.toSpanOp)
  have hπₗ : ∀ {x y z : CospanDbl C} (S₁ : Loose x y) (S₂ : Loose y z),
      (iso S₁ S₂).hom ≫
        Span.SpanBicat.πₗ (X := ⟨op x.obj⟩) (Y := ⟨op y.obj⟩) (Z := ⟨op z.obj⟩)
          S₁.toSpanOp S₂.toSpanOp =
        (Limits.pushout.inl S₁.right S₂.left).op :=
    fun _ _ => IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hπᵣ : ∀ {x y z : CospanDbl C} (S₁ : Loose x y) (S₂ : Loose y z),
      (iso S₁ S₂).hom ≫
        Span.SpanBicat.πᵣ (X := ⟨op x.obj⟩) (Y := ⟨op y.obj⟩) (Z := ⟨op z.obj⟩)
          S₁.toSpanOp S₂.toSpanOp =
        (Limits.pushout.inr S₁.right S₂.left).op :=
    fun _ _ => IsPullback.isoIsPullback_hom_snd _ _ _ _
  { __ := toSpanOpPrelax
    mapUnit a := CellIso.refl (looseId (toSpanOpPrelax.obj a))
    mapComp {a b c} S₁ S₂ :=
      { hom := TightOp.Cell.op
          { hom := (iso S₁ S₂).hom
            hom_l := by
              dsimp only [toSpanOpPrelax, looseComp, Iso.refl_hom]
              simp only [Span.SpanBicat.comp_l, ← Category.assoc, hπₗ S₁ S₂, ← op_comp,
                Cospan.comp_left, Cospan.toSpanOp_l, unop_id]
              exact (Category.comp_id _).symm
            hom_r := by
              dsimp only [toSpanOpPrelax, looseComp, Iso.refl_hom]
              simp only [Span.SpanBicat.comp_r, ← Category.assoc, hπᵣ S₁ S₂, ← op_comp,
                Cospan.comp_right, Cospan.toSpanOp_r, unop_id]
              exact (Category.comp_id _).symm }
        inv := TightOp.Cell.op
          { hom := (iso S₁ S₂).inv
            hom_l := by
              dsimp only [toSpanOpPrelax, looseComp, Iso.refl_inv, iso]
              simp only [Cospan.toSpanOp_l, Cospan.comp_left, op_comp, ← Category.assoc,
                IsPullback.isoIsPullback_inv_fst, Span.SpanBicat.comp_l, unop_id]
              exact (Category.comp_id _).symm
            hom_r := by
              dsimp only [toSpanOpPrelax, looseComp, Iso.refl_inv, iso]
              simp only [Cospan.toSpanOp_r, Cospan.comp_right, op_comp, ← Category.assoc,
                IsPullback.isoIsPullback_inv_snd, Span.SpanBicat.comp_r, unop_id]
              exact (Category.comp_id _).symm }
        hom_inv_id := by
          apply TightOp.cell_ext
          apply Span.FramedHom.ext
          dsimp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId,
            SpanDbl.cellId_hom, toSpanOpPrelax, looseComp]
          exact (iso S₁ S₂).inv_hom_id
        inv_hom_id := by
          apply TightOp.cell_ext
          apply Span.FramedHom.ext
          dsimp only [TightOp.unop_vcomp, SpanDbl.vcomp_hom, TightOp.unop_cellId,
            SpanDbl.cellId_hom, toSpanOpPrelax, looseComp]
          exact (iso S₁ S₂).hom_inv_id }
    mapUnit_naturality f := by
      apply TightOp.cell_ext
      apply Span.FramedHom.ext
      rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom]
      simp only [CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
        toSpanOpPrelax_mapCell, unitCell_hom, TightOp.unop_unitCell, SpanDbl.unitCell_hom,
        toSpanOpPrelax_map]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    mapComp_naturality {a b c a' b' c' m m' n n' f g h} α β := by
      apply TightOp.cell_ext
      apply Span.FramedHom.ext
      have hL :=
        SpanDbl.hcomp_hom_πₗ (toSpanOpPrelax.mapCell α).unop (toSpanOpPrelax.mapCell β).unop
      have hR :=
        SpanDbl.hcomp_hom_πᵣ (toSpanOpPrelax.mapCell α).unop (toSpanOpPrelax.mapCell β).unop
      apply Span.SpanBicat.comp_hom_ext_apex
        (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
      · rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom,
          TightOp.unop_hcomp]
        dsimp only [toSpanOpPrelax, TightOp.unop_opCell] at hL ⊢
        rw [Category.assoc, Category.assoc, hL, ← Category.assoc, hπₗ n n', hπₗ m m',
          ← op_comp, hcomp_hom, ← op_comp, Limits.pushout.map, Limits.pushout.inl_desc]
      · rw [TightOp.unop_vcomp, TightOp.unop_vcomp, SpanDbl.vcomp_hom, SpanDbl.vcomp_hom,
          TightOp.unop_hcomp]
        dsimp only [toSpanOpPrelax, TightOp.unop_opCell] at hR ⊢
        rw [Category.assoc, Category.assoc, hR, ← Category.assoc, hπᵣ n n', hπᵣ m m',
          ← op_comp, hcomp_hom, ← op_comp, Limits.pushout.map, Limits.pushout.inr_desc]
    mapComp_assoc {a b c d} m n p := by
      apply TightOp.cell_ext
      apply Span.FramedHom.ext
      dsimp only [toSpanOpPrelax, TightOp.unop_looseComp, looseComp]
      apply Span.SpanBicat.comp_hom_ext_apex
        (X := ⟨op a.obj⟩) (Y := ⟨op c.obj⟩) (Z := ⟨op d.obj⟩)
      · apply Span.SpanBicat.comp_hom_ext_apex
          (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
            TightOp.unop_globular_whiskerRight, SpanDbl.globular_whiskerRight_hom_πₗ,
            TightOp.unop_globular_whiskerLeft, SpanDbl.globular_whiskerLeft_hom_πₗ,
            TightOp.unop_associator, SpanDbl.associatorInv_hom,
            Span.SpanBicat.associator_inv_hom_πₗ_πₗ,
            PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom]
          rw [← Category.assoc _ (Span.SpanBicat.πₗ _ _), hπₗ m n, hπₗ (Cospan.comp m n) p,
            hπₗ m (Cospan.comp n p)]
          simp only [← op_comp, associator_hom, Category.assoc, Limits.pushout.inl_desc]
          rfl
        · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
            TightOp.unop_globular_whiskerRight, SpanDbl.globular_whiskerRight_hom_πₗ,
            TightOp.unop_globular_whiskerLeft,
            TightOp.unop_associator, SpanDbl.associatorInv_hom,
            Span.SpanBicat.associator_inv_hom_πₗ_πᵣ,
            PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom]
          rw [← Category.assoc _ (Span.SpanBicat.πᵣ _ _), hπᵣ m n,
            ← Category.assoc _ (Span.SpanBicat.πₗ _ _), hπₗ (Cospan.comp m n) p,
            SpanDbl.globular_whiskerLeft_hom_πᵣ, Category.assoc]
          dsimp only
          rw [hπₗ n p, ← Category.assoc _ (Span.SpanBicat.πᵣ _ _), hπᵣ m (Cospan.comp n p)]
          simp only [← op_comp, associator_hom, Category.assoc, Limits.pushout.inl_desc,
            Limits.pushout.inr_desc]
          rfl
      · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
          TightOp.unop_globular_whiskerRight, SpanDbl.globular_whiskerRight_hom_πᵣ,
          TightOp.unop_globular_whiskerLeft,
          TightOp.unop_associator, SpanDbl.associatorInv_hom,
          Span.SpanBicat.associator_inv_hom_πᵣ,
          PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom]
        rw [← Category.assoc _ (Span.SpanBicat.πᵣ _ _), hπᵣ (Cospan.comp m n) p,
          SpanDbl.globular_whiskerLeft_hom_πᵣ, Category.assoc]
        dsimp only
        rw [hπᵣ n p, ← Category.assoc _ (Span.SpanBicat.πᵣ _ _), hπᵣ m (Cospan.comp n p)]
        simp only [← op_comp, associator_hom, Limits.pushout.inr_desc]
        rfl
    mapUnit_left {a b} m := by
      apply TightOp.cell_ext
      apply Span.FramedHom.ext
      dsimp only [toSpanOpPrelax, TightOp.unop_looseId]
      apply Span.SpanBicat.comp_hom_ext_apex
        (X := ⟨op a.obj⟩) (Y := ⟨op a.obj⟩) (Z := ⟨op b.obj⟩)
      · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
          TightOp.unop_globular_whiskerRight, SpanDbl.globular_whiskerRight_hom_πₗ,
          CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
          PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
          TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom]
        rw [show 𝟙 (looseId (op (SpanDbl.mk (op a.obj)))).unop.apex =
            𝟙 (Cospan.toSpanOp (looseId a)).apex from rfl, Category.comp_id, hπₗ (looseId a) m,
          ← op_comp, leftUnitor_hom, Limits.pushout.inl_desc]
        exact (Span.SpanBicat.leftUnitor_inv_hom_πₗ (Cospan.toSpanOp m)).symm
      · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
          TightOp.unop_globular_whiskerRight, SpanDbl.globular_whiskerRight_hom_πᵣ,
          CellIso.refl_hom, TightOp.unop_cellId,
          PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
          TightOp.unop_leftUnitor, SpanDbl.leftUnitorInv_hom]
        rw [hπᵣ (looseId a) m, ← op_comp, leftUnitor_hom, Limits.pushout.inr_desc, op_id]
        exact (Span.SpanBicat.leftUnitor_inv_hom_πᵣ (Cospan.toSpanOp m)).symm
    mapUnit_right {a b} m := by
      apply TightOp.cell_ext
      apply Span.FramedHom.ext
      dsimp only [toSpanOpPrelax, TightOp.unop_looseId]
      apply Span.SpanBicat.comp_hom_ext_apex
        (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op b.obj⟩)
      · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
          TightOp.unop_globular_whiskerLeft, SpanDbl.globular_whiskerLeft_hom_πₗ,
          CellIso.refl_hom, TightOp.unop_cellId,
          PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
          TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom]
        rw [hπₗ m (looseId b), ← op_comp, rightUnitor_hom, Limits.pushout.inl_desc, op_id]
        exact (Span.SpanBicat.rightUnitor_inv_hom_πₗ (Cospan.toSpanOp m)).symm
      · simp only [TightOp.unop_globular_comp, SpanDbl.globular_comp_hom, Category.assoc,
          TightOp.unop_globular_whiskerLeft, SpanDbl.globular_whiskerLeft_hom_πᵣ,
          CellIso.refl_hom, TightOp.unop_cellId, SpanDbl.cellId_hom,
          PrelaxDoubleFunctor.mapGlobular_def, TightOp.unop_cast, SpanDbl.cell_cast_hom,
          TightOp.unop_rightUnitor, SpanDbl.rightUnitorInv_hom]
        rw [show 𝟙 (looseId (op (SpanDbl.mk (op b.obj)))).unop.apex =
            𝟙 (Cospan.toSpanOp (looseId b)).apex from rfl, Category.comp_id, hπᵣ m (looseId b),
          ← op_comp, rightUnitor_hom, Limits.pushout.inr_desc]
        exact (Span.SpanBicat.rightUnitor_inv_hom_πᵣ (Cospan.toSpanOp m)).symm }

@[simp]
theorem toSpanOp_toPrelaxDoubleFunctor :
    (toSpanOp (C := C)).toPrelaxDoubleFunctor = toSpanOpPrelax := (rfl)

@[simp]
theorem toSpanOp_mapUnit (a : CospanDbl C) :
    (toSpanOp (C := C)).mapUnit a = CellIso.refl (looseId (toSpanOpPrelax.obj a)) := (rfl)

@[simp, reassoc]
theorem toSpanOp_mapComp_hom_unop_hom_πₗ {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((toSpanOp (C := C)).mapComp S₁ S₂).hom.unop.hom ≫
      Span.SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp =
      (Limits.pushout.inl S₁.right S₂.left).op :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[simp, reassoc]
theorem toSpanOp_mapComp_hom_unop_hom_πᵣ {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((toSpanOp (C := C)).mapComp S₁ S₂).hom.unop.hom ≫
      Span.SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp =
      (Limits.pushout.inr S₁.right S₂.left).op :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

@[simp, reassoc]
theorem toSpanOp_mapComp_inv_unop_hom_inl {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((toSpanOp (C := C)).mapComp S₁ S₂).inv.unop.hom ≫
      (Limits.pushout.inl S₁.right S₂.left).op =
      Span.SpanBicat.πₗ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

@[simp, reassoc]
theorem toSpanOp_mapComp_inv_unop_hom_inr {a b c : CospanDbl C}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((toSpanOp (C := C)).mapComp S₁ S₂).inv.unop.hom ≫
      (Limits.pushout.inr S₁.right S₂.left).op =
      Span.SpanBicat.πᵣ (X := ⟨op a.obj⟩) (Y := ⟨op b.obj⟩) (Z := ⟨op c.obj⟩)
        S₁.toSpanOp S₂.toSpanOp :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

/-- The inverse pseudo double functor from `(SpanDbl Cᵒᵖ)ᵒᵖ` to `CospanDbl C`, obtained by
transferring the pseudo structure of `toSpanOp` to its strict prelax inverse `ofSpanOpPrelax`. -/
-- Exposed so the underlying prelax functor reduces in the dependent comparison-cell types.
@[expose]
noncomputable def ofSpanOp : PseudoDoubleFunctor (SpanDbl Cᵒᵖ)ᵒᵖ (CospanDbl C) :=
  PseudoDoubleFunctor.ofStrictPrelaxInverse toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem ofSpanOp_toPrelaxDoubleFunctor :
    (ofSpanOp (C := C)).toPrelaxDoubleFunctor = ofSpanOpPrelax := (rfl)

/-- The forward duality `toSpanOp` followed by `ofSpanOp` is strictly the identity pseudo double
functor on `CospanDbl C`. -/
@[simp]
theorem toSpanOp_comp_ofSpanOp :
    toSpanOp.comp (ofSpanOp (C := C)) = PseudoDoubleFunctor.id (CospanDbl C) :=
  PseudoDoubleFunctor.comp_ofStrictPrelaxInverse toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

/-- The inverse duality `ofSpanOp` followed by `toSpanOp` is strictly the identity pseudo double
functor on `(SpanDbl Cᵒᵖ)ᵒᵖ`. -/
@[simp]
theorem ofSpanOp_comp_toSpanOp :
    ofSpanOp.comp (toSpanOp (C := C)) = PseudoDoubleFunctor.id (SpanDbl Cᵒᵖ)ᵒᵖ :=
  PseudoDoubleFunctor.ofStrictPrelaxInverse_comp toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax

@[simp]
theorem ofSpanOp_mapUnit (a : (SpanDbl Cᵒᵖ)ᵒᵖ) :
    (ofSpanOp (C := C)).mapUnit a = CellIso.refl (looseId (ofSpanOpPrelax.obj a)) := by
  apply CellIso.ext_inv
  have h := PseudoDoubleFunctor.ofStrictPrelaxInverse_mapUnit_inv_heq toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax a
  refine eq_of_heq (h.trans (heq_of_eq ?_))
  apply cell_ext
  rw [PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell,
    toSpanOp_mapUnit, CellIso.refl_hom, CellIso.refl_inv,
    TightOp.unop_cellId, SpanDbl.cellId_hom]
  rw [cellId_hom]
  exact unop_id (X := op a.unop.of.unop)

private theorem ofSpanOp_mapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((ofSpanOp (C := C)).mapComp S₁ S₂).hom.hom =
      ((toSpanOp (C := C)).mapComp (ofSpanOpPrelax.mapLoose S₁)
        (ofSpanOpPrelax.mapLoose S₂)).inv.unop.hom.unop := by
  have h := PseudoDoubleFunctor.ofStrictPrelaxInverse_mapComp_hom_heq toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax S₁ S₂
  have heq := eq_of_heq h
  dsimp only [ofSpanOp]
  simpa only [PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell] using
    congrArg Cell.hom heq

private theorem ofSpanOp_mapComp_inv_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    ((ofSpanOp (C := C)).mapComp S₁ S₂).inv.hom =
      ((toSpanOp (C := C)).mapComp (ofSpanOpPrelax.mapLoose S₁)
        (ofSpanOpPrelax.mapLoose S₂)).hom.unop.hom.unop := by
  have h := PseudoDoubleFunctor.ofStrictPrelaxInverse_mapComp_inv_heq toSpanOp ofSpanOpPrelax
    toSpanOpPrelax_comp_ofSpanOpPrelax ofSpanOpPrelax_comp_toSpanOpPrelax S₁ S₂
  have heq := eq_of_heq h
  dsimp only [ofSpanOp]
  simpa only [PrelaxDoubleFunctor.mapGlobular_def, cast_hom, ofSpanOpPrelax_mapCell] using
    congrArg Cell.hom heq

@[simp, reassoc]
theorem inl_ofSpanOp_mapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    Limits.pushout.inl (ofSpanOpPrelax.mapLoose S₁).right (ofSpanOpPrelax.mapLoose S₂).left ≫
      ((ofSpanOp (C := C)).mapComp S₁ S₂).hom.hom =
      (Span.SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S₁.unop S₂.unop).unop := by
  rw [ofSpanOp_mapComp_hom_hom]
  exact congrArg Quiver.Hom.unop
    (toSpanOp_mapComp_inv_unop_hom_inl (ofSpanOpPrelax.mapLoose S₁) (ofSpanOpPrelax.mapLoose S₂))

@[simp, reassoc]
theorem inr_ofSpanOp_mapComp_hom_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    Limits.pushout.inr (ofSpanOpPrelax.mapLoose S₁).right (ofSpanOpPrelax.mapLoose S₂).left ≫
      ((ofSpanOp (C := C)).mapComp S₁ S₂).hom.hom =
      (Span.SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
        S₁.unop S₂.unop).unop := by
  rw [ofSpanOp_mapComp_hom_hom]
  exact congrArg Quiver.Hom.unop
    (toSpanOp_mapComp_inv_unop_hom_inr (ofSpanOpPrelax.mapLoose S₁) (ofSpanOpPrelax.mapLoose S₂))

@[simp, reassoc]
theorem πₗ_unop_ofSpanOp_mapComp_inv_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (Span.SpanBicat.πₗ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
      S₁.unop S₂.unop).unop ≫ ((ofSpanOp (C := C)).mapComp S₁ S₂).inv.hom =
      Limits.pushout.inl (ofSpanOpPrelax.mapLoose S₁).right (ofSpanOpPrelax.mapLoose S₂).left := by
  rw [ofSpanOp_mapComp_inv_hom]
  exact congrArg Quiver.Hom.unop
    (toSpanOp_mapComp_hom_unop_hom_πₗ (ofSpanOpPrelax.mapLoose S₁) (ofSpanOpPrelax.mapLoose S₂))

@[simp, reassoc]
theorem πᵣ_unop_ofSpanOp_mapComp_inv_hom {a b c : (SpanDbl Cᵒᵖ)ᵒᵖ}
    (S₁ : Loose a b) (S₂ : Loose b c) :
    (Span.SpanBicat.πᵣ (X := ⟨a.unop.of⟩) (Y := ⟨b.unop.of⟩) (Z := ⟨c.unop.of⟩)
      S₁.unop S₂.unop).unop ≫ ((ofSpanOp (C := C)).mapComp S₁ S₂).inv.hom =
      Limits.pushout.inr (ofSpanOpPrelax.mapLoose S₁).right (ofSpanOpPrelax.mapLoose S₂).left := by
  rw [ofSpanOp_mapComp_inv_hom]
  exact congrArg Quiver.Hom.unop
    (toSpanOp_mapComp_hom_unop_hom_πᵣ (ofSpanOpPrelax.mapLoose S₁) (ofSpanOpPrelax.mapLoose S₂))

/-- The adjoint equivalence in `DblCat` identifying `CospanDbl C` with `(SpanDbl Cᵒᵖ)ᵒᵖ`, induced
by the mutually strictly inverse pseudo double functors `toSpanOp` and `ofSpanOp`. -/
-- Exposed so `hom` and `inv` reduce definitionally in adjunction types.
@[expose]
noncomputable def spanOpEquivalence :
    Bicategory.Equivalence (DblCat.of (CospanDbl C)) (DblCat.of (SpanDbl Cᵒᵖ)ᵒᵖ) :=
  Bicategory.Equivalence.ofCompEqId toSpanOp ofSpanOp
    toSpanOp_comp_ofSpanOp ofSpanOp_comp_toSpanOp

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

/-- On each globular hom-category, `toSpanOp` followed by the tight-opposite and span
identifications agrees strictly with `looseHomToSpanOp`. -/
theorem toSpanOp_mapHomFunctor_comp_eq_looseHomToSpanOp (a b : CospanDbl C) :
    (toSpanOp (C := C)).mapHomFunctor a b ⋙
        TightOp.looseHomToOp (toSpanOp.obj a) (toSpanOp.obj b) ⋙
        (SpanDbl.toSpanBicatMapIsoCat
          (LooseBicat.mk (SpanDbl.mk (op a.obj)))
          (LooseBicat.mk (SpanDbl.mk (op b.obj)))).functor.op =
      looseHomToSpanOp a b := by
  rw [SpanDbl.toSpanBicatMapIsoCat_functor]
  refine Functor.hext (fun _ => rfl) (fun _ _ α => heq_of_eq ?_)
  apply Quiver.Hom.unop_inj
  apply Span.hom_ext
  have h : (TightOp.Cell.unop
      (((toSpanOp (C := C)).toPrelaxDoubleFunctor.mapHomFunctor a b).map α)).hom =
      α.hom.op := by
    rw [PrelaxDoubleFunctor.mapHomFunctor_map, PrelaxDoubleFunctor.mapGlobular_def,
      TightOp.unop_cast, SpanDbl.cell_cast_hom]
    rfl
  exact h

/-- On each globular hom-category, the inverse span and tight-opposite identifications followed by
`ofSpanOp` agree strictly with `looseHomOfSpanOp`. -/
theorem comp_ofSpanOp_mapHomFunctor_eq_looseHomOfSpanOp (a b : CospanDbl C) :
    (SpanDbl.toSpanBicatMapIsoCat
          (LooseBicat.mk (SpanDbl.mk (op a.obj)))
          (LooseBicat.mk (SpanDbl.mk (op b.obj)))).inverse.op ⋙
        TightOp.looseHomOfOp (toSpanOp.obj a) (toSpanOp.obj b) ⋙
        (ofSpanOp (C := C)).mapHomFunctor (toSpanOp.obj a) (toSpanOp.obj b) =
      looseHomOfSpanOp a b := by
  rw [SpanDbl.toSpanBicatMapIsoCat_inverse]
  refine Functor.hext (fun _ => rfl) (fun _ _ α => heq_of_eq ?_)
  apply cell_ext
  have h : ∀ {m n : LooseHom (toSpanOp.obj a) (toSpanOp.obj b)} (β : m ⟶ n),
      (((ofSpanOp (C := C)).toPrelaxDoubleFunctor.mapHomFunctor
        (toSpanOp.obj a) (toSpanOp.obj b)).map β).hom = (TightOp.Cell.unop β).hom.unop := by
    intro m n β
    rw [PrelaxDoubleFunctor.mapHomFunctor_map, PrelaxDoubleFunctor.mapGlobular_def,
      cast_hom]
    rfl
  exact h _

end Pseudo

end TauCeti.CospanDbl
