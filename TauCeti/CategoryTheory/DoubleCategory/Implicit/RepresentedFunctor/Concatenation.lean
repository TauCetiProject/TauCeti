/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Preservation of path-concatenation comparisons

An implicit double functor preserving chosen horizontal nullary and binary generator composites
together with their comparisons commutes with the recursive path reduction functor `repFunctor`
via a canonical natural isomorphism `repFunctorComparison`, and preserves the recursive
concatenation comparisons `repCompIso` up to boundary transports.

Applying the horizontal results to the transposed represented functor supplies the vertical
preservation law `map_vertical_repCompIso`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}

namespace ImplicitDoubleFunctor

namespace PreservesHorizontalRepresentation

variable {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- A functor preserving a horizontal representation commutes with the recursive path
reduction functor via the equality of mapped representing generators. -/
def repFunctorComparison (a b : O₁) :
    R₁.repFunctor a b ⋙ F.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.repFunctor (F.obj a) (F.obj b) :=
  NatIso.ofComponents
    (fun p ↦ @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
      (hF.map_rep p.edge))
    (by
      intro p q α
      apply (D₂.singletonFunctor (F.obj a) (F.obj b)).map_injective
      have hnat := (F.horizontalGeneratorComparison a b).hom.naturality
        ((R₁.repFunctor a b).map α)
      have hq := congrArg Iso.hom (hF.map_repIso q.edge)
      have hpInv := hF.map_repIso_inv p.edge
      dsimp only [Functor.comp_map, HorizontalRepresentation.repFunctor_obj] at hnat
      simp only [horizontalGeneratorComparison_hom_app] at hnat
      dsimp only [singletonFunctor, inducedFunctor_map] at hnat
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom] at hq
      have hF0 :
          ((F.horizontalGeneratorFunctor a b).map ((R₁.repFunctor a b).map α)).hom =
            eqToHom (HorizontalGlobular.ext (F.hMap_toPath (R₁.rep p.edge))).symm ≫
              (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
                  ((R₁.repIso p.edge).inv ≫ α ≫ (R₁.repIso q.edge).hom) ≫
                eqToHom (HorizontalGlobular.ext (F.hMap_toPath (R₁.rep q.edge))) := by
        rw [R₁.repFunctor_map_hom α] at hnat
        have h :=
          (eqToIso (HorizontalGlobular.ext (F.hMap_toPath (R₁.rep q.edge)))).symm.eq_comp_inv.mpr
            hnat
        -- Unfold `horizontalGeneratorFunctor.obj` inside `eqToHom` to reassociate `h`.
        erw [Iso.symm_inv, eqToIso.hom, Category.assoc] at h
        exact h
      dsimp only [Functor.comp_map]
      rw [Functor.map_comp, Functor.map_comp]
      -- Unfold `horizontalGeneratorFunctor.obj` / `repFunctor_obj` to expose `eqToIso.hom`.
      erw [eqToIso.hom, eqToIso.hom, eqToHom_map (D₂.singletonFunctor (F.obj a) (F.obj b)),
        eqToHom_map (D₂.singletonFunctor (F.obj a) (F.obj b))]
      dsimp only [singletonFunctor, inducedFunctor_map]
      rw [hF0, R₂.repFunctor_map_hom
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)]
      -- Unfold `horizontalGlobularFunctor.obj` inside `repFunctor_map_hom`.
      erw [Functor.map_comp, Functor.map_comp, hpInv, hq]
      -- Unfold `horizontalGlobularFunctor.obj` / `eqToHom` object maps to cancel `eqToHom`s.
      repeat erw [Category.assoc]
      erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl)

@[simp]
theorem repFunctorComparison_hom_app (a b : O₁) (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).hom.app p =
      @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
        (hF.map_rep p.edge) :=
  (rfl)

@[simp]
theorem repFunctorComparison_inv_app (a b : O₁) (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).inv.app p =
      @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _
        (hF.map_rep p.edge).symm :=
  (rfl)

include hF in
private theorem map_repCompIso_lhs {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    (((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
          (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))).hom ≫
        eqToHom (HorizontalGlobular.ext (F.hMap_toPath
          (R₁.rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))))) ≫
      ((D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
        ((F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q))).hom =
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) ≫
        (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
          (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom ≫
            eqToHom (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
                (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm))) := by
  have h1 := F.singletonFunctor_mapIso_horizontalGeneratorFunctor (R₁.repCompIso p q)
  have hcomp := R₁.repIso_comp_trans_mapIso_repCompIso p q
  have hhc := F.toStrictDoubleFunctor.map_hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)
  have hmul := hF.map_mulIso (R₁.rep p.edge) (R₁.rep q.edge)
  have hmulc := R₂.mulIso_congr (hF.map_rep p.edge) (hF.map_rep q.edge)
  rw [h1]
  simp only [Iso.trans_hom, eqToIso.hom]
  -- Unfold `horizontalGlobularFunctor.obj` and `singletonFunctor.obj` across path transports.
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc _ ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso _).hom,
    ← Iso.trans_hom, ← Functor.mapIso_trans, hcomp, Functor.mapIso_trans, Iso.trans_hom, hhc,
    hF.map_repIso p.edge, hF.map_repIso q.edge, hmul, hmulc, D₂.hCompIso_trans]
  -- Unfold `horizontalGlobularFunctor.obj` / `edgeComp` to normalize `≪≫` and `eqToHom`s.
  erw [D₂.hCompIso_eqToIso
      ((F.hMap_toPath (R₁.rep p.edge)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))).symm
      ((F.hMap_toPath (R₁.rep q.edge)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))).symm,
    D₂.hCompIso_eqToIso
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))]
  repeat erw [Iso.trans_hom]
  repeat erw [eqToIso.hom]
  repeat erw [Category.assoc]
  repeat erw [eqToHom_trans_assoc]
  repeat erw [eqToHom_trans]
  erw [eqToHom_refl, Category.id_comp]
  rfl

include hF in
private theorem map_repCompIso_rhs {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    (((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
          (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))).hom ≫
        eqToHom (HorizontalGlobular.ext (F.hMap_toPath
          (R₁.rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))))) ≫
      ((D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
        (@eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
            ((hF.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
              (congrArg R₂.rep (F.hMap_comp p.edge q.edge))) ≪≫
          R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
          @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
            ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
              (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm))).hom =
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) ≫
        (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
          (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom ≫
            eqToHom (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
                (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm))) := by
  have hc := congrArg Iso.hom
    (HorizontalRepresentation.repIso_comp_trans_mapIso_repCompIso R₂
      ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩)
  -- Unfold `singletonFunctor.mapIso` over `eqToIso ≪≫ repCompIso ≪≫ eqToIso` before rewriting.
  erw [Functor.mapIso_trans, Functor.mapIso_trans, eqToIso_map (D₂.singletonFunctor _ _),
    eqToIso_map (D₂.singletonFunctor _ _)]
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [hF.map_repIso (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)]
  -- Unfold `edgeComp` and `horizontalGlobularFunctor.obj` to cancel the path transports.
  erw [R₂.repIso_congr (F.hMap_comp p.edge q.edge), Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    eqToIso.hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Category.assoc _ ((D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso _).hom,
    ← Iso.trans_hom, hc]
  simp only [Iso.trans_hom, Category.assoc]
  rfl

include hF in
/-- An implicit double functor preserving a horizontal representation preserves the recursive
path-concatenation comparisons up to boundary transports. -/
theorem map_repCompIso {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((hF.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
            (congrArg R₂.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
            (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm) := by
  apply (D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso_injective
  apply Iso.ext
  -- Unfold `horizontalGlobularFunctor.obj` to cancel the common `repIso` prefix.
  erw [← cancel_epi ((((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
      (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))).hom ≫
    eqToHom (HorizontalGlobular.ext
      (F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))))))]
  exact (hF.map_repCompIso_lhs p q).trans (hF.map_repCompIso_rhs p q).symm

end PreservesHorizontalRepresentation

end ImplicitDoubleFunctor

namespace RepresentedImplicitDoubleFunctor

variable {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented implicit double functor preserves the horizontal path-concatenation comparisons
up to boundary transports. -/
theorem map_horizontal_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.horizontal.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.horizontal.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
            (congrArg R₂.horizontal.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.horizontal.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.horizontal.mul (F.horizontal.map_rep p.edge)
              (F.horizontal.map_rep q.edge)).symm.trans
            (F.horizontal.map_mul (R₁.horizontal.rep p.edge)
              (R₁.horizontal.rep q.edge)).symm) :=
  F.horizontal.map_repCompIso p q

/-- A represented implicit double functor preserves the vertical path-concatenation comparisons
up to boundary transports, via the transposed horizontal law. -/
theorem map_vertical_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (l : D₁.transpose.HorizontalGlobular a b) (m : D₁.transpose.HorizontalGlobular b c) :
    (F.verticalGeneratorFunctor a c).mapIso (R₁.vertical.repCompIso l m) =
      @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.vertical.map_rep (@Quiver.Path.comp O₁ V₁ a b c l.edge m.edge)).trans
            (congrArg R₂.vertical.rep (F.vMap_comp l.edge m.edge))) ≪≫
        R₂.vertical.repCompIso ⟨F.vMap l.edge⟩ ⟨F.vMap m.edge⟩ ≪≫
        @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.vertical.mul (F.vertical.map_rep l.edge)
              (F.vertical.map_rep m.edge)).symm.trans
            (F.vertical.map_mul (R₁.vertical.rep l.edge)
              (R₁.vertical.rep m.edge)).symm) :=
  F.vertical.map_repCompIso l m

end RepresentedImplicitDoubleFunctor

end TauCeti
