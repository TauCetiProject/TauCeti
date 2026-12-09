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

private theorem singletonFunctor_mapIso_eqToIso {a b : O₂}
    {x y : D₂.HorizontalGenerator a b} (h : x = y) :
    (D₂.singletonFunctor a b).mapIso
        (@eqToIso (D₂.HorizontalGenerator a b) inferInstance _ _ h) =
      eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) h)) := by
  subst h
  apply Iso.ext
  exact (D₂.singletonFunctor a b).map_id x

include hF in
private theorem repIso_hMap_eq {a b : O₁} (p : @Quiver.Path O₁ H₁ a b) :
    R₂.repIso (F.hMap p) =
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).mapIso (R₁.repIso p) ≪≫
        eqToIso (HorizontalGlobular.ext (F.hMap_toPath (R₁.rep p))) ≪≫
        eqToIso (HorizontalGlobular.ext
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))) := by
  rw [hF.map_repIso p]
  -- Unfold `toStrictDoubleFunctor` vs `F.hMap` across `eqToIso_trans`.
  erw [Iso.trans_assoc, eqToIso_trans, eqToIso_trans, eqToIso_refl, Iso.trans_refl]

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
      rw [R₁.repFunctor_map_hom α] at hnat
      have hF0 :=
        (eqToIso (HorizontalGlobular.ext (F.hMap_toPath (R₁.rep q.edge)))).symm.eq_comp_inv.mpr
          hnat
      -- Unfold `horizontalGeneratorFunctor.obj` inside `eqToHom` to reassociate `hF0`.
      erw [Iso.symm_inv, eqToIso.hom, Category.assoc] at hF0
      dsimp only [Functor.comp_map, Functor.comp_obj, HorizontalRepresentation.repFunctor_obj,
        horizontalGeneratorFunctor_obj]
      rw [Functor.map_comp, Functor.map_comp]
      -- Unfold `horizontalGlobularFunctor.obj` inside the equality-map endpoints.
      erw [(Functor.mapIso_hom (D₂.singletonFunctor (F.obj a) (F.obj b)) _).symm.trans
          (congrArg Iso.hom (singletonFunctor_mapIso_eqToIso (D₂ := D₂) (hF.map_rep q.edge))),
        (Functor.mapIso_hom (D₂.singletonFunctor (F.obj a) (F.obj b)) _).symm.trans
          (congrArg Iso.hom (singletonFunctor_mapIso_eqToIso (D₂ := D₂) (hF.map_rep p.edge)))]
      dsimp only [singletonFunctor, inducedFunctor_map]
      rw [hF0, R₂.repFunctor_map_hom
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)]
      -- Unfold `horizontalGlobularFunctor.obj` inside `repFunctor_map_hom`.
      erw [Functor.map_comp, Functor.map_comp, hpInv, hq]
      -- Cancel boundary `eqToHom`s via `Category.assoc` and `eqToHom_trans`.
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
      · congr 1
      · exact HorizontalGlobular.ext
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge)))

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
private theorem map_repCompIso_conj {a b c : O₁} (p : D₁.HorizontalGlobular a b)
    (q : D₁.HorizontalGlobular b c) :
    @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((hF.map_rep (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)).trans
            (congrArg R₂.rep (F.hMap_comp p.edge q.edge))).symm ≪≫
        (F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q) ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)).symm.trans
            (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm).symm =
      R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ := by
  refine ((R₂.repCompIso_eq_iff ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ _).mpr ?_).symm
  -- Unfold `Bicategory.homCategory` / `hGenerator` across `mapIso_trans`,
  -- `singletonFunctor_mapIso_eqToIso`, and `singletonFunctor_mapIso_horizontalGeneratorFunctor`.
  erw [Functor.mapIso_trans, Functor.mapIso_trans,
    singletonFunctor_mapIso_eqToIso (D₂ := D₂) _,
    singletonFunctor_mapIso_eqToIso (D₂ := D₂) _,
    F.singletonFunctor_mapIso_horizontalGeneratorFunctor (R₁.repCompIso p q)]
  let hc : F.hMap (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge) =
      @Quiver.Path.comp O₂ H₂ _ _ _ (F.hMap p.edge) (F.hMap q.edge) := F.hMap_comp p.edge q.edge
  dsimp only [HorizontalGlobular.edge]
  rw [R₂.repIso_congr hc.symm, hF.repIso_hMap_eq (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge)]
  apply Iso.ext
  -- Cancel the interior transports so `(F.horizontalGlobularFunctor a c).mapIso` composes cleanly.
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← Category.assoc ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
      (R₁.repIso (@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge))).hom,
    ← Iso.trans_hom, ← Functor.mapIso_trans, R₁.repIso_comp_trans_mapIso_repCompIso p q,
    Functor.mapIso_trans, Iso.trans_hom, F.toStrictDoubleFunctor.map_hCompIso,
    hF.map_repIso p.edge, hF.map_repIso q.edge, hF.map_mulIso,
    R₂.mulIso_congr (hF.map_rep p.edge) (hF.map_rep q.edge), D₂.hCompIso_trans]
  let hp := congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge)
  let hq := congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge)
  erw [D₂.hCompIso_eqToIso ((F.hMap_toPath (R₁.rep p.edge)).trans hp).symm
      ((F.hMap_toPath (R₁.rep q.edge)).trans hq).symm,
    D₂.hCompIso_eqToIso hp hq]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    eqToIso.hom]
  dsimp only [StrictDoubleFunctor.horizontalGlobularFunctor, edgeComp]
  simp only [Iso.trans_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Cancel the remaining generator-equality `eqToHom` transports across `R₂.mulIso`.
  erw [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans_assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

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
  erw [← hF.map_repCompIso_conj p q,
    Iso.trans_assoc _ _ (@eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _ _),
    ← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans, Iso.trans_assoc,
    eqToIso_trans, eqToIso_refl, Iso.trans_refl]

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
