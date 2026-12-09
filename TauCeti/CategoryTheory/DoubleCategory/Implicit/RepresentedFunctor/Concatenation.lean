/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Preservation of path concatenation comparisons by represented double functors

A double functor preserving the chosen horizontal representation preserves the non-strict
concatenation comparisons `repCompIso` of arbitrary paths, up to equality isomorphisms along
preservation of path composites and binary generator composites. Applying the same result to
the transposed functor gives the vertical counterpart.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Proposition 3.13.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
/-- Preservation of the chosen binary comparison isomorphism in the horizontal globular
category. -/
theorem map_mulIso {a b c : O₁} (f : @Quiver.Hom O₁ H₁ a b) (g : @Quiver.Hom O₁ H₁ b c) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso (R₁.mulIso f g) =
      eqToIso (HorizontalGlobular.ext (by simp)) ≪≫
        R₂.mulIso (F.hGenerator f) (F.hGenerator g) ≪≫
        eqToIso (HorizontalGlobular.ext (by simp [hF.map_mul])) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell, hF.map_mulIso_hom f g,
    Cell.cast_cast]
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  -- `HorizontalGlobular.ext` path proofs match by proof irrelevance.
  rfl

private theorem horizontalGlobularFunctor_mapIso_hCompIso {a b c : O₁}
    {p₁ q₁ : @Quiver.Path O₁ H₁ a b} {p₂ q₂ : @Quiver.Path O₁ H₁ b c}
    (e₁ : D₁.HorizontalIso p₁ q₁) (e₂ : D₁.HorizontalIso p₂ q₂) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso (D₁.hCompIso e₁ e₂) =
      eqToIso (HorizontalGlobular.ext (F.hMap_comp p₁ p₂)) ≪≫
        D₂.hCompIso
          ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).mapIso e₁)
          ((F.toStrictDoubleFunctor.horizontalGlobularFunctor b c).mapIso e₂) ≪≫
        eqToIso (HorizontalGlobular.ext (F.hMap_comp q₁ q₂)).symm := by
  apply Iso.ext
  have h := (NatIso.naturality_2
    (F.toStrictDoubleFunctor.horizontalCompComparison a b c)
    (Iso.prod e₁ e₂).hom).symm
  simp only [Functor.comp_map, Functor.prod_map, Iso.prod_hom,
    StrictDoubleFunctor.horizontalCompComparison_hom_app,
    StrictDoubleFunctor.horizontalCompComparison_inv_app] at h
  erw [D₁.hCompIso_def, D₂.hCompIso_def]
  simp only [Iso.trans_hom, eqToIso.hom]
  exact h

include hF in
private theorem map_hCompIso_repIso {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
        (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)) =
      eqToIso (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) ≪≫
        D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge)) ≪≫
        eqToIso (HorizontalGlobular.ext
          ((F.hMap_comp (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge))
              (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep q.edge))).trans
            (congrArg₂ (edgeComp (pathCategory O₂ H₂))
              ((F.hMap_toPath (R₁.rep p.edge)).trans
                (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge)))
              ((F.hMap_toPath (R₁.rep q.edge)).trans
                (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))))).symm) := by
  rw [horizontalGlobularFunctor_mapIso_hCompIso, hF.map_repIso p.edge, hF.map_repIso q.edge,
    D₂.hCompIso_trans]
  have hp := D₂.hCompFunctor_mapIso_prod_eqToIso
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep p.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))).symm)
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep q.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))).symm)
  erw [← D₂.hCompIso_def] at hp
  erw [hp, Iso.trans_assoc, eqToIso_trans]

include hF in
private theorem map_repCompIso_rhs {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    ((D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
        (@eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
            ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.rep (F.hMap_comp p.edge q.edge))) ≪≫
          R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
          @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
            ((congrArg₂ R₂.mul (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm).trans
              (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm))).hom =
      eqToHom (congrArg (D₂.singletonFunctor (F.obj a) (F.obj c)).obj
        ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
          (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))) ≫
        ((R₂.repIso (@Quiver.Path.comp O₂ H₂ _ _ _ (F.hMap p.edge) (F.hMap q.edge))).inv ≫
          (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
          (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom) ≫
        eqToHom (congrArg (D₂.singletonFunctor (F.obj a) (F.obj c)).obj
          ((congrArg₂ R₂.mul (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm).trans
            (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm)) := by
  rw [Functor.mapIso_hom]
  erw [inducedFunctor_map, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom,
    InducedCategory.comp_hom, InducedCategory.comp_hom,
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom, R₂.repCompIso_hom_hom]

include hF in
private theorem map_repCompIso_globular {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
        ((D₁.singletonFunctor a c).map (R₁.repCompIso p q).hom) =
      eqToHom (HorizontalGlobular.ext
          ((F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
                (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))))) ≫
        ((R₂.repIso (@Quiver.Path.comp O₂ H₂ _ _ _ (F.hMap p.edge) (F.hMap q.edge))).inv ≫
          (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
          (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom) ≫
        eqToHom (HorizontalGlobular.ext
          ((F.hMap_toPath (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge))).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
              ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
                (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)))))).symm := by
  have h_inv := congrArg Iso.inv
    (hF.map_repIso (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))
  have h_hComp := congrArg Iso.hom (map_hCompIso_repIso hF p q)
  have h_mul := congrArg Iso.hom (hF.map_mulIso (R₁.rep p.edge) (R₁.rep q.edge))
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv] at h_inv
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom] at h_mul
  erw [Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom] at h_hComp
  have hnat₁ := eqToHom_iso_inv_naturality
    (fun x : @Quiver.Path O₂ H₂ (F.obj a) (F.obj c) ↦ R₂.repIso x)
    (F.hMap_comp p.edge q.edge)
  have hnat₂ := eqToHom_iso_hom_naturality
    (fun fg : (@Quiver.Hom O₂ H₂ (F.obj a) (F.obj b)) ×
        (@Quiver.Hom O₂ H₂ (F.obj b) (F.obj c)) ↦ R₂.mulIso fg.1 fg.2)
    (congrArg₂ Prod.mk (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm)
  dsimp only at hnat₂
  have h_lhs :
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
          ((D₁.singletonFunctor a c).map (R₁.repCompIso p q).hom) =
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
            (R₁.repIso (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).inv ≫
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
            (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)).hom ≫
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
            (R₁.mulIso (R₁.rep p.edge) (R₁.rep q.edge)).hom := by
    rw [show (D₁.singletonFunctor a c).map (R₁.repCompIso p q).hom = _ from
      R₁.repCompIso_hom_hom p q, Functor.map_comp, Functor.map_comp]
  rw [h_lhs, h_inv, h_hComp, h_mul]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (R₂.repIso _).inv, hnat₁, Category.assoc, eqToHom_trans_assoc, Category.assoc]
  congr 1
  congr 1
  erw [eqToHom_trans_assoc]
  congr 1
  erw [← Category.assoc, ← hnat₂, Category.assoc, eqToHom_trans]
  -- Remaining `eqToHom` path proofs agree by proof irrelevance.
  rfl

include hF in
/-- A double functor preserving horizontal representations preserves the concatenation
comparison `repCompIso` up to equality isomorphisms identifying the composite paths and
binary generator composites. -/
theorem map_repCompIso {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
            (congrArg R₂.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.mul (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm).trans
            (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm) := by
  apply (D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso_injective
  have heq := (NatIso.naturality_2 (F.horizontalGeneratorComparison a c)
    (R₁.repCompIso p q).hom).symm
  simp only [Functor.comp_map,
    ImplicitDoubleFunctor.horizontalGeneratorComparison_hom_app,
    ImplicitDoubleFunctor.horizontalGeneratorComparison_inv_app] at heq
  apply Iso.ext
  erw [Functor.mapIso_hom, Functor.mapIso_hom, heq, map_repCompIso_rhs hF p q,
    map_repCompIso_globular hF p q]
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  -- Remaining `eqToHom` path proofs agree by proof irrelevance.
  rfl

include hF in
/-- Mapping the forward `repCompIso` cell agrees with `repCompIso` of the mapped paths
after transporting all four boundaries. -/
theorem map_repCompIso_hom_cell {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    F.map (R₁.repCompIso p q).hom.hom.cell =
      ((R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom.hom.cell).cast
        ((F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.rep (F.hMap_comp p.edge q.edge))))).symm
        ((F.hMap_toPath (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
              (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge))))).symm
        (F.vMap_id a).symm (F.vMap_id c).symm :=
  F.map_cell_of_horizontalGeneratorFunctor_map_eq
    (hf := (hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
      (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))
    (hg := (congrArg₂ R₂.mul (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm).trans
      (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).symm)
    (congrArg Iso.hom (hF.map_repCompIso p q))

include hF in
/-- Mapping the inverse `repCompIso` cell agrees with the inverse `repCompIso` of the
mapped paths after transporting all four boundaries. -/
theorem map_repCompIso_inv_cell {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    F.map (R₁.repCompIso p q).inv.hom.cell =
      ((R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).inv.hom.cell).cast
        ((F.hMap_toPath (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
              (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge))))).symm
        ((F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.rep (F.hMap_comp p.edge q.edge))))).symm
        (F.vMap_id a).symm (F.vMap_id c).symm :=
  F.map_cell_of_horizontalGeneratorFunctor_map_eq
    (hf := (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
      (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)))
    (hg := ((hF.map_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
      (congrArg R₂.rep (F.hMap_comp p.edge q.edge))).symm)
    (by
      simpa only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc] using
        congrArg Iso.inv (hF.map_repCompIso p q))

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Cell formula for mapping the forward vertical `repCompIso`. -/
theorem map_vertical_repCompIso_hom_cell (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c : O₁} (p : D₁.VerticalGlobular a b) (q : D₁.VerticalGlobular b c) :
    F.map (R₁.vertical.repCompIso p q).hom.hom.cell =
      ((R₂.vertical.repCompIso ⟨F.vMap p.edge⟩ ⟨F.vMap q.edge⟩).hom.hom.cell).cast
        (F.hMap_id a).symm (F.hMap_id c).symm
        ((F.vMap_toPath (R₁.vertical.rep (@Quiver.Path.comp O₁ V₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
            ((F.vGenerator_rep (@Quiver.Path.comp O₁ V₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.vertical.rep (F.vMap_comp p.edge q.edge))))).symm
        ((F.vMap_toPath (R₁.vertical.mul (R₁.vertical.rep p.edge)
            (R₁.vertical.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
            ((F.vertical.map_mul (R₁.vertical.rep p.edge) (R₁.vertical.rep q.edge)).trans
              (congrArg₂ R₂.vertical.mul (F.vGenerator_rep p.edge)
                (F.vGenerator_rep q.edge))))).symm := by
  have h := F.vertical.map_repCompIso_hom_cell p q
  erw [DoubleCategoryStruct.transpose_cast] at h
  exact h

/-- Cell formula for mapping the inverse vertical `repCompIso`. -/
theorem map_vertical_repCompIso_inv_cell (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c : O₁} (p : D₁.VerticalGlobular a b) (q : D₁.VerticalGlobular b c) :
    F.map (R₁.vertical.repCompIso p q).inv.hom.cell =
      ((R₂.vertical.repCompIso ⟨F.vMap p.edge⟩ ⟨F.vMap q.edge⟩).inv.hom.cell).cast
        (F.hMap_id a).symm (F.hMap_id c).symm
        ((F.vMap_toPath (R₁.vertical.mul (R₁.vertical.rep p.edge)
            (R₁.vertical.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
            ((F.vertical.map_mul (R₁.vertical.rep p.edge) (R₁.vertical.rep q.edge)).trans
              (congrArg₂ R₂.vertical.mul (F.vGenerator_rep p.edge)
                (F.vGenerator_rep q.edge))))).symm
        ((F.vMap_toPath (R₁.vertical.rep (@Quiver.Path.comp O₁ V₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _)
            ((F.vGenerator_rep (@Quiver.Path.comp O₁ V₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.vertical.rep (F.vMap_comp p.edge q.edge))))).symm := by
  have h := F.vertical.map_repCompIso_inv_cell p q
  erw [DoubleCategoryStruct.transpose_cast] at h
  exact h

end TauCeti.RepresentedImplicitDoubleFunctor
