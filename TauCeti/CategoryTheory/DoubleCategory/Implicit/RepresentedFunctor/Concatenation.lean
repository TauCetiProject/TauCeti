/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction

/-!
# Preservation of path concatenation comparisons by represented double functors

A double functor preserving the chosen horizontal representation preserves the non-strict
concatenation comparisons `repCompIso` of arbitrary paths, up to equality isomorphisms along
preservation of path composites and binary generator composites. Applying the same result to
the transposed functor gives the vertical counterpart, and combining both yields preservation
of the four-sided cell reduction `reduceCellEquiv`.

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

private theorem mulIso_eqToHom {a b c : O₂} {f₁ f₂ : @Quiver.Hom O₂ H₂ a b}
    {g₁ g₂ : @Quiver.Hom O₂ H₂ b c} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    eqToIso (HorizontalGlobular.ext
        (congrArg₂ (edgeComp (pathCategory O₂ H₂))
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hf)
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hg))) ≪≫
        R₂.mulIso f₂ g₂ =
      R₂.mulIso f₁ g₁ ≪≫ eqToIso (HorizontalGlobular.ext
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (congrArg₂ R₂.mul hf hg))) := by
  subst hf hg
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem hCompFunctor_mapIso_prod_eqToIso {a b c : O₂}
    {p₁ p₂ : D₂.HorizontalGlobular a b} {q₁ q₂ : D₂.HorizontalGlobular b c}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    D₂.hCompFunctor.mapIso (Iso.prod (eqToIso hp) (eqToIso hq)) =
      eqToIso (HorizontalGlobular.ext (congrArg₂ (edgeComp (pathCategory O₂ H₂))
        (congrArg HorizontalGlobular.edge hp) (congrArg HorizontalGlobular.edge hq))) := by
  subst hp hq
  apply Iso.ext
  exact D₂.hCompFunctor.map_id (p₁, q₁)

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
  rfl

include hF in
private theorem map_hCompFunctor_repIso {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    D₂.hCompFunctor.map
        (Prod.mkHom ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
            (R₁.repIso p.edge).hom)
          ((F.toStrictDoubleFunctor.horizontalGlobularFunctor b c).map
            (R₁.repIso q.edge).hom)) =
      (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
        eqToHom (HorizontalGlobular.ext (congrArg₂ (edgeComp (pathCategory O₂ H₂))
          (congrArg HorizontalGlobular.edge (HorizontalGlobular.ext
            ((F.hMap_toPath (R₁.rep p.edge)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))).symm))
          (congrArg HorizontalGlobular.edge (HorizontalGlobular.ext
            ((F.hMap_toPath (R₁.rep q.edge)).trans
              (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))).symm)))) := by
  have hpIso := congrArg Iso.hom (hF.map_repIso p.edge)
  have hqIso := congrArg Iso.hom (hF.map_repIso q.edge)
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom] at hpIso hqIso
  rw [hpIso, hqIso]
  have hcomp2 := D₂.hCompFunctor.map_comp
    (Prod.mkHom (R₂.repIso (F.hMap p.edge)).hom (R₂.repIso (F.hMap q.edge)).hom)
    (Prod.mkHom
      (eqToHom (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep p.edge)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))).symm))
      (eqToHom (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep q.edge)).trans
        (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))).symm)))
  erw [hcomp2]
  have hp := congrArg Iso.hom (hCompFunctor_mapIso_prod_eqToIso (D₂ := D₂)
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep p.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p.edge))).symm)
    (HorizontalGlobular.ext ((F.hMap_toPath (R₁.rep q.edge)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q.edge))).symm))
  simp only [Functor.mapIso_hom, Iso.prod_hom, eqToIso.hom] at hp
  erw [hp, D₂.hCompIso_def]
  rfl

include hF in
private theorem map_repIso_hComp_aux {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
        (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge))).hom ≫
      ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).mapIso
        (R₁.mulIso (R₁.rep p.edge) (R₁.rep q.edge))).hom =
      eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) ≫
        (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
        (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom ≫
        eqToHom (HorizontalGlobular.ext
          ((F.hMap_toPath _).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
              (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge))))).symm) := by
  have hcomp := D₁.hCompIso_def (R₁.repIso p.edge) (R₁.repIso q.edge)
  have hnat := (F.toStrictDoubleFunctor.horizontalCompComparison a b c).hom.naturality
    (Iso.prod (R₁.repIso p.edge) (R₁.repIso q.edge)).hom
  simp only [Functor.comp_map, Functor.prod_map,
    StrictDoubleFunctor.horizontalCompComparison_hom_app] at hnat
  have hcomp_eq :
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
          (D₁.hCompFunctor.map (Iso.prod (R₁.repIso p.edge) (R₁.repIso q.edge)).hom) =
        eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge)) ≫
          D₂.hCompFunctor.map
            (Prod.mkHom ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
                (R₁.repIso p.edge).hom)
              ((F.toStrictDoubleFunctor.horizontalGlobularFunctor b c).map
                (R₁.repIso q.edge).hom)) ≫
          eqToHom (HorizontalGlobular.ext
            (F.hMap_comp (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p.edge))
              (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep q.edge)))).symm := by
    erw [← Category.assoc, ← hnat, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  erw [Functor.mapIso_hom, hcomp, Functor.mapIso_hom, hcomp_eq]
  have hmul := congrArg Iso.hom (hF.map_mulIso (R₁.rep p.edge) (R₁.rep q.edge))
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom] at hmul
  dsimp only [Functor.mapIso_hom]
  erw [hmul, Category.assoc, Category.assoc]
  -- Replace the right transport of `horizontalCompComparison` with `map_hCompFunctor_repIso`.
  erw [map_hCompFunctor_repIso hF p q, Category.assoc]
  congr 2
  have hmeq := congrArg Iso.hom (mulIso_eqToHom (R₂ := R₂)
    (hF.map_rep p.edge).symm (hF.map_rep q.edge).symm)
  simp only [Iso.trans_hom, eqToIso.hom] at hmeq
  erw [← Category.assoc (eqToHom _) (eqToHom _) ((R₂.mulIso _ _).hom ≫ _), eqToHom_trans,
    ← Category.assoc (eqToHom _) (eqToHom _) ((R₂.mulIso _ _).hom ≫ _), eqToHom_trans,
    ← Category.assoc (eqToHom _) ((R₂.mulIso _ _).hom), hmeq, Category.assoc, eqToHom_trans]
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
  apply Iso.ext
  have hnat := (F.horizontalGeneratorComparison a c).hom.naturality (R₁.repCompIso p q).hom
  simp only [Functor.comp_map, ImplicitDoubleFunctor.horizontalGeneratorComparison_hom_app] at hnat
  have heq :
      ((D₂.singletonFunctor (F.obj a) (F.obj c)).mapIso
          ((F.horizontalGeneratorFunctor a c).mapIso (R₁.repCompIso p q))).hom =
        eqToHom (HorizontalGlobular.ext
            (F.hMap_toPath (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)))).symm ≫
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
            ((D₁.singletonFunctor a c).mapIso (R₁.repCompIso p q)).hom ≫
          eqToHom (HorizontalGlobular.ext
            (F.hMap_toPath (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge)))) := by
    erw [← Category.assoc, ← hnat, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  rw [heq]
  have hR₁ : ((D₁.singletonFunctor a c).mapIso (R₁.repCompIso p q)).hom =
      (R₁.repIso (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).inv ≫
        (D₁.hCompIso (R₁.repIso p.edge) (R₁.repIso q.edge)).hom ≫
        (R₁.mulIso (R₁.rep p.edge) (R₁.rep q.edge)).hom :=
    R₁.repCompIso_hom_hom p q
  erw [hR₁, Functor.map_comp]
  erw [Functor.map_comp]
  have hinv := hF.map_repIso_inv (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)
  erw [Category.assoc ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a c).map
      (R₁.repIso (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).inv),
    map_repIso_hComp_aux hF p q, hinv, Category.assoc,
    Category.assoc (eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge))),
    ← Category.assoc (R₂.repIso (F.hMap (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).inv
      (eqToHom (HorizontalGlobular.ext (F.hMap_comp p.edge q.edge))),
    (R₂.eqToHom_comp_repIso_inv (F.hMap_comp p.edge q.edge)).symm]
  repeat erw [Category.assoc]
  erw [← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_trans]
  erw [Category.assoc (eqToHom _) (R₂.repIso _).inv]
  erw [← Category.assoc (eqToHom _), eqToHom_trans]
  have hR₂ : (D₂.singletonFunctor (F.obj a) (F.obj c)).map
      (R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom =
      (R₂.repIso (edgeComp (pathCategory O₂ H₂) (F.hMap p.edge) (F.hMap q.edge))).inv ≫
        (D₂.hCompIso (R₂.repIso (F.hMap p.edge)) (R₂.repIso (F.hMap q.edge))).hom ≫
        (R₂.mulIso (R₂.rep (F.hMap p.edge)) (R₂.rep (F.hMap q.edge))).hom :=
    R₂.repCompIso_hom_hom ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩
  erw [Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
    Functor.map_comp, eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_map, hR₂,
    Category.assoc, Category.assoc]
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
        (F.vMap_id a).symm (F.vMap_id c).symm := by
  have h := congrArg
    (fun e : (F.horizontalGeneratorFunctor a c).obj
          (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)) ≅
        (F.horizontalGeneratorFunctor a c).obj (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge)) ↦
      e.hom.hom.cell)
    (hF.map_repCompIso p q)
  simp only [Iso.trans_hom, Functor.mapIso_hom, InducedCategory.comp_hom, eqToIso.hom,
    horizontalGeneratorFunctor_map_hom_cell] at h
  erw [StrictDoubleCategory.horizontalGenerator_eqToHom_hom,
    StrictDoubleCategory.horizontalGenerator_eqToHom_hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell] at h
  exact eq_of_heq ((Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans ((Cell.cast_heq ..).trans (Cell.cast_heq ..).symm)))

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
        (F.vMap_id a).symm (F.vMap_id c).symm := by
  have h := congrArg
    (fun e : (F.horizontalGeneratorFunctor a c).obj
          (R₁.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)) ≅
        (F.horizontalGeneratorFunctor a c).obj (R₁.mul (R₁.rep p.edge) (R₁.rep q.edge)) ↦
      e.inv.hom.cell)
    (hF.map_repCompIso p q)
  simp only [Iso.trans_inv, Functor.mapIso_inv, InducedCategory.comp_hom, eqToIso.inv,
    Category.assoc, horizontalGeneratorFunctor_map_hom_cell] at h
  erw [StrictDoubleCategory.horizontalGenerator_eqToHom_hom,
    StrictDoubleCategory.horizontalGenerator_eqToHom_hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell] at h
  exact eq_of_heq ((Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans ((Cell.cast_heq ..).trans (Cell.cast_heq ..).symm)))

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- A represented implicit double functor preserves horizontal `repCompIso` up to the
equality isomorphisms identifying composite paths and composites of generators. -/
theorem map_horizontal_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).mapIso (R₁.horizontal.repCompIso p q) =
      @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.hGenerator_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
            (congrArg R₂.horizontal.rep (F.hMap_comp p.edge q.edge))) ≪≫
        R₂.horizontal.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩ ≪≫
        @eqToIso (D₂.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.horizontal.mul (F.hGenerator_rep p.edge).symm
            (F.hGenerator_rep q.edge).symm).trans
            (F.horizontal.map_mul (R₁.horizontal.rep p.edge)
              (R₁.horizontal.rep q.edge)).symm) :=
  F.horizontal.map_repCompIso p q

/-- Cell formula for mapping the forward horizontal `repCompIso`. -/
theorem map_horizontal_repCompIso_hom_cell (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c : O₁} (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    F.map (R₁.horizontal.repCompIso p q).hom.hom.cell =
      ((R₂.horizontal.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom.hom.cell).cast
        ((F.hMap_toPath (R₁.horizontal.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((F.hGenerator_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.horizontal.rep (F.hMap_comp p.edge q.edge))))).symm
        ((F.hMap_toPath (R₁.horizontal.mul (R₁.horizontal.rep p.edge)
            (R₁.horizontal.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((F.horizontal.map_mul (R₁.horizontal.rep p.edge) (R₁.horizontal.rep q.edge)).trans
              (congrArg₂ R₂.horizontal.mul (F.hGenerator_rep p.edge)
                (F.hGenerator_rep q.edge))))).symm
        (F.vMap_id a).symm (F.vMap_id c).symm :=
  F.horizontal.map_repCompIso_hom_cell p q

/-- Cell formula for mapping the inverse horizontal `repCompIso`. -/
theorem map_horizontal_repCompIso_inv_cell (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b c : O₁} (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    F.map (R₁.horizontal.repCompIso p q).inv.hom.cell =
      ((R₂.horizontal.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).inv.hom.cell).cast
        ((F.hMap_toPath (R₁.horizontal.mul (R₁.horizontal.rep p.edge)
            (R₁.horizontal.rep q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((F.horizontal.map_mul (R₁.horizontal.rep p.edge) (R₁.horizontal.rep q.edge)).trans
              (congrArg₂ R₂.horizontal.mul (F.hGenerator_rep p.edge)
                (F.hGenerator_rep q.edge))))).symm
        ((F.hMap_toPath (R₁.horizontal.rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge))).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((F.hGenerator_rep (@Quiver.Path.comp O₁ H₁ _ _ _ p.edge q.edge)).trans
              (congrArg R₂.horizontal.rep (F.hMap_comp p.edge q.edge))))).symm
        (F.vMap_id a).symm (F.vMap_id c).symm :=
  F.horizontal.map_repCompIso_inv_cell p q

/-- A represented implicit double functor preserves vertical `repCompIso` up to the
equality isomorphisms identifying composite paths and composites of vertical generators. -/
theorem map_vertical_repCompIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c : O₁}
    (p : D₁.VerticalGlobular a b) (q : D₁.VerticalGlobular b c) :
    (F.verticalGeneratorFunctor a c).mapIso (R₁.vertical.repCompIso p q) =
      @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((F.vGenerator_rep (@Quiver.Path.comp O₁ V₁ _ _ _ p.edge q.edge)).trans
            (congrArg R₂.vertical.rep (F.vMap_comp p.edge q.edge))) ≪≫
        R₂.vertical.repCompIso ⟨F.vMap p.edge⟩ ⟨F.vMap q.edge⟩ ≪≫
        @eqToIso (D₂.transpose.HorizontalGenerator (F.obj a) (F.obj c)) inferInstance _ _
          ((congrArg₂ R₂.vertical.mul (F.vGenerator_rep p.edge).symm
            (F.vGenerator_rep q.edge).symm).trans
            (F.vertical.map_mul (R₁.vertical.rep p.edge) (R₁.vertical.rep q.edge)).symm) :=
  F.vertical.map_repCompIso p q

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

private theorem map_vertical_repIso (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b : O₁}
    (l : @Quiver.Path O₁ V₁ a b) :
    (F.toStrictDoubleFunctor.verticalGlobularFunctor a b).mapIso (R₁.vertical.repIso l) =
      R₂.vertical.repIso (F.vMap l) ≪≫ eqToIso (HorizontalGlobular.ext
        ((F.vMap_toPath (R₁.vertical.rep l)).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (F.vGenerator_rep l))).symm) := by
  erw [F.vertical.map_repIso l]
  rfl

private theorem changeRight_cast_left {O : Type u₁} {H : Category.{h₁} O} {V : Category.{v₁} O}
    {D : StrictDoubleCategory.{s₁} O H V} {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l l' : Edge V a c} {r r' : Edge V b d} (e : D.VerticalIso r r') (hl : l = l')
    (α : D.Cell p q l r) :
    D.changeRight e (α.cast rfl rfl hl rfl) = (D.changeRight e α).cast rfl rfl hl rfl := by
  subst hl
  rfl

/-- Mapping commutes with reducing all four path boundaries to represented generators. -/
theorem map_reduceCellEquiv (F : RepresentedImplicitDoubleFunctor R₁ R₂) {a b c d : O₁}
    {p : @Quiver.Path O₁ H₁ a b} {q : @Quiver.Path O₁ H₁ c d}
    {l : @Quiver.Path O₁ V₁ a c} {r : @Quiver.Path O₁ V₁ b d}
    (α : D₁.Cell p q l r) :
    F.map (R₁.reduceCellEquiv p q l r α) =
      (R₂.reduceCellEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r) (F.map α)).cast
        ((F.hMap_toPath (R₁.horizontal.rep p)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.hGenerator_rep p))).symm
        ((F.hMap_toPath (R₁.horizontal.rep q)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (F.hGenerator_rep q))).symm
        ((F.vMap_toPath (R₁.vertical.rep l)).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (F.vGenerator_rep l))).symm
        ((F.vMap_toPath (R₁.vertical.rep r)).trans
          (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (F.vGenerator_rep r))).symm := by
  rw [ImplicitDoubleCategory.Representation.reduceCellEquiv_apply,
    ImplicitDoubleCategory.Representation.reduceCellEquiv_apply,
    StrictDoubleFunctor.map_changeBottom, StrictDoubleFunctor.map_changeTop,
    StrictDoubleFunctor.map_changeRight, StrictDoubleFunctor.map_changeLeft,
    F.horizontal.map_repIso, F.horizontal.map_repIso,
    F.map_vertical_repIso l, F.map_vertical_repIso r]
  erw [D₂.changeBottom_trans, D₂.changeBottom_eqToIso,
    D₂.changeTop_trans, D₂.changeTop_eqToIso,
    D₂.changeRight_trans, D₂.changeRight_eqToIso,
    D₂.changeLeft_trans, D₂.changeLeft_eqToIso,
    changeRight_cast_left, Cell.cast_cast, D₂.changeTop_cast, Cell.cast_cast,
    D₂.changeBottom_cast, Cell.cast_cast]
  rfl

end TauCeti.RepresentedImplicitDoubleFunctor
