/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation

/-!
# Coherence of natural path reduction with concatenation

The natural comparison between reducing then mapping and mapping then reducing
respects path concatenation. Reducing a concatenation first and then mapping its
binary comparison agrees with comparing each factor separately and composing
the resulting generators. Empty paths are included, and generator composition
need not be strict. The equality is stated both on individual paths and as an
equality of natural isomorphisms on the product hom-category. Applying the results
to the transposed functor gives the vertical version.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
private theorem generatorCompComparison_naturality {a b c : O₁}
    {f f' : D₁.HorizontalGenerator a b} {g g' : D₁.HorizontalGenerator b c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (F.horizontalGeneratorFunctor a c).map
        ((R₁.compFunctor a b c).map (Prod.mkHom η θ)) ≫
        eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f' g') =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g) ≫
        (R₂.compFunctor (F.obj a) (F.obj b) (F.obj c)).map
          (Prod.mkHom ((F.horizontalGeneratorFunctor a b).map η)
            ((F.horizontalGeneratorFunctor b c).map θ)) := by
  have h₁ := hF.generatorPseudofunctor.toPseudofunctor.toOplax.mapComp_naturality_left
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) η g
  have h₂ := hF.generatorPseudofunctor.toPseudofunctor.toOplax.mapComp_naturality_right
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) f' θ
  simp only [Pseudofunctor.toOplax_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom] at h₁ h₂
  -- The generator bicategory and the singleton category have the same homs.
  erw [HorizontalRepresentation.generatorBicategory_compFunctor_map (R := R₁),
    HorizontalRepresentation.generatorBicategory_compFunctor_map (R := R₂), Functor.map_comp]
  erw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]
  rfl

/-- Preservation of chosen generator composition, as a natural isomorphism of
composition bifunctors. Its components are the equalities `map_mul`. -/
def generatorCompComparison (a b c : O₁) :
    R₁.compFunctor a b c ⋙ F.horizontalGeneratorFunctor a c ≅
      (F.horizontalGeneratorFunctor a b).prod (F.horizontalGeneratorFunctor b c) ⋙
        R₂.compFunctor (F.obj a) (F.obj b) (F.obj c) :=
  NatIso.ofComponents (fun fg ↦ eqToIso (hF.map_mul fg.1 fg.2)) (by
    intro fg fg' α
    exact hF.generatorCompComparison_naturality α.1 α.2)

@[simp]
theorem generatorCompComparison_hom_app {a b c : O₁}
    (f : D₁.HorizontalGenerator a b) (g : D₁.HorizontalGenerator b c) :
    (hF.generatorCompComparison a b c).hom.app (f, g) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g) := (rfl)

@[simp]
theorem generatorCompComparison_inv_app {a b c : O₁}
    (f : D₁.HorizontalGenerator a b) (g : D₁.HorizontalGenerator b c) :
    (hF.generatorCompComparison a b c).inv.app (f, g) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c)) (hF.map_mul f g).symm := (rfl)

/-- The comparison between mapping and reducing respects concatenation: the comparison
on the concatenated path equals the pair of comparisons on its factors, after the
binary representation constraints and preservation of path composition are inserted. -/
theorem repFunctorComparison_concat {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).map (R₁.repCompIso p q).hom ≫
        eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c))
          (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)) ≫
        (R₂.compFunctor (F.obj a) (F.obj b) (F.obj c)).map
          (Prod.mkHom ((hF.repFunctorComparison a b).hom.app p)
            ((hF.repFunctorComparison b c).hom.app q)) =
      (hF.repFunctorComparison a c).hom.app ⟨@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge⟩ ≫
        (R₂.repFunctor (F.obj a) (F.obj c)).map
          ((F.toStrictDoubleFunctor.horizontalCompComparison a b c).hom.app (p, q)) ≫
        (R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom := by
  simp only [repFunctorComparison_hom_app,
    StrictDoubleFunctor.horizontalCompComparison_hom_app]
  have hpq : Prod.mkHom
      (eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p.edge))
      (eqToHom (C := D₂.HorizontalGenerator (F.obj b) (F.obj c)) (hF.map_rep q.edge)) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b) ×
        D₂.HorizontalGenerator (F.obj b) (F.obj c))
        (congrArg₂ (fun (f : D₂.HorizontalGenerator (F.obj a) (F.obj b))
          (g : D₂.HorizontalGenerator (F.obj b) (F.obj c)) ↦ (f, g))
          (hF.map_rep p.edge) (hF.map_rep q.edge)) := by
    ext <;> simp
  erw [hpq]
  erw [eqToHom_map, eqToHom_map]
  erw [eqToHom_trans_assoc, eqToHom_trans]
  apply (D₂.singletonFunctor (F.obj a) (F.obj c)).map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  dsimp only [singletonFunctor, inducedFunctor_map]
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.comp_eqToHom_cell, HorizontalGlobular.eqToHom_comp_cell,
    ImplicitDoubleFunctor.horizontalGeneratorFunctor_map_hom_cell]
  apply eq_of_heq
  exact (Cell.cast_heq ..).trans ((Cell.cast_heq ..).trans
    ((hF.map_repCompIso_hom_heq p.edge q.edge).trans (Cell.cast_heq ..).symm))

/-- The natural reduction comparisons commute with the two composition comparisons
as an equality of natural isomorphisms on the product of globular hom-categories.
Thus compatibility holds simultaneously for all pairs of paths and globular cells. -/
theorem repFunctorComparison_compComparison (a b c : O₁) :
    Functor.isoWhiskerRight (R₁.repCompComparison a b c)
        (F.horizontalGeneratorFunctor a c) ≪≫
      Functor.isoWhiskerLeft ((R₁.repFunctor a b).prod (R₁.repFunctor b c))
        (hF.generatorCompComparison a b c) ≪≫
      Functor.isoWhiskerRight
        (NatIso.prod (hF.repFunctorComparison a b) (hF.repFunctorComparison b c))
        (R₂.compFunctor (F.obj a) (F.obj b) (F.obj c)) =
    Functor.isoWhiskerLeft D₁.hCompFunctor (hF.repFunctorComparison a c) ≪≫
      Functor.isoWhiskerRight (F.toStrictDoubleFunctor.horizontalCompComparison a b c)
        (R₂.repFunctor (F.obj a) (F.obj c)) ≪≫
      Functor.isoWhiskerLeft
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).prod
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor b c))
        (R₂.repCompComparison (F.obj a) (F.obj b) (F.obj c)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext ⟨p, q⟩
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatIso.prod_hom, NatTrans.prod, Functor.comp_obj,
    HorizontalRepresentation.repCompComparison_hom_app, generatorCompComparison_hom_app,
    Functor.prod_obj]
  exact hF.repFunctorComparison_concat p q

/-- At the empty path the natural reduction comparison agrees with preservation of
the chosen identity generator, after mapping the empty path to the empty path. -/
theorem repFunctorComparison_nil (a : O₁) :
    (hF.repFunctorComparison a a).hom.app ⟨@Quiver.Path.nil O₁ H₁ a⟩ ≫
      (R₂.repFunctor (F.obj a) (F.obj a)).map
        (eqToHom (HorizontalGlobular.ext (F.hMap_id a))) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj a)) (hF.map_unit a) := by
  rw [repFunctorComparison_hom_app]
  erw [eqToHom_map, eqToHom_trans]
  rfl

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
