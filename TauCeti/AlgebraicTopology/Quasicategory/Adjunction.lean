/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategoryPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Adjunctions of quasicategories

An adjunction of quasicategories is an adjunction `F ⊣ G` in Mathlib's bicategory
`SSet.QCat.bicategory`. It induces an adjunction of homotopy categories: the image of the
adjunction under the homotopy category `2`-functor `SSet.QCat.homotopyCategoryPseudofunctor`,
whose unit and counit are induced by the unit and counit of the adjunction of quasicategories.

## Main declarations

* `CategoryTheory.Bicategory.Adjunction.mapHomotopyCategory`: the adjunction of homotopy
  categories induced by an adjunction of quasicategories.
* `CategoryTheory.Bicategory.Adjunction.mapHomotopyCategory_unit`,
  `CategoryTheory.Bicategory.Adjunction.mapHomotopyCategory_counit`: its unit and counit.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170 (2009), §5.2.2.
* E. Riehl and D. Verity, *The 2-category theory of quasi-categories*, Adv. Math. 280 (2015),
  549–642.
-/

public section

universe u

open CategoryTheory SSet SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

variable {X Y : QCat.{u}} {F : X ⟶ Y} {G : Y ⟶ X}

/-- An adjunction of quasicategories induces an adjunction of their homotopy categories. -/
noncomputable def mapHomotopyCategory (adj : Bicategory.Adjunction F G) :
    SSet.mapHomotopyCategory F.hom ⊣ SSet.mapHomotopyCategory G.hom :=
  CategoryTheory.Adjunction.ofCat (homotopyCategoryPseudofunctor.mapAdjunction adj)

/-- The natural transformation underlying a `2`-morphism of `Cat` conjugated by identifications. -/
private lemma toNatTrans_eqToHom_comp_comp_eqToHom {C D : Cat.{u, u}} {F F' G G' : C ⟶ D}
    (p : F = F') (φ : F' ⟶ G') (q : G' = G) :
    (eqToHom p ≫ φ ≫ eqToHom q).toNatTrans =
      eqToHom (congrArg Cat.Hom.toFunctor p) ≫ φ.toNatTrans ≫
        eqToHom (congrArg Cat.Hom.toFunctor q) := by
  subst p q
  simp

/-- The unit of the induced adjunction of homotopy categories is induced by the unit of the
adjunction of quasicategories. -/
lemma mapHomotopyCategory_unit (adj : Bicategory.Adjunction F G) :
    adj.mapHomotopyCategory.unit =
      eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_id X.obj)).symm ≫
        (homotopyCategoryMap₂ adj.unit).toNatTrans ≫
        eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F.hom G.hom)) := by
  exact (congrArg Cat.Hom₂.toNatTrans
    (StrictPseudofunctor.mapAdjunction_unit' homotopyCategoryPseudofunctor adj)).trans
    (toNatTrans_eqToHom_comp_comp_eqToHom _ _ _)

/-- The counit of the induced adjunction of homotopy categories is induced by the counit of the
adjunction of quasicategories. -/
lemma mapHomotopyCategory_counit (adj : Bicategory.Adjunction F G) :
    adj.mapHomotopyCategory.counit =
      eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom F.hom)).symm ≫
        (homotopyCategoryMap₂ adj.counit).toNatTrans ≫
        eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_id Y.obj)) := by
  exact (congrArg Cat.Hom₂.toNatTrans
    (StrictPseudofunctor.mapAdjunction_counit' homotopyCategoryPseudofunctor adj)).trans
    (toNatTrans_eqToHom_comp_comp_eqToHom _ _ _)

end CategoryTheory.Bicategory.Adjunction
