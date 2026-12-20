/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Pseudofunctor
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

/-- The unit of the induced adjunction of homotopy categories is induced by the unit of the
adjunction of quasicategories. -/
lemma mapHomotopyCategory_unit (adj : Bicategory.Adjunction F G) :
    adj.mapHomotopyCategory.unit =
      eqToHom (mapHomotopyCategory_id X.obj).symm ≫
        (homotopyCategoryMap₂ adj.unit).toNatTrans ≫
        eqToHom (mapHomotopyCategory_comp F.hom G.hom) := by
  refine (congrArg Cat.Hom₂.toNatTrans
    (homotopyCategoryPseudofunctor.mapAdjunction_unit' adj)).trans ?_
  simp only [Cat.Hom.toNatTrans_comp, Cat.Hom₂.eqToHom_toNatTrans]
  exact congrArg (fun η ↦ eqToHom (mapHomotopyCategory_id X.obj).symm ≫ η.toNatTrans ≫
    eqToHom (mapHomotopyCategory_comp F.hom G.hom)) (homotopyCategoryPseudofunctor_map₂ adj.unit)

/-- The counit of the induced adjunction of homotopy categories is induced by the counit of the
adjunction of quasicategories. -/
lemma mapHomotopyCategory_counit (adj : Bicategory.Adjunction F G) :
    adj.mapHomotopyCategory.counit =
      eqToHom (mapHomotopyCategory_comp G.hom F.hom).symm ≫
        (homotopyCategoryMap₂ adj.counit).toNatTrans ≫
        eqToHom (mapHomotopyCategory_id Y.obj) := by
  refine (congrArg Cat.Hom₂.toNatTrans
    (homotopyCategoryPseudofunctor.mapAdjunction_counit' adj)).trans ?_
  simp only [Cat.Hom.toNatTrans_comp, Cat.Hom₂.eqToHom_toNatTrans]
  exact congrArg (fun ε ↦ eqToHom (mapHomotopyCategory_comp G.hom F.hom).symm ≫ ε.toNatTrans ≫
    eqToHom (mapHomotopyCategory_id Y.obj)) (homotopyCategoryPseudofunctor_map₂ adj.counit)

end CategoryTheory.Bicategory.Adjunction
