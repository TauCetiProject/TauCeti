/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism

/-!
# Right mates of squares of quasicategories

A square `g ≫ l₂ ⟶ l₁ ≫ h` between left adjoints in the bicategory of quasicategories
has right mate `r₁ ≫ g ⟶ h ≫ r₂` by `Bicategory.mateEquiv`. The mate is a homotopy class.
For a mate `α : f ⟶ g`, choose a homotopy `H` representing it by
`SSet.Homotopy.homotopyClass₂_surjective`. The corresponding edge of the functor
quasicategory is `(ihomEdgeEquiv f.hom g.hom).symm H`. The choice is made square by square.
The comparison for pasting concerns classes in the homotopy bicategory.

## Main results

* `SSet.Homotopy.homotopyClass₂_vcomp_eq_iff`: a right square paste is represented by the
  composite of the two whiskered edge classes.
* `CategoryTheory.Bicategory.Adjunction.homotopyClass₂_eq_mateEquiv_vcomp_iff`: this
  criterion for the mate of a vertical paste.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher Artin
  stacks*, Proposition 2.2.4 and its proof, pp. 79–81, for the coherent construction
  on multisimplicial diagrams for left adjoints, which is not proved here.
* `CategoryTheory.Bicategory.mateEquiv_vcomp` and `SSet.Homotopy.homotopyClass₂_surjective`.
-/

public section

universe u

open CategoryTheory Bicategory SSet

namespace SSet.Homotopy

variable {B C D E : QCat.{u}} {A F : QCat.{u}}
  {g₁ : A ⟶ C} {g₂ : C ⟶ E} {h₁ : B ⟶ D} {h₂ : D ⟶ F}
  {r₁ : B ⟶ A} {r₂ : D ⟶ C} {r₃ : F ⟶ E}

/-- A homotopy represents a vertical paste of right squares exactly when its edge class is the
composite of the classes of the two whiskered homotopies. -/
lemma homotopyClass₂_vcomp_eq_iff
    (H₁ : Homotopy (r₁ ≫ g₁).hom (h₁ ≫ r₂).hom)
    (H₂ : Homotopy (r₂ ≫ g₂).hom (h₂ ≫ r₃).hom)
    (N : Homotopy (r₁ ≫ (g₁ ≫ g₂)).hom ((h₁ ≫ h₂) ≫ r₃).hom) :
    rightAdjointSquare.vcomp (homotopyClass₂ H₁) (homotopyClass₂ H₂) = homotopyClass₂ N ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (H₁.postcomp g₂.hom)) ≫
        HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (H₂.precomp h₁.hom)) =
          HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm N) := by
  have hp := homotopyClass₂_postcomp (f := r₁ ≫ g₁) (g := h₁ ≫ r₂) H₁ g₂
  have hq := homotopyClass₂_precomp (f := r₂ ≫ g₂) (g := h₂ ≫ r₃) H₂ h₁
  have hc := homotopyClass₂_comp_eq_iff (f := r₁ ≫ (g₁ ≫ g₂)) (g := h₁ ≫ (r₂ ≫ g₂))
    (h := (h₁ ≫ h₂) ≫ r₃) (H₁.postcomp g₂.hom) (H₂.precomp h₁.hom) N
  -- The whiskered endpoints agree by strict associativity of composition in QCat.
  erw [hp, hq] at hc
  simp only [rightAdjointSquare.vcomp, QCat.associator_hom_eq_id, QCat.associator_inv_eq_id]
  -- The associator identities have endpoints with different parenthesizations.
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  exact hc

end SSet.Homotopy

namespace CategoryTheory.Bicategory.Adjunction

variable {A B C D E F : QCat.{u}} {g₁ : A ⟶ C} {g₂ : C ⟶ E} {h₁ : B ⟶ D} {h₂ : D ⟶ F}
  {l₁ : A ⟶ B} {r₁ : B ⟶ A} {l₂ : C ⟶ D} {r₂ : D ⟶ C} {l₃ : E ⟶ F} {r₃ : F ⟶ E}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

/-- For representatives of the two mates, the mate of the vertical paste is represented
precisely by a homotopy with the composite whiskered edge class. -/
lemma homotopyClass₂_eq_mateEquiv_vcomp_iff (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂)
    (H₁ : Homotopy (r₁ ≫ g₁).hom (h₁ ≫ r₂).hom)
    (H₂ : Homotopy (r₂ ≫ g₂).hom (h₂ ≫ r₃).hom)
    (N : Homotopy (r₁ ≫ (g₁ ≫ g₂)).hom ((h₁ ≫ h₂) ≫ r₃).hom)
    (he₁ : Homotopy.homotopyClass₂ H₁ = mateEquiv adj₁ adj₂ α)
    (he₂ : Homotopy.homotopyClass₂ H₂ = mateEquiv adj₂ adj₃ β) :
    Homotopy.homotopyClass₂ N = mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β) ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (H₁.postcomp g₂.hom)) ≫
        HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm (H₂.precomp h₁.hom)) =
          HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm N) := by
  have hv := Bicategory.mateEquiv_vcomp adj₁ adj₂ adj₃ α β
  rw [← he₁, ← he₂] at hv
  rw [hv, eq_comm]
  exact
    (Homotopy.homotopyClass₂_vcomp_eq_iff (r₁ := r₁) (r₂ := r₂) (r₃ := r₃)
      (g₁ := g₁) (g₂ := g₂) (h₁ := h₁) (h₂ := h₂) H₁ H₂ N)

end CategoryTheory.Bicategory.Adjunction
