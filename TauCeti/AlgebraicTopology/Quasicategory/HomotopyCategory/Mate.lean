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

* `CategoryTheory.Bicategory.Adjunction.exists_rightMate_edge` gives an edge representing
  the right mate of a square between left adjoints.
* `CategoryTheory.Bicategory.Adjunction.rightMate_edge_vcomp` identifies the class of any
  representative of the mate of a vertical paste with the paste of the classes of any
  representatives of the two mates.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher Artin
  stacks*, Proposition 2.2.4 and its proof, pp. 79–81.
* `CategoryTheory.Bicategory.mateEquiv_vcomp` and `SSet.Homotopy.homotopyClass₂_surjective`.
-/

public section

universe u

open CategoryTheory Bicategory SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {A B C D E F : QCat.{u}} {g₁ : A ⟶ C} {g₂ : C ⟶ E} {h₁ : B ⟶ D} {h₂ : D ⟶ F}
  {l₁ : A ⟶ B} {r₁ : B ⟶ A} {l₂ : C ⟶ D} {r₂ : D ⟶ C} {l₃ : E ⟶ F} {r₃ : F ⟶ E}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

/-- A square between two left adjoints has a right mate represented by an edge of the
internal hom from `B` to `C`. -/
lemma exists_rightMate_edge (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) :
    ∃ e : Edge ((ihomObj₀Equiv B.obj C.obj).symm (r₁ ≫ g₁).hom)
      ((ihomObj₀Equiv B.obj C.obj).symm (h₁ ≫ r₂).hom),
      Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e) = mateEquiv adj₁ adj₂ α := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (mateEquiv adj₁ adj₂ α)
  exact ⟨(ihomEdgeEquiv _ _).symm H, by rw [Equiv.apply_symm_apply, hH]⟩

/-- If the three edges represent the right mates of two squares and their vertical paste,
the class of the third edge is the vertical paste of the first two classes. -/
lemma rightMate_edge_vcomp (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂)
    (e₁ : Edge ((ihomObj₀Equiv B.obj C.obj).symm (r₁ ≫ g₁).hom)
      ((ihomObj₀Equiv B.obj C.obj).symm (h₁ ≫ r₂).hom))
    (e₂ : Edge ((ihomObj₀Equiv D.obj E.obj).symm (r₂ ≫ g₂).hom)
      ((ihomObj₀Equiv D.obj E.obj).symm (h₂ ≫ r₃).hom))
    (e : Edge ((ihomObj₀Equiv B.obj E.obj).symm (r₁ ≫ (g₁ ≫ g₂)).hom)
      ((ihomObj₀Equiv B.obj E.obj).symm ((h₁ ≫ h₂) ≫ r₃).hom))
    (he₁ : Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e₁) = mateEquiv adj₁ adj₂ α)
    (he₂ : Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e₂) = mateEquiv adj₂ adj₃ β)
    (he : Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e) =
      mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β)) :
    Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e) =
      rightAdjointSquare.vcomp (Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e₁))
        (Homotopy.homotopyClass₂ (ihomEdgeEquiv _ _ e₂)) := by
  rw [he, he₁, he₂]
  exact Bicategory.mateEquiv_vcomp adj₁ adj₂ adj₃ α β

end CategoryTheory.Bicategory.Adjunction
