/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.PrecompositionQCat
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Equivalence

/-!
# Equivalence of functor quasicategories on the restricted diagonal

The restricted-diagonal theorem gives equivalences of homotopy categories for
every quasicategory of values. Thus the restriction map is a localization at the
empty marking. In particular, it induces a categorical equivalence of functor
quasicategories, even when the diagonals themselves are not quasicategories.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.27.
-/

open CategoryTheory MonoidalClosed SSet

universe u

namespace TauCeti

variable (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)

/-- Restricting to the upper triangles is a localization at the empty marking. -/
public theorem restrictedDiagonalMap_isLocalization_empty :
    IsLocalization (restrictedDiagonalMap X) ∅ :=
  (isLocalization_empty_iff_isEquivalence_hoFunctor_map_pre _).2
    (restrictedDiagonalMap_isEquivalence_hoFunctor X)

/-- **Liu–Zheng, Theorem 4.27.** Precomposition along the restriction map is an
equivalence in the bicategory of quasicategories. -/
public theorem restrictedDiagonalMap_isCategoricalEquivalence_pre_app
    (Q : SSet.{u}) [Q.Quasicategory] :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom (restrictedDiagonal X)).obj Q, inferInstance⟩)
      (Y := ⟨(ihom (bisimplex.op ⋙ yoneda.obj X)).obj Q, inferInstance⟩)
      (ObjectProperty.homMk ((pre (restrictedDiagonalMap X)).app Q)) :=
  (restrictedDiagonalMap_isLocalization_empty X).isCategoricalEquivalence_pre_app Q

/-- A comparison out of the restricted diagonal induces an equivalence of functor
quasicategories exactly when its composite with restriction does. -/
public theorem restrictedDiagonalMap_comp_isCategoricalEquivalence_pre_app_iff
    {Y : SSet.{u}} (g : restrictedDiagonal X ⟶ Y) (Q : SSet.{u}) [Q.Quasicategory] :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom Y).obj Q, inferInstance⟩)
      (Y := ⟨(ihom (bisimplex.op ⋙ yoneda.obj X)).obj Q, inferInstance⟩)
      (ObjectProperty.homMk ((pre (restrictedDiagonalMap X ≫ g)).app Q)) ↔
    QCat.IsCategoricalEquivalence (X := ⟨(ihom Y).obj Q, inferInstance⟩)
      (Y := ⟨(ihom (restrictedDiagonal X)).obj Q, inferInstance⟩)
      (ObjectProperty.homMk ((pre g).app Q)) := by
  rw [pre_map, NatTrans.comp_app]
  have h := restrictedDiagonalMap_isCategoricalEquivalence_pre_app X Q
  exact ⟨fun hg ↦ h.of_comp_right hg, fun hg ↦ hg.comp h⟩

end TauCeti
