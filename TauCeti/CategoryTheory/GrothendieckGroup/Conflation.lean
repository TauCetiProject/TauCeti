/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.CategoryTheory.Exact.Conflation.ExactStructure
public import TauCeti.CategoryTheory.GrothendieckGroup.Product.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# The Grothendieck group of the exact category of conflations

For an exact structure `E` on an essentially small additive category `C`, the subobject and
quotient functors `π₁` and `π₃` induce an isomorphism from the exact Grothendieck group of the
exact category of conflations `E.conflationCategory` to `ExactK0 E × ExactK0 E`. Its inverse is
induced by the split-sequence functor `(X, Z) ↦ (X ⟶ X ⊞ Z ⟶ Z)`.

The category of conflations of `C` is essentially small, as a full subcategory of the essentially
small category of short complexes (`CategoryTheory.ShortComplex.essentiallySmall` and
`CategoryTheory.ObjectProperty.essentiallySmall_of_ambient`), so its exact Grothendieck group is
defined.

The key relation is that a conflation `X ⟶ Y ⟶ Z` is, in the exact category of conflations, an
extension of the conflation `0 ⟶ Z ⟶ Z` by the conflation `X ⟶ X ⟶ 0`. Its class is therefore
determined by `X` and `Z`, so it equals the class of the split sequence on `X` and `Z`.

## Main definitions

* `TauCeti.ExactK0.conflationCategoryEquiv`: the isomorphism
  `ExactK0 E.conflationCategory ≃+ ExactK0 E × ExactK0 E`.

## Main results

* `TauCeti.ExactK0.conflationCategoryEquiv_of`: the class of a conflation `X ⟶ Y ⟶ Z` goes to
  the pair of classes of `X` and `Z`.
* `TauCeti.ExactK0.conflationCategoryEquiv_symm_of`: the inverse sends the pair of classes of `X`
  and `Z` to the class of the split sequence `X ⟶ X ⊞ Z ⟶ Z`.
* `TauCeti.ExactK0.of_eq_of_biprodShortComplexFunctor_obj`: every conflation has the same class
  as the split sequence on its outer terms.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Proposition 9.3.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ExactStructure ExactStructure.ConflationCategory
  ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

namespace ExactK0

/-- The conflation `X ⟶ X ⟶ 0`, as an object of the category of conflations. -/
private noncomputable abbrev idZero (X : C) : E.ConflationCategory :=
  ⟨.mk (𝟙 X) (0 : X ⟶ 0) (by simp), E.conflation_id_zero X⟩

/-- The conflation `0 ⟶ Z ⟶ Z`, as an object of the category of conflations. -/
private noncomputable abbrev zeroId (Z : C) : E.ConflationCategory :=
  ⟨.mk (0 : 0 ⟶ Z) (𝟙 Z) (by simp), E.conflation_zero_id Z⟩

variable [EssentiallySmall.{w} C]

/-- A conflation `X ⟶ Y ⟶ Z` is an extension of `0 ⟶ Z ⟶ Z` by `X ⟶ X ⟶ 0` in the exact category
of conflations, so its class is the sum of their classes. -/
private lemma of_eq_add_of_idZero_zeroId (S : E.ConflationCategory) :
    (of S : ExactK0 E.conflationCategory) = of (idZero E S.obj.X₁) + of (zeroId E S.obj.X₃) :=
  of_eq_add_of_conflation (i := ConflationClass.ConflationCategory.homMk (𝟙 _) S.obj.f 0)
    (p := ConflationClass.ConflationCategory.homMk 0 S.obj.g (𝟙 _)) (by ext; simp)
    ((conflationCategory_conflation_iff _).2
      ⟨E.conflation_mk_of_eq (E.conflation_id_zero _) (by simp) (by simp),
        E.conflation_mk_of_eq S.property (by simp) (by simp),
        E.conflation_mk_of_eq (E.conflation_zero_id _) (by simp) (by simp)⟩)

/-- **Conflations have split classes.** In the exact Grothendieck group of conflations, a
conflation `X ⟶ Y ⟶ Z` has the same class as the split sequence `X ⟶ X ⊞ Z ⟶ Z`. -/
theorem of_eq_of_biprodShortComplexFunctor_obj (S : E.ConflationCategory) :
    (of S : ExactK0 E.conflationCategory) =
      of ((biprodShortComplexFunctor E).obj (S.obj.X₁, S.obj.X₃)) := by
  rw [of_eq_add_of_idZero_zeroId E S,
    of_eq_add_of_idZero_zeroId E ((biprodShortComplexFunctor E).obj _),
    biprodShortComplexFunctor_obj_obj]

/-- **The Grothendieck group of conflations** (Weibel, *The K-book*, II.9.3.1). The subobject and
quotient functors induce an isomorphism `ExactK0 E.conflationCategory ≃+ ExactK0 E × ExactK0 E`,
whose inverse is induced by the split-sequence functor `(X, Z) ↦ (X ⟶ X ⊞ Z ⟶ Z)`. -/
noncomputable def conflationCategoryEquiv :
    ExactK0 E.conflationCategory ≃+ ExactK0 E × ExactK0 E :=
  AddMonoidHom.toAddEquiv
    ((map _ (isConflationExact_π₁_conflationCategory E)).prod
      (map _ (isConflationExact_π₃_conflationCategory E)))
    ((map _ (isConflationExact_biprodShortComplexFunctor E)).comp
      (prodEquiv E E).symm.toAddMonoidHom)
    (hom_ext fun S ↦ by
      simpa using (of_eq_of_biprodShortComplexFunctor_obj E S).symm)
    (by
      have h : ((map _ (isConflationExact_π₁_conflationCategory E)).prod
          (map _ (isConflationExact_π₃_conflationCategory E))).comp
            (map _ (isConflationExact_biprodShortComplexFunctor E)) =
          (prodEquiv E E).toAddMonoidHom :=
        hom_ext fun X ↦ by simp
      exact AddMonoidHom.ext fun x ↦ by simpa using congr($h ((prodEquiv E E).symm x)))

/-- The isomorphism of `conflationCategoryEquiv` is induced by the subobject and quotient
functors. -/
@[simp]
theorem conflationCategoryEquiv_apply (x : ExactK0 E.conflationCategory) :
    conflationCategoryEquiv E x =
      (map _ (isConflationExact_π₁_conflationCategory E) x,
        map _ (isConflationExact_π₃_conflationCategory E) x) := by
  simp [conflationCategoryEquiv]

/-- The class of a conflation `X ⟶ Y ⟶ Z` goes to the pair of classes of `X` and `Z`. -/
theorem conflationCategoryEquiv_of (S : E.ConflationCategory) :
    conflationCategoryEquiv E (of S) = (of S.obj.X₁, of S.obj.X₃) := by
  simp

/-- The inverse of `conflationCategoryEquiv` is induced by the split-sequence functor. -/
theorem conflationCategoryEquiv_symm_apply (x : ExactK0 E × ExactK0 E) :
    (conflationCategoryEquiv E).symm x =
      map _ (isConflationExact_biprodShortComplexFunctor E) ((prodEquiv E E).symm x) := by
  simp [conflationCategoryEquiv]

/-- The inverse of `conflationCategoryEquiv` sends the pair of classes of `X` and `Z` to the class
of the split sequence `X ⟶ X ⊞ Z ⟶ Z`. -/
@[simp]
theorem conflationCategoryEquiv_symm_of (X Z : C) :
    (conflationCategoryEquiv E).symm (of X, of Z) =
      of ((biprodShortComplexFunctor E).obj (X, Z)) := by
  simp [conflationCategoryEquiv_symm_apply]

end ExactK0

end TauCeti
