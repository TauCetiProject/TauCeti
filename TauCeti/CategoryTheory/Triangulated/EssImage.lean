/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Biproducts
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.ObjectProperty.Shift
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Fully faithful triangulated functors with generators in the image

Let `G : C ⥤ D` be a full triangulated functor. The essential image of `G` is a triangulated
subcategory of `D`: a morphism between two objects of the image comes from `C`, and `G` sends its
cone to a cone. If `C` has coproducts and `G` preserves them, then the essential image is also
closed under coproducts. So a fully faithful triangulated functor is an equivalence if its essential
image contains a class of generators of `D`.

Fargues and Scholze use this argument for the functor from the ind-perfect complexes on a quotient
stack to the modules over the coordinate algebra.

## Main results

* `CategoryTheory.Functor.essImage_isTriangulated`: the essential image of a full triangulated
  functor is a triangulated subcategory.
* `CategoryTheory.Functor.essImage_isClosedUnderColimitsOfShape_discrete`: the closure under
  coproducts.
* `CategoryTheory.Functor.isEquivalence_of_localizingClosure_eq_top`: the criterion for generators
  as a localizing subcategory.
* `CategoryTheory.Functor.isEquivalence_of_triangEnvelope_eq_top`: the criterion for generators as a
  thick subcategory, if `C` is idempotent complete.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

namespace CategoryTheory.Functor

section Coproducts

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)

/-- If `C` has the coproducts with index type `J` and `G` preserves them, then the essential image
of `G` is closed under these coproducts. -/
instance essImage_isClosedUnderColimitsOfShape_discrete (J : Type w)
    [HasColimitsOfShape (Discrete J) C] [PreservesColimitsOfShape (Discrete J) G] :
    G.essImage.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro Y ⟨h⟩
    let X : J → C := fun j ↦ (h.prop_diag_obj ⟨j⟩).witness
    let e : Discrete.functor X ⋙ G ≅ h.diag :=
      Discrete.natIso fun j ↦ (h.prop_diag_obj j).getIso
    have hX := isColimitOfPreserves G (colimit.isColimit (Discrete.functor X))
    exact ⟨∐ X, ⟨hX.coconePointsIsoOfNatIso h.isColimit e⟩⟩

end Coproducts

variable {C D : Type*} [Category* C] [Category.{w} D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]

/-- The essential image of a full triangulated functor is closed under cones. -/
instance essImage_isTriangulatedClosed₃ [G.Full] : G.essImage.IsTriangulatedClosed₃ :=
  .mk' fun T hT h₁ h₂ ↦ by
    obtain ⟨X, ⟨e₁⟩⟩ := h₁
    obtain ⟨Y, ⟨e₂⟩⟩ := h₂
    obtain ⟨f, hf⟩ := G.map_surjective (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
    obtain ⟨Z, g, h, hZ⟩ := distinguished_cocone_triangle f
    have hGZ := G.map_distinguished _ hZ
    exact ⟨Z, ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hGZ hT e₁ e₂ (by simp [hf]))⟩⟩

/-- **The essential image of a full triangulated functor is a triangulated subcategory.** -/
instance essImage_isTriangulated [G.Full] : G.essImage.IsTriangulated where
  toIsTriangulatedClosed₂ := inferInstance

/-- **Generators as a localizing subcategory.** Let `G` be a fully faithful triangulated functor
that preserves coproducts. If the essential image of `G` contains a class `P` with localizing
closure `D`, then `G` is an equivalence. -/
theorem isEquivalence_of_localizingClosure_eq_top [G.Full] [G.Faithful]
    [∀ J : Type w, HasColimitsOfShape (Discrete J) C]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] {P : ObjectProperty D}
    (hP : P ≤ G.essImage) (h : P.localizingClosure = ⊤) : G.IsEquivalence where
  essSurj := ⟨fun Y ↦ ObjectProperty.localizingClosure_le hP Y (h ▸ trivial)⟩

/-- **Generators as a thick subcategory.** Let `G` be a fully faithful triangulated functor, and let
`C` be idempotent complete. If the essential image of `G` contains a class `P` with thick closure
`D`, then `G` is an equivalence. -/
theorem isEquivalence_of_triangEnvelope_eq_top [G.Full] [G.Faithful] [IsIdempotentComplete C]
    {P : ObjectProperty D} (hP : P ≤ G.essImage) (h : P.triangEnvelope = ⊤) :
    G.IsEquivalence where
  essSurj := ⟨fun Y ↦ P.triangEnvelope_le_iff.2 hP Y (h ▸ trivial)⟩

end CategoryTheory.Functor
