/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf
import TauCeti.CategoryTheory.Yoneda

/-!
# The represented Abel–Jacobi morphism

For a smooth proper geometrically connected family of curves with a section, a representing
scheme for the degree-zero relative Picard fppf sheaf receives the Abel–Jacobi morphism.
It sends a point to the class of its graph divisor minus the base point divisor.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The Abel–Jacobi morphism is represented by the degree-zero Picard class of the diagonal
minus the base point divisor. -/
def abelJacobi : Over.mk f ⟶ J :=
  (Functor.RepresentableBy.uliftYoneda (Over.mk f)).homOfNatTrans hPic
    (abelJacobiMapToPicZeroFppf f hx₀)

/-- The Abel–Jacobi morphism represents the degree-zero class of the diagonal minus the base
point divisor. -/
-- Match the represented class before simplifying the coerced equivalence application.
@[simp↓]
lemma homEquiv_abelJacobi :
    hPic.homEquiv (abelJacobi f hx₀ hPic) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op (Over.mk f)) ⟨𝟙 _⟩ := by
  rw [abelJacobi, Functor.RepresentableBy.homEquiv_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply]

/-- The Abel–Jacobi morphism induces the Abel–Jacobi map into the degree-zero Picard fppf
sheaf on every scheme of points. -/
-- Use the represented formula before simplifying the coerced function application.
@[simp↓]
lemma homEquiv_comp_abelJacobi {T : Over S} (x : T ⟶ Over.mk f) :
    hPic.homEquiv (x ≫ abelJacobi f hx₀ hPic) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩ := by
  rw [abelJacobi, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    Functor.RepresentableBy.uliftYoneda_homEquiv_apply]

/-- The Abel–Jacobi morphism sends the base point to the zero class. -/
-- Compute the base-point value before expanding the general represented formula.
@[simp↓ high]
lemma homEquiv_basePoint_comp_abelJacobi (T : Over S) :
    hPic.homEquiv (basePoint hx₀ T ≫ abelJacobi f hx₀ hPic) = 0 :=
  (homEquiv_comp_abelJacobi f hx₀ hPic (basePoint hx₀ T)).trans
    (abelJacobiMapToPicZeroFppf_app_basePoint f hx₀ (op T))

end

end TauCeti.AlgebraicGeometry
