/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import TauCeti.AlgebraicGeometry.PicardFunctor.MultiplicativeAbel
import TauCeti.CategoryTheory.Yoneda

/-!
# The represented Abel–Jacobi morphism

For a smooth proper geometrically connected family of curves with a section, a representing
scheme for the degree-zero relative Picard fppf sheaf receives the Abel–Jacobi morphism.
It sends a point to the class of its graph divisor minus the base point divisor.
The degree-`d` effective divisor functor also gives represented morphisms to the degree-`d`
Picard component and, after subtracting `d` copies of the section divisor, to the degree-zero
component. These morphisms induce the corresponding Abel maps on test schemes.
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

/-- In the full relative Picard sheaf, the normalized Abel map is the degree-`d` Abel map
translated by the negative of the class of the degree-`d` base-point divisor. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app {d : ℕ}
    {T : (Over S)ᵒᵖ} (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app T (ULift.up D)) =
      ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D)).val -
        ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up
          ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj
            f hx₀ d T⟩)).val := by
  rw [abelJacobiMapOfDegreeToPicZeroFppf_app_apply,
    relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf_mk]
  -- Translate the divisor class by the image of the degree-d base-point divisor.
  rw [abelJacobiMapOfDegreeToPicZero_app_apply_val, abelJacobiMapOfDegree_app_apply,
    relativePicardToFppfSheafOfMul_app_div]
  simp only [abelMapOfDegreeToPicardDegreeFppf_app_val, ← abelMapMonoidHom_apply, map_pow]

section EffectiveDivisors

variable {d : ℕ} {D : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

/-- The represented degree-`d` Abel morphism sends the universal divisor to its Picard class. -/
def abelMorphismOfDegree {P : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) : D ⟶ P :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homOfNatTrans rP
    (abelMapOfDegreeToPicardDegreeFppf f d)

/-- The represented degree-`d` Abel morphism induces the Abel map on all test schemes. -/
-- Compute the represented value before simplifying the coerced equivalence application.
@[simp↓]
theorem homEquiv_comp_abelMorphismOfDegree {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ D) :
    rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP) =
      (abelMapOfDegreeToPicardDegreeFppf f d).app (op T)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv q) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homEquiv_comp_homOfNatTrans rP _ q

/-- The represented degree-`d` Abel–Jacobi morphism takes the class of the universal divisor
minus `d` copies of the marked divisor. -/
def abelJacobiMorphismOfDegree : D ⟶ J :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homOfNatTrans hPic
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d)

/-- The represented degree-`d` Abel–Jacobi morphism induces the normalized Abel map on all
test schemes. -/
-- Compute the represented value before simplifying the coerced equivalence application.
@[simp↓]
theorem homEquiv_comp_abelJacobiMorphismOfDegree {T : Over S} (q : T ⟶ D) :
    hPic.homEquiv (q ≫ abelJacobiMorphismOfDegree f hx₀ hPic rD) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op T)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv q) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homEquiv_comp_homOfNatTrans hPic _ q

end EffectiveDivisors

end

end TauCeti.AlgebraicGeometry
