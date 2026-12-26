/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# The represented Abel–Jacobi morphism

For a smooth proper geometrically connected family of curves with a section, a representing
scheme for the degree-zero relative Picard fppf sheaf receives the Abel–Jacobi morphism.
It sends a point to the class of its graph divisor minus the base point divisor.
The degree-`d` effective divisor functor also gives represented morphisms to the degree-`d`
Picard component and, after subtracting `d` copies of the section divisor, to the degree-zero
component. These morphisms induce the corresponding Abel maps on test schemes.

The section also identifies the degree-zero part of the Picard functor with the degree-`d` part, by
adding the class of `d` copies of the section divisor. Under this identification the normalized
Abel–Jacobi morphism is the Abel morphism (`exists_representableBy_abelMorphismOfDegree_eq`).
-/

public section

open CategoryTheory Limits Opposite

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

section EffectiveDivisors

variable {d : ℕ} {D : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

/-- The represented degree-`d` Abel morphism sends the universal divisor to its Picard class. -/
def abelMorphismOfDegree {P : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) : D ⟶ P :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homOfNatTrans rP
    (abelMapOfDegreeToPicardDegreeFppf f d)

/-- The represented Abel morphism classifies the Abel image of the universal divisor. -/
@[simp↓]
theorem homEquiv_abelMorphismOfDegree {P : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) :
    rP.homEquiv (abelMorphismOfDegree f rD rP) =
      (abelMapOfDegreeToPicardDegreeFppf f d).app (op D)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv (𝟙 D)) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homEquiv_homOfNatTrans rP _

/-- The represented degree-`d` Abel morphism induces the Abel map on all test schemes. -/
-- Compute the represented value before simplifying the coerced equivalence application.
@[simp↓]
theorem homEquiv_comp_abelMorphismOfDegree {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ D) :
    rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP) =
      (abelMapOfDegreeToPicardDegreeFppf f d).app (op T)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv q) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homEquiv_comp_homOfNatTrans rP _ q

/-- A `T`-point of `Picᵈ` lifts along the represented degree-`d` Abel morphism exactly when its
class is the class of a relative effective Cartier divisor of degree `d` over `T`. -/
theorem exists_comp_abelMorphismOfDegree_eq_iff {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ P) :
    (∃ x : T ⟶ D, x ≫ abelMorphismOfDegree f rD rP = q) ↔
      rP.homEquiv q ∈ Set.range ((abelMapOfDegreeToPicardDegreeFppf f d).app (op T)) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).exists_comp_eq_iff_of_homEquiv_comp rP _ _
    (homEquiv_comp_abelMorphismOfDegree f rD rP) q

/-- The represented degree-`d` Abel–Jacobi morphism takes the class of the universal divisor
minus `d` copies of the marked divisor. -/
def abelJacobiMorphismOfDegree : D ⟶ J :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homOfNatTrans hPic
    (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d)

/-- The represented degree-`d` Abel–Jacobi morphism classifies the normalized Abel image of
the universal divisor. -/
@[simp↓]
theorem homEquiv_abelJacobiMorphismOfDegree :
    hPic.homEquiv (abelJacobiMorphismOfDegree f hx₀ hPic rD) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op D)
        ((Functor.representableByUliftFunctorEquiv.symm rD).homEquiv (𝟙 D)) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).homEquiv_homOfNatTrans hPic _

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

section BasePointTranslation

variable (d : ℕ)

/-- The degree-`d` Picard class of `d • x₀_T`. -/
private def basePointClass (T : (Over S)ᵒᵖ) :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T :=
  (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T⟩)

private theorem map_basePointClass_val {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map φ (basePointClass f hx₀ d T).val =
      (basePointClass f hx₀ d T').val := by
  rw [basePointClass, basePointClass,
    ← relativeEffectiveCartierDegreeSubfunctor_map_pow_basePoint f hx₀ d φ]
  exact relativePicardFppfSheaf_map_abelMapOfDegreeToPicardDegreeFppf_app f φ _

/-- A section `x₀` of `f` turns a representing object `J` of the degree-zero part of the Picard
functor into a representing object of the degree-`d` part, in such a way that the normalized
Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)` becomes the Abel morphism `E ↦ 𝒪(E)`. -/
theorem exists_representableBy_abelMorphismOfDegree_eq {J : Over S}
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J) :
    ∃ rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy J,
      ∀ {D : Over S}
        (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D),
        abelMorphismOfDegree f rD rP = abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  let e := relativePicardDegreeZeroFppfSheafIso f ≪≫ relativePicardDegreeTranslateIso f 0 d
    (zero_add _) (basePointClass f hx₀ d (op (Over.mk (𝟙 S))))
  refine ⟨hPic.ofIso e, fun {D} rD ↦ (hPic.ofIso e).homEquiv.injective <| Subtype.ext ?_⟩
  rw [homEquiv_abelMorphismOfDegree, Functor.RepresentableBy.ofIso_homEquiv_apply, Iso.trans_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, relativePicardDegreeTranslateIso_hom_app_val,
    relativePicardDegreeZeroFppfSheafIso_hom_app_val, homEquiv_abelJacobiMorphismOfDegree,
    map_basePointClass_val]
  exact eq_add_of_sub_eq
    (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
      _).symm

end BasePointTranslation

end

end TauCeti.AlgebraicGeometry
