/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf.Basic
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Yoneda

/-!
# The represented Abel–Jacobi morphism

For a smooth proper geometrically connected family of curves with a section, a representing
scheme for the degree-zero relative Picard fppf sheaf receives the Abel–Jacobi morphism.
It sends a point to the class of its graph divisor minus the base point divisor.
The degree-`d` effective divisor functor also gives represented morphisms to the degree-`d`
Picard component and, after subtracting `d` copies of the section divisor, to the degree-zero
component. These morphisms induce the corresponding Abel maps on test schemes.

Adding the class of `d` copies of the section divisor identifies the degree-zero part of the Picard
functor with the degree-`d` part, so an object representing the first also represents the second
(`relativePicardDegreeRepresentableByOfBasePoint`). Under this identification the normalized
Abel–Jacobi morphism is the Abel morphism
(`abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint`).

Neither the Abel morphism nor the normalized Abel–Jacobi morphism depends on the representation of
the divisors. On divisors of degree zero both represent the zero class, and on
divisors of degree one, represented by the curve, it is the Abel–Jacobi morphism of the curve.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}}

section FullSheaf

variable (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f] {d : ℕ} {D : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)

/-- The Abel map from a scheme representing degree-`d` divisors to the full relative
Picard fppf sheaf, without requiring a representation of that sheaf. -/
def representedAbelMapOfDegree :
    yoneda.obj D ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.whiskerRight rD.toIso.hom uliftFunctor.{u + 1} ≫
    Functor.whiskerRight (relativeEffectiveCartierDegreeSubfunctor f d).ι uliftFunctor.{u + 1} ≫
    abelMap f ≫ relativePicardToFppfSheafOfMul f

/-- The represented Abel map takes a test morphism to the fppf Picard class of the
divisor it classifies. -/
-- Evaluate the represented map before simplifying the coerced functor application.
@[simp↓]
theorem representedAbelMapOfDegree_app_apply {T : Over S} (a : T ⟶ D) :
    (representedAbelMapOfDegree f rD).app (op T) (ULift.up a) =
      (relativePicardToFppfSheafOfMul f).app (op T)
        ((abelMap f).app (op T) (ULift.up (rD.homEquiv a).val)) := by
  -- Whiskering lifts the representing equivalence and the inclusion of the degree subfunctor.
  rfl

end FullSheaf

variable (f : X ⟶ S) [IsProper f]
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

/-- The Abel–Jacobi morphisms into two representing objects of the degree-zero Picard fppf sheaf
differ by the canonical comparison `uniqueUpToIso` of the representing objects. -/
@[reassoc]
theorem abelJacobi_comp_uniqueUpToIso_inv {J' : Over S}
    (hPic' : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      J') :
    abelJacobi f hx₀ hPic' ≫ (hPic.uniqueUpToIso hPic').inv = abelJacobi f hx₀ hPic :=
  hPic.homEquiv.injective <| by
    rw [Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv, homEquiv_abelJacobi,
      homEquiv_abelJacobi]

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

/-- Forgetting degree after evaluating the Abel morphism gives the represented Abel map
into the full Picard fppf sheaf. -/
-- Compare the two maps before simplifying the represented class.
@[simp↓]
theorem homEquiv_comp_abelMorphismOfDegree_val {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val =
      (representedAbelMapOfDegree f rD).app (op T) (ULift.up q) := by
  rw [homEquiv_comp_abelMorphismOfDegree,
    Functor.representableByUliftFunctorEquiv_symm_apply_homEquiv, Equiv.trans_apply,
    Equiv.ulift_symm_apply,
    abelMapOfDegreeToPicardDegreeFppf_app_val, representedAbelMapOfDegree_app_apply]

/-- The represented Abel morphism sends the point classifying a divisor `E` to the image of the
class of `𝒪(E)` in the Picard sheaf. -/
theorem homEquiv_comp_abelMorphismOfDegree_val_eq_mk {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (divisorBundleClass f (rD.homEquiv q).val)) := by
  rw [homEquiv_comp_abelMorphismOfDegree_val, representedAbelMapOfDegree_app_apply,
    abelMap_app_apply, relativePicardToFppfSheafOfMul_app_mk]

/-- The Abel morphism on divisors of degree zero sends every point to the zero class: the only
divisor of degree zero is empty. -/
theorem homEquiv_comp_abelMorphismOfDegree_zero_val {D P T : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy D)
    (rP : (relativePicardDegreeFppfSubfunctor f (0 : ℕ)).toFunctor.RepresentableBy P)
    (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val = 0 := by
  have h : (rD.homEquiv q).val = ⟨⊤, top_mem_relativeEffectiveCartierSubfunctor_obj f (op T)⟩ :=
    Subtype.ext ((mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp
      (rD.homEquiv q).property)
  rw [homEquiv_comp_abelMorphismOfDegree_val_eq_mk, h, divisorBundleClass_top,
    relativePicardAddPresheafMk_one]
  exact map_zero _

/-- A `T`-point of `Picᵈ` lifts along the represented degree-`d` Abel morphism exactly when its
class is the class of a relative effective Cartier divisor of degree `d` over `T`. -/
theorem exists_comp_abelMorphismOfDegree_eq_iff {P T : Over S}
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ P) :
    (∃ x : T ⟶ D, x ≫ abelMorphismOfDegree f rD rP = q) ↔
      rP.homEquiv q ∈ Set.range ((abelMapOfDegreeToPicardDegreeFppf f d).app (op T)) :=
  (Functor.representableByUliftFunctorEquiv.symm rD).exists_comp_eq_iff_of_homEquiv_comp rP _ _
    (homEquiv_comp_abelMorphismOfDegree f rD rP) q

/-- The Abel morphism does not depend on the representation of the divisors, up to the unique
isomorphism. -/
-- Not `@[simp]`: `Functor.RepresentableBy.uniqueUpToIso_hom` rewrites the left-hand side.
@[reassoc]
theorem uniqueUpToIso_hom_comp_abelMorphismOfDegree {D' P : Over S}
    (rD' : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D')
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) :
    (rD.uniqueUpToIso rD').hom ≫ abelMorphismOfDegree f rD' rP = abelMorphismOfDegree f rD rP := by
  apply rP.homEquiv.injective
  rw [homEquiv_comp_abelMorphismOfDegree, homEquiv_abelMorphismOfDegree,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply,
    rD.homEquiv_uniqueUpToIso_hom]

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

/-- The normalized Abel–Jacobi morphism does not depend on the representation of the divisors,
up to the unique isomorphism. -/
-- Not `@[simp]`: `Functor.RepresentableBy.uniqueUpToIso_hom` rewrites the left-hand side.
@[reassoc]
theorem uniqueUpToIso_hom_comp_abelJacobiMorphismOfDegree {D' : Over S}
    (rD' : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D') :
    (rD.uniqueUpToIso rD').hom ≫ abelJacobiMorphismOfDegree f hx₀ hPic rD' =
      abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  apply hPic.homEquiv.injective
  rw [homEquiv_comp_abelJacobiMorphismOfDegree, homEquiv_abelJacobiMorphismOfDegree,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply,
    rD.homEquiv_uniqueUpToIso_hom]

/-- The normalized Abel–Jacobi morphism on divisors of degree one, represented by the curve, is the
Abel–Jacobi morphism of the curve. -/
@[simp]
theorem abelJacobiMorphismOfDegree_curveDegreeOneRepresentableBy :
    abelJacobiMorphismOfDegree f hx₀ hPic (curveDegreeOneRepresentableBy f) =
      abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  rw [homEquiv_abelJacobiMorphismOfDegree, homEquiv_abelJacobi,
    ← abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply,
    curveDegreeOneRepresentableBy_homEquiv]

/-- The normalized Abel–Jacobi morphism on divisors of degree zero sends every point to the zero
class: the only divisor of degree zero is empty. -/
-- Compute the degree-zero value before expanding the general represented formula.
@[simp↓ high]
theorem homEquiv_comp_abelJacobiMorphismOfDegree_zero {D T : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy D)
    (q : T ⟶ D) :
    hPic.homEquiv (q ≫ abelJacobiMorphismOfDegree f hx₀ hPic rD) = 0 := by
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op T)
  rw [homEquiv_comp_abelJacobiMorphismOfDegree,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply]
  refine (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
    (rD.homEquiv q)).trans ?_
  rw [Subsingleton.elim (rD.homEquiv q) ⟨_,
    graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ 0 (op T)⟩,
    abelMapOfDegreeToPicardDegreeFppf_app_val, basePointClass_val, sub_self]
  exact (map_zero ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T)).hom).symm

/-- The normalized Abel–Jacobi morphism on divisors of degree zero represents the zero class. -/
-- Compute the degree-zero value before expanding the general represented formula.
@[simp↓ high]
theorem homEquiv_abelJacobiMorphismOfDegree_zero {D : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy D) :
    hPic.homEquiv (abelJacobiMorphismOfDegree f hx₀ hPic rD) = 0 := by
  rw [← Category.id_comp (abelJacobiMorphismOfDegree f hx₀ hPic rD),
    homEquiv_comp_abelJacobiMorphismOfDegree_zero]

end EffectiveDivisors

section BasePointTranslation

variable (d : ℕ)

/-- For a family with a section `x₀`, an object representing the degree-zero part of the Picard
functor also represents the degree-`d` part: a point of `J` with degree-zero class `σ` corresponds
to the degree-`d` class `σ + [𝒪(d • x₀)]`. -/
def relativePicardDegreeRepresentableByOfBasePoint :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy J :=
  hPic.ofIso (relativePicardDegreeZeroFppfSheafIso f ≪≫ relativePicardDegreeTranslateIso f 0 d
    (zero_add _) (basePointClass f hx₀ d (op (Over.mk (𝟙 S)))))

/-- The degree-`d` class of a point of `J` is its degree-zero class plus the class of `d • x₀`. -/
-- Compute the represented value before simplifying the coerced equivalence application.
@[simp↓]
theorem relativePicardDegreeRepresentableByOfBasePoint_homEquiv_apply_val {T : Over S}
    (q : T ⟶ J) :
    ((relativePicardDegreeRepresentableByOfBasePoint f hx₀ hPic d).homEquiv q).val =
      ((relativePicardDegreeZeroFppfSheafIso f).hom.app (op T) (hPic.homEquiv q)).val +
        (basePointClass f hx₀ d (op T)).val := by
  rw [relativePicardDegreeRepresentableByOfBasePoint, Functor.RepresentableBy.ofIso_homEquiv_apply,
    Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    relativePicardDegreeTranslateIso_hom_app_val, map_basePointClass_val]

variable {d} in
/-- When `J` represents the degree-`d` part of the Picard functor by translation by `d • x₀`, the
Abel morphism `E ↦ 𝒪(E)` is the normalized Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)`. -/
theorem abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint {D : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D) :
    abelMorphismOfDegree f rD (relativePicardDegreeRepresentableByOfBasePoint f hx₀ hPic d) =
      abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  refine (relativePicardDegreeRepresentableByOfBasePoint f hx₀ hPic d).homEquiv.injective <|
    Subtype.ext ?_
  rw [homEquiv_abelMorphismOfDegree,
    relativePicardDegreeRepresentableByOfBasePoint_homEquiv_apply_val,
    relativePicardDegreeZeroFppfSheafIso_hom_app_val, homEquiv_abelJacobiMorphismOfDegree]
  exact eq_add_of_sub_eq
    (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
      _).symm

end BasePointTranslation

end

end TauCeti.AlgebraicGeometry
