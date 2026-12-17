/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Frobenius
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.BaseChange

/-!
# The derived Frobenius twist

Base change of the standard simplicial polynomial resolution along Frobenius gives a
simplicial algebra over the new base. Its augmentation is the comparison with the
ordinary Frobenius twist. The relative Frobenius maps assemble into a morphism of
augmented simplicial algebras. The homology of the twist in positive degrees
computes Tor with the Frobenius-scalars module, giving the comparison under Tor independence.

## References

* B. Bhatt, *p-adic derived de Rham cohomology*, Notation 3.1.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

universe u v

namespace CommAlgCat

variable (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- The simplicial model of derived base change along Frobenius, augmented to the ordinary
Frobenius twist. This is obtained by applying ordinary base change to the standard polynomial
resolution before passing to homotopy. -/
noncomputable abbrev derivedFrobeniusTwist :
    CommAlgCat.{max u v} A ⥤ SimplicialObject.Augmented (CommAlgCat.{max u v} A) :=
  CommAlgCat.polynomialAugmentedResolution A ⋙
    (whiskering _ _).obj (CommAlgCat.frobeniusTwist A p)

/-- Every level of the derived twist is a polynomial algebra over the new base. -/
def derivedFrobeniusTwistObjIso (B : CommAlgCat.{max u v} A) (n : ℕ) :
    (CommAlgCat.frobeniusTwist A p).obj
      (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n))) ≅
      ((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)) :=
  @extendScalarsMvPolynomialIso A A _ _ (frobenius A p).toAlgebra
    ((CommAlgCat.polynomialComonad A).resolutionStage n |>.obj B)

/-- In each degree, base change applies Frobenius to the polynomial coefficients. -/
@[simp] theorem derivedFrobeniusTwistObjIso_hom_tmul (B : CommAlgCat.{max u v} A)
    (n : ℕ) (a : A)
    (f : MvPolynomial (((CommAlgCat.polynomialComonad A).resolutionStage n).obj B) A) :
    (derivedFrobeniusTwistObjIso A p B n).hom.hom
      (CommAlgCat.frobeniusTwistTmul A p
        (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)))
        a f) = a • MvPolynomial.map (frobenius A p) f :=
  @extendScalarsMvPolynomialIso_hom_tmul A A _ _ (frobenius A p).toAlgebra _ a f

/-- Each coordinate of a resolution term lifts to the second tensor factor. -/
@[simp] theorem derivedFrobeniusTwistObjIso_inv_X (B : CommAlgCat.{max u v} A)
    (n : ℕ) (i : ((CommAlgCat.polynomialComonad A).resolutionStage n).obj B) :
    (derivedFrobeniusTwistObjIso A p B n).inv.hom (MvPolynomial.X i) =
      CommAlgCat.frobeniusTwistTmul A p
        (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)))
        1 (MvPolynomial.X i) :=
  @extendScalarsMvPolynomialIso_inv_X A A _ _ (frobenius A p).toAlgebra _ i

/-- Relative Frobenius from the twisted resolution to the original resolution, compatible
with their augmentations and natural in the resolved algebra. -/
def derivedRelativeFrobenius :
    derivedFrobeniusTwist.{u, v} A p ⟶ CommAlgCat.polynomialAugmentedResolution A :=
  Functor.whiskerLeft _ ((whiskering _ _).map (CommAlgCat.relativeFrobeniusNatTrans A p))

/-- On every simplicial level, the comparison is relative Frobenius of that term. -/
@[simp] theorem derivedRelativeFrobenius_app_left_app (B : CommAlgCat.{max u v} A)
    (n : SimplexCategoryᵒᵖ) :
    ((derivedRelativeFrobenius A p).app B).left.app n =
      (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj n).relativeFrobenius p :=
  CommAlgCat.relativeFrobeniusNatTrans_app A p _

/-- On augmentation targets the comparison is the ordinary relative Frobenius. -/
@[simp] theorem derivedRelativeFrobenius_app_right (B : CommAlgCat.{max u v} A) :
    ((derivedRelativeFrobenius A p).app B).right = B.relativeFrobenius p :=
  CommAlgCat.relativeFrobeniusNatTrans_app A p B

open AlgebraicTopology Limits MonoidalCategory

variable {A}

local notation "U" => (forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A))

/-- The derived Frobenius twist with its augmentation, viewed as simplicial modules
over the new base. -/
noncomputable abbrev derivedFrobeniusTwistModule (B : CommAlgCat.{u} A) :
    SimplicialObject.Augmented (ModuleCat.{u} A) :=
  ((whiskering _ _).obj U).obj ((derivedFrobeniusTwist A p).obj B)

/-- The alternating face map complex of the derived twist, augmented to the ordinary
twist placed in degree zero. -/
noncomputable abbrev derivedFrobeniusTwistAugmentation (B : CommAlgCat.{u} A) :
    (alternatingFaceMapComplex _).obj (derivedFrobeniusTwistModule p B).left ⟶
      (ChainComplex.single₀ _).obj (derivedFrobeniusTwistModule p B).right :=
  AlternatingFaceMapComplex.ε.app (derivedFrobeniusTwistModule p B)

local notation "F" => ModuleCat.extendScalars (frobenius A p)
local notation "G" => ModuleCat.restrictScalars (frobenius A p)

/-- The alternating face complex of the twist is the termwise Frobenius base change of
the projective resolution supplied by the polynomial resolution. -/
def derivedFrobeniusTwistComplexIso (B : CommAlgCat.{u} A) :
    ((F).mapHomologicalComplex (.down ℕ)).obj B.polynomialModuleResolution.complex ≅
      (alternatingFaceMapComplex _).obj (derivedFrobeniusTwistModule p B).left :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  polynomialBaseChangeComplexIso A B

/-- At each level the twist comparison uses the inverse underlying-module comparison
for Frobenius base change. -/
@[simp] theorem derivedFrobeniusTwistComplexIso_hom_f (B : CommAlgCat.{u} A) (n : ℕ) :
    letI : Algebra A A := (frobenius A p).toAlgebra
    (derivedFrobeniusTwistComplexIso p B).hom.f n =
      (F).map ((eqToHom (polynomialModuleResolution_complex B)).f n) ≫
        (extendScalarsForgetIso A A).inv.app
          (((polynomialAugmentedResolution A).obj B).left.obj (op (SimplexCategory.mk n))) :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  polynomialBaseChangeComplexIso_hom_f A B n

/-- In degree zero the twist comparison intertwines the augmentation with Frobenius
base change of the projective resolution map. -/
theorem derivedFrobeniusTwistComplexIso_hom_comp_augmentation_f_zero (B : CommAlgCat.{u} A) :
    letI : Algebra A A := (frobenius A p).toAlgebra
    ((derivedFrobeniusTwistComplexIso p B).hom ≫ derivedFrobeniusTwistAugmentation p B ≫
      (ChainComplex.single₀ _).map ((extendScalarsForgetIso A A).app B).hom).f 0 =
        (F).map (B.polynomialModuleResolution.π.f 0) :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  polynomialBaseChangeComplexIso_hom_comp_augmentation_f_zero A B

/-- After restriction of scalars along Frobenius, the homology of the derived twist is
`Tor_n^A(Frob_*A, B)`. -/
def derivedFrobeniusTwistHomologyIsoTor (B : CommAlgCat.{u} A) (n : ℕ) :
    (G).obj
        (((alternatingFaceMapComplex _).obj (derivedFrobeniusTwistModule p B).left).homology n) ≅
      ((Tor (ModuleCat.{u} A) n).obj ((G).obj (𝟙_ (ModuleCat.{u} A)))).obj
        ((U).obj B) :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  polynomialBaseChangeHomologyIsoTor A B n

/-- The augmentation to the ordinary twist induces an isomorphism in degree zero. -/
theorem quasiIsoAt_zero_derivedFrobeniusTwistAugmentation (B : CommAlgCat.{u} A) :
    QuasiIsoAt (derivedFrobeniusTwistAugmentation p B) 0 :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  quasiIsoAt_zero_polynomialBaseChangeAugmentation A B

/-- The comparison to the ordinary Frobenius twist is a quasi-isomorphism exactly when
all positive Tor groups with the Frobenius-scalars module vanish. -/
theorem quasiIso_derivedFrobeniusTwistAugmentation_iff (B : CommAlgCat.{u} A) :
    QuasiIso (derivedFrobeniusTwistAugmentation p B) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
        ((G).obj (𝟙_ (ModuleCat.{u} A)))).obj ((U).obj B)) :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  quasiIso_polynomialBaseChangeAugmentation_iff A B

end CommAlgCat
