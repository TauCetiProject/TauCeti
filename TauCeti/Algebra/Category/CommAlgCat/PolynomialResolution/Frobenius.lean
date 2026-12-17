/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Frobenius
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Homology
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings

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
def frobeniusTwistPolynomialIso (B : CommAlgCat.{max u v} A) (n : ℕ) :
    (CommAlgCat.frobeniusTwist A p).obj
      (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n))) ≅
      ((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)) :=
  CommAlgCat.frobeniusTwistMvPolynomialIso A p
    ((CommAlgCat.polynomialComonad A).resolutionStage n |>.obj B)

/-- In each degree, base change applies Frobenius to the polynomial coefficients. -/
@[simp] theorem frobeniusTwistPolynomialIso_hom_tmul (B : CommAlgCat.{max u v} A)
    (n : ℕ) (a : A)
    (f : MvPolynomial (((CommAlgCat.polynomialComonad A).resolutionStage n).obj B) A) :
    (frobeniusTwistPolynomialIso A p B n).hom.hom
      (CommAlgCat.frobeniusTwistTmul A p
        (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)))
        a f) = a • MvPolynomial.map (frobenius A p) f :=
  CommAlgCat.frobeniusTwistMvPolynomialIso_hom_tmul A p _ a f

/-- Each coordinate of a resolution term lifts to the second tensor factor. -/
@[simp] theorem frobeniusTwistPolynomialIso_inv_X (B : CommAlgCat.{max u v} A)
    (n : ℕ) (i : ((CommAlgCat.polynomialComonad A).resolutionStage n).obj B) :
    (frobeniusTwistPolynomialIso A p B n).inv.hom (MvPolynomial.X i) =
      CommAlgCat.frobeniusTwistTmul A p
        (((CommAlgCat.polynomialSimplicialResolution A).obj B).obj (op (SimplexCategory.mk n)))
        1 (MvPolynomial.X i) :=
  CommAlgCat.frobeniusTwistMvPolynomialIso_inv_X A p _ i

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

open AlgebraicTopology Limits MonoidalCategory HomologicalComplex

variable {A}

local notation "U" => (forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A))

/-- The derived Frobenius twist with its augmentation, viewed as simplicial modules
over the new base. -/
noncomputable abbrev frobeniusTwistModule (B : CommAlgCat.{u} A) :
    SimplicialObject.Augmented (ModuleCat.{u} A) :=
  ((whiskering _ _).obj U).obj ((derivedFrobeniusTwist A p).obj B)

/-- The alternating face map complex of the derived twist, augmented to the ordinary
twist placed in degree zero. -/
noncomputable abbrev frobeniusTwistAugmentation (B : CommAlgCat.{u} A) :
    (alternatingFaceMapComplex _).obj (frobeniusTwistModule p B).left ⟶
      (ChainComplex.single₀ _).obj (frobeniusTwistModule p B).right :=
  AlternatingFaceMapComplex.ε.app (frobeniusTwistModule p B)

local notation "F" => ModuleCat.extendScalars (frobenius A p)
local notation "G" => ModuleCat.restrictScalars (frobenius A p)

-- Both scalar extensions use the same tensor product: the module on the left factor
-- from (frobenius A p).toAlgebra is definitionally restriction of scalars along Frobenius.
-- On morphisms both functors tensor with the identity on the new base.
private def frobeniusTwistForgetIso :
    CommAlgCat.frobeniusTwist.{u, u} A p ⋙ U ≅ U ⋙ F :=
  Iso.refl _

private def frobeniusTwistModuleIso (B : CommAlgCat.{u} A) :
    (frobeniusTwistModule p B).right ≅ (F).obj ((U).obj B) :=
  (frobeniusTwistForgetIso (A := A) p).app B

/-- The alternating face complex of the twist is the termwise Frobenius base change of
the projective resolution supplied by the polynomial resolution. -/
def frobeniusTwistComplexIso (B : CommAlgCat.{u} A) :
    ((F).mapHomologicalComplex (.down ℕ)).obj B.polynomialModuleResolution.complex ≅
      (alternatingFaceMapComplex _).obj (frobeniusTwistModule p B).left :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso (F : ModuleCat.{u} A ⥤ _)).app
    (((whiskering _ _).obj U).obj ((polynomialAugmentedResolution A).obj B)).left ≪≫
  (alternatingFaceMapComplex _).mapIso
    (Functor.isoWhiskerLeft ((polynomialAugmentedResolution A).obj B).left
      (frobeniusTwistForgetIso (A := A) p).symm)

/-- After restriction of scalars along Frobenius, the homology of the derived twist is
`Tor_n^A(Frob_*A, B)`. -/
def frobeniusTwistHomologyIsoTor (B : CommAlgCat.{u} A) (n : ℕ) :
    (G).obj (((alternatingFaceMapComplex _).obj (frobeniusTwistModule p B).left).homology n) ≅
      ((Tor (ModuleCat.{u} A) n).obj ((G).obj (𝟙_ (ModuleCat.{u} A)))).obj
        ((U).obj B) := by
  let P := B.polynomialModuleResolution
  let e' := (CategoryTheory.Functor.mapHomologicalComplexCompIso
    (ModuleCat.extendScalarsCompRestrictScalarsIso (frobenius A p)) (.down ℕ)).app P.complex
  let K := (alternatingFaceMapComplex _).obj (frobeniusTwistModule p B).left
  -- The short complex of the mapped complex is definitionally (K.sc n).map G.
  exact (ShortComplex.mapHomologyIso (K.sc n) G).symm ≪≫
    (homologyFunctor _ _ n).mapIso
      (((G).mapHomologicalComplex _).mapIso (frobeniusTwistComplexIso p B).symm ≪≫ e') ≪≫
    (P.isoLeftDerivedObj _ n).symm

private theorem frobeniusTwistComplexIso_hom_comp_augmentation_f_zero
    (B : CommAlgCat.{u} A) :
    ((frobeniusTwistComplexIso p B).hom ≫ frobeniusTwistAugmentation p B ≫
      (ChainComplex.single₀ _).map (frobeniusTwistModuleIso p B).hom).f 0 =
        (F).map (B.polynomialModuleResolution.π.f 0) := by
  -- In degree zero the alternating face comparison is the identity, so the remaining
  -- square is naturality of the module comparison at the polynomial counit.
  simp only [polynomialModuleResolution_π, frobeniusTwistAugmentation, comp_f,
    ChainComplex.single₀_map_f_zero, AlternatingFaceMapComplex.ε_app_f_zero]
  exact NatIso.naturality_1 (frobeniusTwistForgetIso (A := A) p)
    (((polynomialAugmentedResolution A).obj B).hom.app (op (SimplexCategory.mk 0)))

/-- The augmentation to the ordinary twist induces an isomorphism in degree zero. -/
theorem quasiIsoAt_zero_frobeniusTwistAugmentation (B : CommAlgCat.{u} A) :
    QuasiIsoAt (frobeniusTwistAugmentation p B) 0 := by
  let P := B.polynomialModuleResolution
  let e := frobeniusTwistComplexIso p B
  let X := (F).obj ((U).obj B)
  let ε := frobeniusTwistAugmentation p B ≫
    (ChainComplex.single₀ _).map (frobeniusTwistModuleIso p B).hom
  have hop : opcyclesMap (e.hom ≫ ε) 0 ≫ (singleObjOpcyclesSelfIso (.down ℕ) 0 X).inv =
      P.fromLeftDerivedZero' F := by
    rw [← cancel_epi ((((F).mapHomologicalComplex _).obj P.complex).pOpcycles 0),
      p_opcyclesMap_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      pOpcycles_singleObjOpcyclesSelfIso_inv, ChainComplex.single₀ObjXSelf,
      Iso.refl_hom, Category.comp_id]
    exact frobeniusTwistComplexIso_hom_comp_augmentation_f_zero p B
  have h : homologyMap (e.hom ≫ ε) 0 ≫ (singleObjHomologySelfIso (.down ℕ) 0 X).hom =
      (ChainComplex.isoHomologyι₀ _).hom ≫ P.fromLeftDerivedZero' F := by
    rw [← homologyι_singleObjOpcyclesSelfIso_inv, homologyι_naturality_assoc, hop]
    rw [ChainComplex.isoHomologyι₀, isoHomologyι_hom]
  have : PreservesColimitsOfSize.{0, 0} (F : ModuleCat.{u} A ⥤ _) :=
    (ModuleCat.extendRestrictScalarsAdj (frobenius A p)).leftAdjoint_preservesColimits
  have : IsIso (homologyMap (e.hom ≫ ε) 0) := IsIso.of_isIso_fac_right h
  apply (quasiIsoAt_iff_comp_right _
    ((ChainComplex.single₀ _).map (frobeniusTwistModuleIso p B).hom) 0).1
  exact (quasiIsoAt_iff_comp_left e.hom ε 0).1
    ((quasiIsoAt_iff_isIso_homologyMap _ _).2 this)

/-- The comparison to the ordinary Frobenius twist is a quasi-isomorphism exactly when
all positive Tor groups with the Frobenius-scalars module vanish. -/
theorem quasiIso_frobeniusTwistAugmentation_iff (B : CommAlgCat.{u} A) :
    QuasiIso (frobeniusTwistAugmentation p B) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
        ((G).obj (𝟙_ (ModuleCat.{u} A)))).obj ((U).obj B)) := by
  have hpos (n : ℕ) := quasiIsoAt_iff_exactAt' (frobeniusTwistAugmentation p B)
    (n + 1) (ChainComplex.exactAt_succ_single_obj _ n)
  rw [quasiIso_iff]
  constructor
  · intro h n
    have hz := (exactAt_iff_isZero_homology _ _).1 ((hpos n).1 (h (n + 1)))
    exact ((G).map_isZero hz).of_iso (frobeniusTwistHomologyIsoTor p B (n + 1)).symm
  · intro h n
    cases n with
    | zero => exact quasiIsoAt_zero_frobeniusTwistAugmentation p B
    | succ n =>
      apply (hpos n).2
      rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
      apply (G).map_injective
      rw [(G).map_id, (G).map_zero]
      exact ((h n).of_iso (frobeniusTwistHomologyIsoTor p B (n + 1))).eq_of_src _ _

end CommAlgCat
