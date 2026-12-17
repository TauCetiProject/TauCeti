/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Module
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Homology
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings

/-!
# Base change of the polynomial resolution

After restriction of scalars the homology of the base-changed resolution computes
Tor with the new base ring. Its augmentation is a quasi-isomorphism precisely when
these Tor groups vanish in positive degrees.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

universe u

namespace CommAlgCat

variable {A : Type u} [CommRing A] (S : Type u) [CommRing S] [Algebra A S]

open AlgebraicTopology Limits MonoidalCategory HomologicalComplex

local notation "V" => (forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ (AlgCat S) (ModuleCat S))

local notation "U" => (forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A))

/-- The augmented simplicial module obtained by base change of the polynomial resolution. -/
noncomputable abbrev polynomialBaseChangeModule (B : CommAlgCat.{u} A) :
    SimplicialObject.Augmented (ModuleCat.{u} S) :=
  ((whiskering _ _).obj V).obj
    (((whiskering _ _).obj (extendScalars A S)).obj ((polynomialAugmentedResolution A).obj B))

/-- The alternating face complex after base change, augmented to the ordinary
base change in degree zero. -/
noncomputable abbrev polynomialBaseChangeAugmentation (B : CommAlgCat.{u} A) :
    (alternatingFaceMapComplex _).obj (polynomialBaseChangeModule S B).left ⟶
      (ChainComplex.single₀ _).obj (polynomialBaseChangeModule S B).right :=
  AlternatingFaceMapComplex.ε.app (polynomialBaseChangeModule S B)

local notation "F" => ModuleCat.extendScalars (algebraMap A S)
local notation "G" => ModuleCat.restrictScalars (algebraMap A S)

/-- The alternating face complex of the base change is the termwise base change of
the projective resolution supplied by the polynomial resolution. -/
def polynomialBaseChangeComplexIso (B : CommAlgCat.{u} A) :
    ((F).mapHomologicalComplex (.down ℕ)).obj B.polynomialModuleResolution.complex ≅
      (alternatingFaceMapComplex _).obj (polynomialBaseChangeModule S B).left :=
  ((F).mapHomologicalComplex (.down ℕ)).mapIso (eqToIso (polynomialModuleResolution_complex B)) ≪≫
  (alternatingFaceMapComplexCompMapHomologicalComplexIso (F : ModuleCat.{u} A ⥤ _)).app
    (((whiskering _ _).obj U).obj ((polynomialAugmentedResolution A).obj B)).left ≪≫
  (alternatingFaceMapComplex _).mapIso
    (Functor.isoWhiskerLeft ((polynomialAugmentedResolution A).obj B).left
      (extendScalarsForgetIso A S).symm)

/-- At each level the comparison identifies the resolution term and then applies
the inverse of the underlying-module comparison. -/
@[simp] theorem polynomialBaseChangeComplexIso_hom_f (B : CommAlgCat.{u} A) (n : ℕ) :
    (polynomialBaseChangeComplexIso S B).hom.f n =
      (F).map ((eqToHom (polynomialModuleResolution_complex B)).f n) ≫
        (extendScalarsForgetIso A S).inv.app
          (((polynomialAugmentedResolution A).obj B).left.obj (op (SimplexCategory.mk n))) := by
  simp only [polynomialBaseChangeComplexIso, Iso.trans_hom, comp_f]
  -- The alternating face comparison is the identity in each degree.
  exact congrArg ((F).map ((eqToHom (polynomialModuleResolution_complex B)).f n) ≫ ·)
    (Category.id_comp _)

/-- After restriction of scalars the homology of the base-changed resolution is
`Tor_n^A(S, B)`. -/
def polynomialBaseChangeHomologyIsoTor (B : CommAlgCat.{u} A) (n : ℕ) :
    (G).obj (((alternatingFaceMapComplex _).obj (polynomialBaseChangeModule S B).left).homology n) ≅
      ((Tor (ModuleCat.{u} A) n).obj ((G).obj (𝟙_ (ModuleCat.{u} S)))).obj
        ((U).obj B) := by
  let P := B.polynomialModuleResolution
  let e' := (CategoryTheory.Functor.mapHomologicalComplexCompIso
    (ModuleCat.extendScalarsCompRestrictScalarsIso (algebraMap A S)) (.down ℕ)).app P.complex
  let K := (alternatingFaceMapComplex _).obj (polynomialBaseChangeModule S B).left
  -- The short complex of the mapped complex is definitionally (K.sc n).map G.
  exact (ShortComplex.mapHomologyIso (K.sc n) G).symm ≪≫
    (homologyFunctor _ _ n).mapIso
      (((G).mapHomologicalComplex _).mapIso (polynomialBaseChangeComplexIso S B).symm ≪≫ e') ≪≫
    (P.isoLeftDerivedObj _ n).symm

/-- In degree zero the comparison intertwines the augmentation with the scalar
extension of the projective resolution map. -/
theorem polynomialBaseChangeComplexIso_hom_comp_augmentation_f_zero
    (B : CommAlgCat.{u} A) :
    ((polynomialBaseChangeComplexIso S B).hom ≫ polynomialBaseChangeAugmentation S B ≫
      (ChainComplex.single₀ _).map ((extendScalarsForgetIso A S).app B).hom).f 0 =
        (F).map (B.polynomialModuleResolution.π.f 0) := by
  -- In degree zero the alternating face comparison is the identity, so the remaining
  -- square is naturality of the module comparison at the polynomial counit.
  simp only [polynomialModuleResolution_π, polynomialBaseChangeAugmentation, comp_f,
    AlternatingFaceMapComplex.ε_app_f_zero]
  rw [polynomialBaseChangeComplexIso_hom_f]
  -- For associativity, the two complexes in degree zero are definitionally the
  -- values of U ⋙ F and extendScalars A S ⋙ V on the zeroth resolution term.
  erw [Category.assoc]
  -- For map_comp, the target of the whiskered augmentation is definitionally
  -- U.obj B, the module resolved by B.polynomialModuleResolution.
  erw [Functor.map_comp]
  apply congrArg ((F).map ((eqToHom (polynomialModuleResolution_complex B)).f 0) ≫ ·)
  exact NatIso.naturality_1 (extendScalarsForgetIso A S)
    (((polynomialAugmentedResolution A).obj B).hom.app (op (SimplexCategory.mk 0)))

/-- The augmentation to the ordinary base change induces an isomorphism in degree zero. -/
theorem quasiIsoAt_zero_polynomialBaseChangeAugmentation (B : CommAlgCat.{u} A) :
    QuasiIsoAt (polynomialBaseChangeAugmentation S B) 0 := by
  let P := B.polynomialModuleResolution
  let e := polynomialBaseChangeComplexIso S B
  let X := (U ⋙ F).obj B
  let ε := polynomialBaseChangeAugmentation S B ≫
    (ChainComplex.single₀ _).map ((extendScalarsForgetIso A S).app B).hom
  have hop : opcyclesMap (e.hom ≫ ε) 0 ≫ (singleObjOpcyclesSelfIso (.down ℕ) 0 X).inv =
      P.fromLeftDerivedZero' F := by
    -- Precompose with the quotient map to compare maps on degree-zero terms.
    rw [← cancel_epi ((((F).mapHomologicalComplex _).obj P.complex).pOpcycles 0),
      p_opcyclesMap_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
    -- Identify the opcycles of the single complex with X to recover the augmentation square.
    rw [pOpcycles_singleObjOpcyclesSelfIso_inv, ChainComplex.single₀ObjXSelf,
      Iso.refl_hom, Category.comp_id]
    exact polynomialBaseChangeComplexIso_hom_comp_augmentation_f_zero S B
  have h : homologyMap (e.hom ≫ ε) 0 ≫ (singleObjHomologySelfIso (.down ℕ) 0 X).hom =
      (ChainComplex.isoHomologyι₀ _).hom ≫ P.fromLeftDerivedZero' F := by
    rw [← homologyι_singleObjOpcyclesSelfIso_inv, homologyι_naturality_assoc, hop]
    rw [ChainComplex.isoHomologyι₀, isoHomologyι_hom]
  have : PreservesColimitsOfSize.{0, 0} (F : ModuleCat.{u} A ⥤ _) :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A S)).leftAdjoint_preservesColimits
  have : IsIso (homologyMap (e.hom ≫ ε) 0) := IsIso.of_isIso_fac_right h
  apply (quasiIsoAt_iff_comp_right _
    ((ChainComplex.single₀ _).map ((extendScalarsForgetIso A S).app B).hom) 0).1
  exact (quasiIsoAt_iff_comp_left e.hom ε 0).1
    ((quasiIsoAt_iff_isIso_homologyMap _ _).2 this)

/-- The comparison to the ordinary base change is a quasi-isomorphism exactly when
all positive Tor groups with the new base ring vanish. -/
theorem quasiIso_polynomialBaseChangeAugmentation_iff (B : CommAlgCat.{u} A) :
    QuasiIso (polynomialBaseChangeAugmentation S B) ↔
      ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
        ((G).obj (𝟙_ (ModuleCat.{u} S)))).obj ((U).obj B)) := by
  have hpos (n : ℕ) := quasiIsoAt_iff_exactAt' (polynomialBaseChangeAugmentation S B)
    (n + 1) (ChainComplex.exactAt_succ_single_obj _ n)
  rw [quasiIso_iff]
  constructor
  · intro h n
    have hz := (exactAt_iff_isZero_homology _ _).1 ((hpos n).1 (h (n + 1)))
    exact ((G).map_isZero hz).of_iso (polynomialBaseChangeHomologyIsoTor S B (n + 1)).symm
  · intro h n
    cases n with
    | zero => exact quasiIsoAt_zero_polynomialBaseChangeAugmentation S B
    | succ n =>
      apply (hpos n).2
      rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
      apply (G).map_injective
      rw [(G).map_id, (G).map_zero]
      exact ((h n).of_iso (polynomialBaseChangeHomologyIsoTor S B (n + 1))).eq_of_src _ _

end CommAlgCat
