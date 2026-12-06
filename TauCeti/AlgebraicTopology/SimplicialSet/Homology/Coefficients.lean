/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Rat

/-!
# Exactness of simplicial chains in the coefficients

Simplicial chains send a short exact sequence of coefficients to a short exact sequence of chain
complexes whenever coproducts in the coefficient category are exact. The construction is Mathlib's
`SSet.chainComplexFunctor`, whose degree-n object is a coproduct of coefficient objects over
the n-simplices. Applying the homology long
exact sequence gives the coefficient connecting homomorphisms, including Bockstein maps.

For an additive functor `F : C ⥤ D` preserving coproducts and homology,
`SSet.chainComplexFunctorObjCompMapIso` and `SSet.homologyFunctorObjCompIso` commute `F` with
simplicial chains and homology naturally in the simplicial set, and
`SSet.chainComplexFunctorObjCompMapIso_inv_naturality_coeff` and
`SSet.homologyFunctorObjCompIso_inv_naturality_coeff` give their naturality in the coefficients.

Extension of scalars along a ring map `f : R →+* S` with exact extension of scalars, such as a
flat one, commutes with homology: `SSet.homologyExtendScalarsIso` identifies the extension of
scalars of the homology with coefficients in `R` with the homology with coefficients in `S`,
naturally in the simplicial set (`SSet.homologyExtendScalarsIso_hom_naturality`). The instance
`ModuleCat.preservesFiniteLimits_extendScalars_intCastRat`, the `ℤ → ℚ` case of
`ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`, supplies the exactness for the flat
map `ℤ → ℚ`, which compares integral and rational homology.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.A, change of coefficients.
-/

public noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe w v v' u u'

namespace CategoryTheory.ShortComplex.ShortExact

/-- Simplicial chains preserve short exact coefficient sequences when coproducts are exact. -/
lemma map_simplicialChains {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] [AB4OfSize.{w} C] {S : ShortComplex C}
    (hS : S.ShortExact) (X : SSet.{w}) :
    (S.map ((SSet.chainComplexFunctor C).flip.obj X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F : C ⥤ C := Functor.const (Discrete (X _⦋n⦌)) ⋙ colim
  -- In degree n the chain functor is the coproduct of the constant coefficient diagram.
  convert hS.map_of_exact F using 1
  rfl

end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat

/-- Rational extension of scalars is exact, since `ℚ` is a localization of `ℤ`. This is the
`ℤ → ℚ` case of `ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`, stated for
`Int.castRingHom ℚ`, which instance search does not match against `algebraMap ℤ ℚ`. -/
instance preservesFiniteLimits_extendScalars_intCastRat :
    Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars (Int.castRingHom ℚ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ) :=
  haveI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  preservesFiniteLimits_extendScalars_algebraMap (R := ℤ) (S := ℚ)

end ModuleCat

namespace SSet

/-- **Extension of scalars commutes with simplicial homology** along a ring map `f : R →+* S` whose
extension of scalars is exact, for instance a flat one
(`ModuleCat.preservesFiniteLimits_extendScalars_of_flat`): extending scalars of the homology with
coefficients in `R` gives the homology with coefficients in `S`. The `R`-coefficient object is the
native `ULift R`; the `S`-coefficient object is `S`. -/
def homologyExtendScalarsIso {R S : Type u} [CommRing R] [CommRing S] (X : SSet.{u})
    (f : R →+* S) [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] (n : ℕ) :
    (ModuleCat.extendScalars f).obj (X.homology (ModuleCat.of R (ULift.{u} R)) n) ≅
      X.homology (ModuleCat.of S S) n := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := ModuleCat.extendScalars f
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let M := ModuleCat.of R (ULift.{u} R)
  let C := X.chainComplex M
  let eUnit : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
    letI := f.toAlgebra
    (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  let eM : F.obj M ≅ ModuleCat.of S S :=
    F.mapIso ULift.moduleEquiv.toModuleIso ≪≫ eUnit
  let eH : F.obj (C.homology n) ≅ X.homology (F.obj M) n :=
    ((C.sc n).mapHomologyIso F).symm ≪≫
      HomologicalComplex.homologyMapIso ((SSet.chainComplexFunctorObjCompMapIso F M).app X) n
  let eC : X.homology (F.obj M) n ≅ X.homology (ModuleCat.of S S) n :=
    HomologicalComplex.homologyMapIso
      (((SSet.chainComplexFunctor.{u} (ModuleCat.{u} S)).flip.obj X).mapIso eM) n
  exact eH ≪≫ eC

/-- The identification `SSet.homologyExtendScalarsIso` is the composite of three comparisons:
extension of scalars commutes with the homology of the chain complex, with the simplicial chain
complex, and carries the coefficients `ULift R` to `S`. -/
theorem homologyExtendScalarsIso_hom {R S : Type u} [CommRing R] [CommRing S] (X : SSet.{u})
    (f : R →+* S) [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] (n : ℕ) :
    (X.homologyExtendScalarsIso f n).hom =
      (((X.chainComplex (ModuleCat.of R (ULift.{u} R))).sc n).mapHomologyIso
          (ModuleCat.extendScalars f)).inv ≫
        HomologicalComplex.homologyMap ((SSet.chainComplexFunctorObjCompMapIso
          (ModuleCat.extendScalars f) (ModuleCat.of R (ULift.{u} R))).hom.app X) n ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor (ModuleCat.{u} S)).flip.obj X).map
            ((ModuleCat.extendScalars f).map ULift.moduleEquiv.toModuleIso.hom ≫
              (letI := f.toAlgebra; (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso.hom)))
          n :=
  (rfl)

/-- The identification of the extension of scalars of the homology with coefficients in `R` with
the homology with coefficients in `S` is natural in the simplicial set. -/
@[reassoc]
theorem homologyExtendScalarsIso_hom_naturality {R S : Type u} [CommRing R] [CommRing S]
    {X Y : SSet.{u}} (g : X ⟶ Y) (f : R →+* S)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] (n : ℕ) :
    (ModuleCat.extendScalars f).map (SSet.homologyMap g (ModuleCat.of R (ULift.{u} R)) n) ≫
        (Y.homologyExtendScalarsIso f n).hom =
      (X.homologyExtendScalarsIso f n).hom ≫ SSet.homologyMap g (ModuleCat.of S S) n := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := ModuleCat.extendScalars f
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let M := ModuleCat.of R (ULift.{u} R)
  let eM : F.obj M ≅ ModuleCat.of S S := F.mapIso ULift.moduleEquiv.toModuleIso ≪≫
    (letI := f.toAlgebra; (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso)
  -- `homologyExtendScalarsIso` is the composite of three comparisons, each natural.
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.down ℕ) n).map (chainComplexMap g M)) F
  have h₂ := congrArg (HomologicalComplex.homologyMap · n)
    ((SSet.chainComplexFunctorObjCompMapIso F M).hom.naturality g)
  have h₃ := congrArg (HomologicalComplex.homologyMap · n)
    (((SSet.chainComplexFunctor (ModuleCat.{u} S)).map eM.hom).naturality g)
  simp only [HomologicalComplex.homologyMap_comp, Functor.comp_map] at h₂ h₃
  rw [homologyExtendScalarsIso_hom, homologyExtendScalarsIso_hom]
  -- The squares name the same objects in different unfolded forms, so they are chained explicitly.
  exact ((reassoc_of% h₁) _).trans <| congrArg (_ ≫ ·) <| ((reassoc_of% h₂) _).trans <|
    congrArg (_ ≫ ·) h₃

section MapCoefficients

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]

/-- The inverse comparison `C(X; F R) ≅ F (C(X; R))` on simplicial chains is natural in the
coefficient object `R`. -/
@[reassoc]
lemma chainComplexFunctorObjCompMapIso_inv_naturality_coeff
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : SSet.{w}) :
    ((chainComplexFunctor D).map (F.map φ)).app X ≫
        (chainComplexFunctorObjCompMapIso F R₂).inv.app X =
      (chainComplexFunctorObjCompMapIso F R₁).inv.app X ≫
        (F.mapHomologicalComplex (.down ℕ)).map
          (((chainComplexFunctor C).map φ).app X) := by
  rw [← Iso.app_inv, ← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    Iso.app_hom, Iso.app_hom]
  ext n
  refine (isColimitOfPreserves F (X.isColimitChainComplexXCofan R₁ n)).hom_ext fun ⟨x⟩ ↦ ?_
  dsimp [chainComplexXCofan]
  have hL := ιChainComplex_chainComplexFunctor_map_app_f φ x
  have hR := ιChainComplex_chainComplexFunctor_map_app_f (F.map φ) x
  rw [← Category.assoc, map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f, hR,
    ← Category.assoc, ← F.map_comp, hL, F.map_comp_assoc,
    map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- **Simplicial homology commutes with an exact coproduct-preserving functor of coefficients**:
`F (Hₙ(X; R)) ≅ Hₙ(X; F R)`, naturally in the simplicial set `X`. -/
def homologyFunctorObjCompIso (R : C) (n : ℕ) :
    homologyFunctor R n ⋙ F ≅ homologyFunctor (F.obj R) n :=
  Functor.isoWhiskerLeft ((chainComplexFunctor C).obj R)
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).symm ≪≫
    Functor.isoWhiskerRight (chainComplexFunctorObjCompMapIso F R)
      (HomologicalComplex.homologyFunctor D (.down ℕ) n)

/-- The forward component at `X` of `SSet.homologyFunctorObjCompIso`. -/
lemma homologyFunctorObjCompIso_hom_app (R : C) (n : ℕ) (X : SSet.{w}) :
    (homologyFunctorObjCompIso F R n).hom.app X =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (X.chainComplex R) ≫
        HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).hom.app X) n :=
  (rfl)

/-- The inverse component at `X` of `SSet.homologyFunctorObjCompIso`. -/
lemma homologyFunctorObjCompIso_inv_app (R : C) (n : ℕ) (X : SSet.{w}) :
    (homologyFunctorObjCompIso F R n).inv.app X =
      HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R).inv.app X) n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (X.chainComplex R) :=
  (rfl)

/-- The inverse comparison `Hₙ(X; F R) ≅ F (Hₙ(X; R))` on simplicial homology is natural in the
coefficient object `R`. -/
@[reassoc]
lemma homologyFunctorObjCompIso_inv_naturality_coeff
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : SSet.{w}) (n : ℕ) :
    HomologicalComplex.homologyMap (((chainComplexFunctor D).map (F.map φ)).app X) n ≫
        (homologyFunctorObjCompIso F R₂ n).inv.app X =
      (homologyFunctorObjCompIso F R₁ n).inv.app X ≫
        F.map (HomologicalComplex.homologyMap (((chainComplexFunctor C).map φ).app X) n) := by
  rw [homologyFunctorObjCompIso_inv_app, homologyFunctorObjCompIso_inv_app]
  have hchain : HomologicalComplex.homologyMap
        (((chainComplexFunctor D).map (F.map φ)).app X) n ≫
      HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R₂).inv.app X) n =
      HomologicalComplex.homologyMap ((chainComplexFunctorObjCompMapIso F R₁).inv.app X) n ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
          (((chainComplexFunctor C).map φ).app X)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (chainComplexFunctorObjCompMapIso_inv_naturality_coeff F φ X)
  have hnat := (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.naturality
    (((chainComplexFunctor C).map φ).app X)
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hnat
  dsimp only [homologyFunctor, Functor.comp_obj]
  rw [← Category.assoc, hchain, Category.assoc, hnat, Category.assoc]

end MapCoefficients

end SSet
