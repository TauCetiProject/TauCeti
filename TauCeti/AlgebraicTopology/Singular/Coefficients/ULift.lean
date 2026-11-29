/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Singular homology with universe-lifted ring coefficients

For a ring `R : Type v` and a topological space `X : TopCat.{max v u}`, the singular homology of `X`
with coefficients in `R` can be formed in two ways:

* inside `ModuleCat.{max v u} R`, with coefficient object `ModuleCat.of R (ULift.{u} R)`, which is
  the form used by coefficient exact sequences and the Hurewicz homomorphism over `R`;
* inside `ModuleCat.{max v u} (ULift.{u} R)`, with coefficient ring `ULift.{u} R`, which is the
  homology of `TauCeti.singularChains (ULift.{u} R)` and compares directly with normalized cubical
  chains over `ULift.{u} R`.

Since restriction of scalars along `(ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R`
is exact and preserves all coproducts, the two agree: the `R`-module homology is the
`ULift.{u} R`-ring homology with its scalars restricted to `R` (`TopCat.singularHomologyUliftIso`).
On underlying abelian groups this furnishes a natural additive equivalence
`TopCat.singularHomologyUliftAddEquiv` intertwined with `ULift.up : R → ULift.{u} R`, and one
homology group vanishes if and only if the other does (`TopCat.isZero_singularHomology_ulift_iff`).

When `R = ℤ : Type 0`, `max 0 u` is definitionally `u`, so these declarations apply directly to
`X : TopCat.{u}` with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`.

## Main declarations

* `TopCat.singularHomologyUliftIso`: `Hₙ(X; ModuleCat.of R (ULift.{u} R))` is isomorphic to the
  restriction of scalars of `Hₙ(X; ModuleCat.of (ULift.{u} R) (ULift.{u} R))`.
* `TopCat.singularHomologyUliftAddEquiv`: the induced natural additive equivalence with the
  homology of `TauCeti.singularChains (ULift.{u} R)`.
* `TopCat.isZero_singularHomology_ulift_iff`: vanishing equivalence between the two models.
* `TopCat.singularHomologyUliftModuleIso` and `TopCat.isZero_singularHomology_uliftModule_iff`:
  isomorphism and vanishing equivalence for singular homology with coefficients in an arbitrary
  `R`-module `M`, viewing `M` as a `ULift.{u} R`-module.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace TopCat

/-- **Singular homology with `ULift.{u} R` as an `R`-module agrees with singular homology over the
ring `ULift.{u} R`**: the former is isomorphic in `ModuleCat.{max v u} R` to the restriction of
scalars of the latter along `ULift.up : R →+* ULift.{u} R`. -/
def singularHomologyUliftIso (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X ≅
      (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{max v u} R) n).mapIso
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{max v u}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).app X).symm

/-- Explicit formula for the forward morphism of `TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftIso_hom (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (X.singularHomologyUliftIso R n).hom =
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).map
          (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{max v u}
            ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).inv.app X :=
  (rfl)

/-- `TopCat.singularHomologyUliftIso` is natural in the space `X`. -/
@[reassoc]
theorem singularHomologyUliftIso_hom_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f ≫ (Y.singularHomologyUliftIso R n).hom =
      (X.singularHomologyUliftIso R n).hom ≫
        (ModuleCat.restrictScalars
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) := by
  rw [singularHomologyUliftIso_hom, singularHomologyUliftIso_hom, NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Naturality of the inverse of `TopCat.singularHomologyUliftIso`. -/
@[reassoc]
theorem singularHomologyUliftIso_inv_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) ≫
      (Y.singularHomologyUliftIso R n).inv =
    (X.singularHomologyUliftIso R n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftIso_hom_naturality R f n).symm

/-- Singular homology with coefficients in `ModuleCat.of R (ULift.{u} R)` vanishes if and only if
singular homology over the lifted ring `ULift.{u} R` vanishes. -/
theorem isZero_singularHomology_ulift_iff (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj X) := by
  rw [Iso.isZero_iff (X.singularHomologyUliftIso R n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  -- Restriction of scalars leaves the underlying carrier unchanged.
  rfl

/-- **Singular homology with coefficients in an `R`-module `M` agrees with singular homology over
the lifted ring `ULift.{u} R` with coefficients in `M` viewed as a `ULift.{u} R`-module**: the
former is isomorphic in `ModuleCat.{w} R` to the restriction of scalars of the latter along
`ULift.up : R →+* ULift.{u} R`. -/
def singularHomologyUliftModuleIso (R : Type v) [Ring R] (M : ModuleCat.{w} R) (X : TopCat.{w})
    (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).obj X ≅
      (ModuleCat.restrictScalars.{w}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
        (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) M)).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{w} R) n).mapIso
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{w}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
        (ModuleCat.of (ULift.{u} R) M) n).app X).symm

/-- Explicit formula for the forward morphism of `TopCat.singularHomologyUliftModuleIso`. -/
theorem singularHomologyUliftModuleIso_hom (R : Type v) [Ring R] (M : ModuleCat.{w} R)
    (X : TopCat.{w}) (n : ℕ) :
    (X.singularHomologyUliftModuleIso.{u} R M n).hom =
      ((singularHomologyFunctor (ModuleCat.{w} R) n).map
          (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{w}
            ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
            (ModuleCat.of (ULift.{u} R) M) n).inv.app X :=
  (rfl)

/-- `TopCat.singularHomologyUliftModuleIso` is natural in the space `X`. -/
@[reassoc]
theorem singularHomologyUliftModuleIso_hom_naturality (R : Type v) [Ring R] (M : ModuleCat.{w} R)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map f ≫
        (Y.singularHomologyUliftModuleIso.{u} R M n).hom =
      (X.singularHomologyUliftModuleIso.{u} R M n).hom ≫
        (ModuleCat.restrictScalars.{w}
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).obj
            (ModuleCat.of (ULift.{u} R) M)).map f) := by
  rw [singularHomologyUliftModuleIso_hom, singularHomologyUliftModuleIso_hom,
    NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Naturality of the inverse of `TopCat.singularHomologyUliftModuleIso`. -/
@[reassoc]
theorem singularHomologyUliftModuleIso_inv_naturality (R : Type v) [Ring R] (M : ModuleCat.{w} R)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    (ModuleCat.restrictScalars.{w}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) M)).map f) ≫
      (Y.singularHomologyUliftModuleIso.{u} R M n).inv =
    (X.singularHomologyUliftModuleIso.{u} R M n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftModuleIso_hom_naturality.{u} R M f n).symm

private theorem singularChainComplexFunctorObjCompMapIso_inv_naturality_coeff
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : TopCat.{w}) :
    ((singularChainComplexFunctor D).map (F.map φ)).app X ≫
        (Functor.singularChainComplexFunctorObjCompMapIso F R₂).inv.app X =
      (Functor.singularChainComplexFunctorObjCompMapIso F R₁).inv.app X ≫
        (F.mapHomologicalComplex (.down ℕ)).map
          (((singularChainComplexFunctor C).map φ).app X) := by
  rw [Functor.singularChainComplexFunctorObjCompMapIso_inv_app,
    Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
  change ((SSet.chainComplexFunctor D).map (F.map φ)).app (TopCat.toSSet.obj X) ≫
      ((SSet.chainComplexFunctorObjCompMapIso F R₂).app (TopCat.toSSet.obj X)).inv =
    ((SSet.chainComplexFunctorObjCompMapIso F R₁).app (TopCat.toSSet.obj X)).inv ≫
      (F.mapHomologicalComplex (.down ℕ)).map
        (((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj X))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  ext n
  refine (isColimitOfPreserves F ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R₁ n)).hom_ext
    fun ⟨x⟩ ↦ ?_
  dsimp [SSet.chainComplexXCofan]
  have hL : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj X)).f n =
      φ ≫ (TopCat.toSSet.obj X).ιChainComplex x := by
    dsimp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    simp
  have hR : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (((SSet.chainComplexFunctor D).map (F.map φ)).app (TopCat.toSSet.obj X)).f n =
      F.map φ ≫ (TopCat.toSSet.obj X).ιChainComplex x := by
    dsimp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    simp
  rw [← Category.assoc, SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f, hR,
    ← Category.assoc, ← F.map_comp, hL, F.map_comp_assoc,
    SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]

private theorem singularHomologyFunctorObjCompIso_inv_naturality_coeff
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    [CategoryWithHomology C] [CategoryWithHomology D]
    (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
    [F.PreservesHomology] {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : TopCat.{w}) (n : ℕ) :
    ((singularHomologyFunctor D n).map (F.map φ)).app X ≫
        (Functor.singularHomologyFunctorObjCompIso F R₂ n).inv.app X =
      (Functor.singularHomologyFunctorObjCompIso F R₁ n).inv.app X ≫
        F.map (((singularHomologyFunctor C n).map φ).app X) := by
  rw [Functor.singularHomologyFunctorObjCompIso_inv_app,
    Functor.singularHomologyFunctorObjCompIso_inv_app]
  have hchain : HomologicalComplex.homologyMap
        (((singularChainComplexFunctor D).map (F.map φ)).app X) n ≫
      HomologicalComplex.homologyMap
        ((Functor.singularChainComplexFunctorObjCompMapIso F R₂).inv.app X) n =
      HomologicalComplex.homologyMap
        ((Functor.singularChainComplexFunctorObjCompMapIso F R₁).inv.app X) n ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
          (((singularChainComplexFunctor C).map φ).app X)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (singularChainComplexFunctorObjCompMapIso_inv_naturality_coeff F φ X)
  have hnat := (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.naturality
    (((singularChainComplexFunctor C).map φ).app X)
  dsimp [HomologicalComplex.homologyFunctor] at hnat
  change HomologicalComplex.homologyMap
        (((singularChainComplexFunctor D).map (F.map φ)).app X) n ≫
      HomologicalComplex.homologyMap
        ((Functor.singularChainComplexFunctorObjCompMapIso F R₂).inv.app X) n ≫
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app _ =
    (HomologicalComplex.homologyMap
        ((Functor.singularChainComplexFunctorObjCompMapIso F R₁).inv.app X) n ≫
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app _) ≫
      F.map (HomologicalComplex.homologyMap
        (((singularChainComplexFunctor C).map φ).app X) n)
  rw [← Category.assoc, hchain, Category.assoc, hnat, Category.assoc]

/-- `TopCat.singularHomologyUliftModuleIso` is natural in the coefficient module `M`, viewing a
morphism `φ : M ⟶ N` over `R` as a morphism over `ULift.{u} R` by restriction of scalars along
`ULift.down`. -/
@[reassoc]
theorem singularHomologyUliftModuleIso_hom_naturality_coeff (R : Type v) [Ring R]
    {M N : ModuleCat.{w} R} (φ : M ⟶ N) (X : TopCat.{w}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app X ≫
        (X.singularHomologyUliftModuleIso.{u} R N n).hom =
      (X.singularHomologyUliftModuleIso.{u} R M n).hom ≫
        (ModuleCat.restrictScalars.{w}
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).map
            (ModuleCat.ofHom (X := ModuleCat.of (ULift.{u} R) M)
              (Y := ModuleCat.of (ULift.{u} R) N)
              (φ.hom.restrictScalars (ULift.{u} R)))).app X) := by
  let F := ModuleCat.restrictScalars.{w}
    ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)
  let φ' : ModuleCat.of (ULift.{u} R) M ⟶ ModuleCat.of (ULift.{u} R) N :=
    ModuleCat.ofHom (φ.hom.restrictScalars (ULift.{u} R))
  have hφ : φ ≫ (ModuleCat.restrictScalarsUliftIso.{u} (R := R) N).inv =
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).inv ≫ F.map φ' := by
    ext x
    change (ModuleCat.restrictScalarsUliftIso.{u} (R := R) N).inv (φ x) =
      (F.map φ') ((ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).inv x)
    rw [ModuleCat.restrictScalarsUliftIso_inv_apply, ModuleCat.restrictScalarsUliftIso_inv_apply]
    rfl
  rw [singularHomologyUliftModuleIso_hom, singularHomologyUliftModuleIso_hom,
    ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, hφ, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]
  exact congrArg _ (singularHomologyFunctorObjCompIso_inv_naturality_coeff F φ' X n)

/-- Naturality of the inverse of `TopCat.singularHomologyUliftModuleIso` in the coefficient
module `M`. -/
@[reassoc]
theorem singularHomologyUliftModuleIso_inv_naturality_coeff (R : Type v) [Ring R]
    {M N : ModuleCat.{w} R} (φ : M ⟶ N) (X : TopCat.{w}) (n : ℕ) :
    (ModuleCat.restrictScalars.{w}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).map
          (ModuleCat.ofHom (X := ModuleCat.of (ULift.{u} R) M)
            (Y := ModuleCat.of (ULift.{u} R) N)
            (φ.hom.restrictScalars (ULift.{u} R)))).app X) ≫
      (X.singularHomologyUliftModuleIso.{u} R N n).inv =
    (X.singularHomologyUliftModuleIso.{u} R M n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app X := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftModuleIso_hom_naturality_coeff.{u} R φ X n).symm

/-- Singular homology with coefficients in an `R`-module `M` vanishes if and only if singular
homology over the lifted ring `ULift.{u} R` with coefficients in `M` viewed as a
`ULift.{u} R`-module vanishes. -/
theorem isZero_singularHomology_uliftModule_iff (R : Type v) [Ring R] (M : ModuleCat.{w} R)
    (X : TopCat.{w}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{w} (ULift.{u} R)) n).obj
        (ModuleCat.of (ULift.{u} R) M)).obj X) := by
  rw [Iso.isZero_iff (X.singularHomologyUliftModuleIso.{u} R M n),
    ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  -- Restriction of scalars leaves the underlying carrier unchanged.
  rfl

/-- **Additive equivalence between `R`-module homology with `ULift.{u} R` coefficients and
singular chain homology over `ULift.{u} R`**, obtained by passing to underlying abelian groups in
`TopCat.singularHomologyUliftIso`. -/
def singularHomologyUliftAddEquiv (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ≃+
      (((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :=
  -- Restriction of scalars preserves the underlying `AddCommGroup` definitionally, and
  -- `singularHomologyFunctor` applied to `ModuleCat.of k k` is the homology of `singularChains k`.
  (X.singularHomologyUliftIso R n).toLinearEquiv.toAddEquiv

/-- Evaluating `TopCat.singularHomologyUliftAddEquiv` applies the forward morphism of
`TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftAddEquiv_apply (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n c = (X.singularHomologyUliftIso R n).hom c :=
  (rfl)

/-- Evaluating the inverse of `TopCat.singularHomologyUliftAddEquiv` applies the inverse morphism
of `TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftAddEquiv_symm_apply (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm c = (X.singularHomologyUliftIso R n).inv c :=
  (rfl)

/-- `TopCat.singularHomologyUliftAddEquiv` intertwines the `R`-action with the lifted
`ULift.{u} R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_smul (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (r : R)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n (r • c) =
      (ULift.up r : ULift.{u} R) • X.singularHomologyUliftAddEquiv R n c :=
  (X.singularHomologyUliftIso R n).hom.hom.map_smul r c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` intertwines the `ULift.{u} R`-action with
the `R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_symm_smul (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (r : R) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm ((ULift.up r : ULift.{u} R) • c) =
      r • (X.singularHomologyUliftAddEquiv R n).symm c :=
  (X.singularHomologyUliftIso R n).inv.hom.map_smul r c

/-- `TopCat.singularHomologyUliftAddEquiv` is natural in `X`. -/
theorem singularHomologyUliftAddEquiv_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    Y.singularHomologyUliftAddEquiv R n
        ((((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
          (ModuleCat.of R (ULift.{u} R))).map f).hom c) =
      HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n
        (X.singularHomologyUliftAddEquiv R n c) :=
  ConcreteCategory.congr_hom (singularHomologyUliftIso_hom_naturality R f n) c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` is natural in `X`. -/
theorem singularHomologyUliftAddEquiv_symm_naturality (R : Type v) [Ring R]
    {X Y : TopCat.{max v u}} (f : X ⟶ Y) (n : ℕ)
    (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (Y.singularHomologyUliftAddEquiv R n).symm
        (HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n c) =
      (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f).hom
          ((X.singularHomologyUliftAddEquiv R n).symm c) :=
  ConcreteCategory.congr_hom (singularHomologyUliftIso_inv_naturality R f n) c

end TopCat

end
