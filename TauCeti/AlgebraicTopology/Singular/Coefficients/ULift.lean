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
is exact and preserves all coproducts, singular homology with coefficients in an `R`-module `M` is
the homology with coefficients in `M` viewed as a `ULift.{u} R`-module, with its scalars restricted
to `R` (`TopCat.singularHomologyUliftModuleIso`), and one homology group vanishes if and only if
the other does (`TopCat.isZero_singularHomology_uliftModule_iff`). For
`M = ModuleCat.of R (ULift.{u} R)`, on underlying abelian groups this furnishes a natural additive
equivalence `TopCat.singularHomologyUliftAddEquiv` with the homology of
`TauCeti.singularChains (ULift.{u} R)` intertwined with `ULift.up : R → ULift.{u} R`.

When `R = ℤ : Type 0`, `max 0 u` is definitionally `u`, so these declarations apply directly to
`X : TopCat.{u}` with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`.

## Main declarations

* `TopCat.singularHomologyUliftModuleIso` and `TopCat.isZero_singularHomology_uliftModule_iff`:
  isomorphism and vanishing equivalence for singular homology with coefficients in an arbitrary
  `R`-module `M`, viewing `M` as a `ULift.{u} R`-module.
* `TopCat.singularHomologyUliftAddEquiv`: the induced natural additive equivalence with the
  homology of `TauCeti.singularChains (ULift.{u} R)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace TopCat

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
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{w}
      ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
    (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).symm n).app X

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
  Functor.singularHomologyFunctorIsoOfIso_hom_app _ _ n X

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
            (ModuleCat.of (ULift.{u} R) M)).map f) :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{w}
      ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
    (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).symm n).hom.naturality f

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
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map f :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{w}
      ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
    (ModuleCat.restrictScalarsUliftIso.{u} (R := R) M).symm n).inv.naturality f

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
    simp only [ModuleCat.of_coe, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    exact (ModuleCat.restrictScalarsUliftIso_inv_apply N (φ.hom x)).trans
      (congrArg φ.hom (ModuleCat.restrictScalarsUliftIso_inv_apply M x)).symm
  rw [singularHomologyUliftModuleIso_hom, singularHomologyUliftModuleIso_hom,
    ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, hφ, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]
  exact congrArg _ (Functor.singularHomologyFunctorObjCompIso_inv_naturality_coeff F φ' X n)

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
`TopCat.singularHomologyUliftModuleIso`. -/
def singularHomologyUliftAddEquiv (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ≃+
      (((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :=
  -- Restriction of scalars preserves the underlying `AddCommGroup` definitionally, and
  -- `singularHomologyFunctor` applied to `ModuleCat.of k k` is the homology of `singularChains k`.
  (X.singularHomologyUliftModuleIso.{u} R (ModuleCat.of R (ULift.{u} R)) n).toLinearEquiv.toAddEquiv

/-- Evaluating `TopCat.singularHomologyUliftAddEquiv` applies the forward morphism of
`TopCat.singularHomologyUliftModuleIso`. -/
theorem singularHomologyUliftAddEquiv_apply (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n c =
      (X.singularHomologyUliftModuleIso.{u} R (ModuleCat.of R (ULift.{u} R)) n).hom c :=
  (rfl)

/-- Evaluating the inverse of `TopCat.singularHomologyUliftAddEquiv` applies the inverse morphism
of `TopCat.singularHomologyUliftModuleIso`. -/
theorem singularHomologyUliftAddEquiv_symm_apply (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm c =
      (X.singularHomologyUliftModuleIso.{u} R (ModuleCat.of R (ULift.{u} R)) n).inv c :=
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
  (X.singularHomologyUliftModuleIso.{u} R (ModuleCat.of R (ULift.{u} R)) n).hom.hom.map_smul r c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` intertwines the `ULift.{u} R`-action with
the `R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_symm_smul (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (r : R) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm ((ULift.up r : ULift.{u} R) • c) =
      r • (X.singularHomologyUliftAddEquiv R n).symm c :=
  (X.singularHomologyUliftModuleIso.{u} R (ModuleCat.of R (ULift.{u} R)) n).inv.hom.map_smul r c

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
  ConcreteCategory.congr_hom
    (singularHomologyUliftModuleIso_hom_naturality.{u} R (ModuleCat.of R (ULift.{u} R)) f n) c

/-- The inverse of `TopCat.singularHomologyUliftAddEquiv` is natural in `X`. -/
theorem singularHomologyUliftAddEquiv_symm_naturality (R : Type v) [Ring R]
    {X Y : TopCat.{max v u}} (f : X ⟶ Y) (n : ℕ)
    (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (Y.singularHomologyUliftAddEquiv R n).symm
        (HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n c) =
      (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f).hom
          ((X.singularHomologyUliftAddEquiv R n).symm c) :=
  ConcreteCategory.congr_hom
    (singularHomologyUliftModuleIso_inv_naturality.{u} R (ModuleCat.of R (ULift.{u} R)) f n) c

end TopCat

end
