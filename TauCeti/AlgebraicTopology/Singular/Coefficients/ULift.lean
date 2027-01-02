/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars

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

In the lowest universe the `ℤ`-module `ULift ℤ`, the coefficients of fundamental classes, is
isomorphic to `ℤ` itself (`TauCeti.uliftIntIso`), so singular homology with either coefficients is
the same, naturally in the space (`TauCeti.uliftIntHomologyIso`). This isomorphism carries the
multiplication `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ` (`ModuleCat.uliftTensorSelfIso`) to the left unitor of
`ℤ`.

## Main declarations

* `TopCat.singularHomologyUliftIso`: `Hₙ(X; ModuleCat.of R (ULift.{u} R))` is isomorphic to the
  restriction of scalars of `Hₙ(X; ModuleCat.of (ULift.{u} R) (ULift.{u} R))`.
* `TopCat.singularHomologyUliftAddEquiv`: the induced natural additive equivalence with the
  homology of `TauCeti.singularChains (ULift.{u} R)`.
* `TopCat.isZero_singularHomology_ulift_iff`: vanishing equivalence between the two models.
* `TopCat.isIso_singularHomologyMap_ulift_iff`: a map induces an isomorphism in one model
  exactly when it does in the other.
* `TauCeti.uliftIntHomologyIso`: singular homology with coefficients in `ULift ℤ` is singular
  homology with coefficients in `ℤ`.
* `TauCeti.tensorHom_uliftIntIso_hom_comp_leftUnitor_hom`: the isomorphism `ULift ℤ ≅ ℤ`
  carries the multiplication of `ULift ℤ` to the multiplication of `ℤ`, and
  `TauCeti.uliftIntIso_inv_comp_uliftTensorSelfIso_inv` carries the diagonal `n ↦ 1 ⊗ n` of
  `ULift ℤ` to the inverse left unitor of `ℤ`.
* `TauCeti.uliftIntHomologyIso_hom_singularHomology₀Section`: reading coefficients `ULift ℤ` as
  `ℤ` sends the weighted class of a point to the weighted class of the point.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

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

/-- A map induces an isomorphism on singular homology with `ULift.{u} R` coefficients over
`R` if and only if it does over the lifted ring `ULift.{u} R`. -/
theorem isIso_singularHomologyMap_ulift_iff (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) :=
  TauCeti.isIso_singularHomologyMap_iff_of_iso_restrictScalars
    (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).symm f n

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

namespace TauCeti

/-! ### Integer coefficients

Fundamental classes have coefficients in the `ℤ`-module `ULift ℤ`. Constructions with coefficients
in a ring `R` regarded as an `R`-module, such as homology twisted by a local system of
`R`-modules, take `R = ℤ` itself; the two coefficient modules give naturally isomorphic singular
homology. -/

/-- The integers and their lift to a universe, as isomorphic `ℤ`-modules. -/
def uliftIntIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ULift.moduleEquiv.toModuleIso

/-- The isomorphism `ULift ℤ ≅ ℤ` forgets the lift. -/
@[simp]
theorem uliftIntIso_hom_apply (x : ULift.{0} ℤ) : uliftIntIso.hom.hom x = x.down :=
  (rfl)

/-- The inverse of the isomorphism `ULift ℤ ≅ ℤ` lifts an integer. -/
@[simp]
theorem uliftIntIso_inv_apply (x : ℤ) : uliftIntIso.inv.hom x = ULift.up x :=
  (rfl)

open MonoidalCategory in
/-- Forgetting the lifts and multiplying is multiplying `ULift ℤ` coefficients and forgetting the
lift. -/
@[reassoc]
theorem tensorHom_uliftIntIso_hom_comp_leftUnitor_hom :
    (uliftIntIso.hom ⊗ₘ uliftIntIso.hom) ≫ (λ_ (ModuleCat.of ℤ ℤ)).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ uliftIntIso.hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ConcreteCategory.comp_apply]
  -- `erw`: the carriers of `of ℤ (ULift ℤ) ⊗ of ℤ (ULift ℤ)` and `𝟙_ (ModuleCat ℤ)` are
  -- `ULift ℤ ⊗[ℤ] ULift ℤ` and `ℤ` only after unfolding the monoidal structure.
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, ModuleCat.uliftTensorSelfIso_hom_tmul,
    uliftIntIso_hom_apply, uliftIntIso_hom_apply, uliftIntIso_hom_apply]
  exact smul_eq_mul _ _

open MonoidalCategory in
/-- The diagonal `n ↦ 1 ⊗ n` of `ULift ℤ`, read on `ℤ` through `ℤ ≅ ULift ℤ`, is the inverse of the
left unitor of `ℤ`. This is `TauCeti.tensorHom_uliftIntIso_hom_comp_leftUnitor_hom` with both
sides inverted. -/
@[reassoc]
theorem uliftIntIso_inv_comp_uliftTensorSelfIso_inv :
    uliftIntIso.inv ≫ (ModuleCat.uliftTensorSelfIso ℤ).inv =
      (λ_ (ModuleCat.of ℤ ℤ)).inv ≫ (uliftIntIso.inv ⊗ₘ uliftIntIso.inv) :=
  (congrArg Iso.inv (Iso.ext (α := tensorIso uliftIntIso uliftIntIso ≪≫ λ_ (ModuleCat.of ℤ ℤ))
    (β := ModuleCat.uliftTensorSelfIso ℤ ≪≫ uliftIntIso)
    tensorHom_uliftIntIso_hom_comp_leftUnitor_hom)).symm

/-- Singular homology with coefficients in `ULift ℤ` is singular homology with coefficients in
`ℤ`, naturally in the space. -/
def uliftIntHomologyIso (X : TopCat.{0}) (k : ℕ) :
    (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≅
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ ℤ) k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso uliftIntIso).app X

/-- The identification of singular homology with coefficients in `ULift ℤ` and in `ℤ` is the map
induced on homology by the coefficient isomorphism `uliftIntIso`. -/
theorem uliftIntHomologyIso_hom (X : TopCat.{0}) (k : ℕ) :
    (uliftIntHomologyIso X k).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uliftIntIso.hom).app X :=
  (rfl)

/-- Changing coefficients from `ULift ℤ` to `ℤ` commutes with the maps induced by continuous
maps. -/
@[reassoc]
theorem homologyMap_comp_uliftIntHomologyIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫
        (uliftIntHomologyIso Y k).hom =
      (uliftIntHomologyIso X k).hom ≫ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uliftIntIso.hom).naturality f

/-- Changing coefficients from `ℤ` back to `ULift ℤ` commutes with the maps induced by continuous
maps. -/
@[reassoc]
theorem uliftIntHomologyIso_inv_comp_homologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    (uliftIntHomologyIso X k).inv ≫
        SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ (ULift.{0} ℤ)) k =
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) k ≫
        (uliftIntHomologyIso Y k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, homologyMap_comp_uliftIntHomologyIso_hom]

/-- The applied form of `TauCeti.uliftIntHomologyIso_inv_comp_homologyMap`:
`f_* (inv x) = inv (f_* x)`. -/
theorem uliftIntHomologyIso_inv_map_apply {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj X) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom ((uliftIntHomologyIso X k).inv.hom x) =
      (uliftIntHomologyIso Y k).inv.hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).map f).hom x) := by
  rw [singularHomologyFunctor_obj_map, singularHomologyFunctor_obj_map]
  exact (ModuleCat.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (uliftIntHomologyIso_inv_comp_homologyMap f k) x).trans (ModuleCat.comp_apply _ _ _))

/-- A continuous map kills a class with coefficients `ULift ℤ` if and only if it kills the
corresponding class with coefficients `ℤ`. -/
theorem homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (k : ℕ) (x : (TopCat.toSSet.obj X).homology (C := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k) :
    (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom x = 0 ↔
      (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) k).hom
        ((uliftIntHomologyIso X k).hom.hom x) = 0 := by
  rw [← (uliftIntHomologyIso Y k).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, homologyMap_comp_uliftIntHomologyIso_hom, ModuleCat.comp_apply]

/-- **Changing coefficients from `ULift ℤ` to `ℤ` keeps the class of a point.** The identification
`H₀(X; ULift ℤ) ≅ H₀(X; ℤ)` sends the class of `z` weighted by `r` to the class of `z` weighted by
the integer `r.down`. -/
@[simp]
theorem uliftIntHomologyIso_hom_singularHomology₀Section (X : TopCat.{0}) (z : X)
    (r : ULift.{0} ℤ) :
    (uliftIntHomologyIso X 0).hom
        (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) z r) =
      singularHomology₀Section (ModuleCat.of ℤ ℤ) z r.down := by
  rw [uliftIntHomologyIso_hom]
  refine (congr(($(singularHomology₀Section_coefficient_naturality uliftIntIso.hom z)).hom
    r)).trans ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, uliftIntIso_hom_apply]

end TauCeti

end
