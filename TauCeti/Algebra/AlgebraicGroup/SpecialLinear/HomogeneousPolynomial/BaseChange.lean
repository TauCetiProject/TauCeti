/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.HomogeneousPolynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Representation.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.BaseChange

/-!
# Extension of scalars for the representations of `SLₙ` on homogeneous polynomials

Let `A` be an algebra over a commutative ring `R`. The extension of scalars
`TauCeti.SpecialLinear.extendScalars` from representations of `SLₙ` over `R` to representations of
`SLₙ` over `A` carries the representation on homogeneous polynomials of degree `d` in the matrix
entries to the representation of the same kind over `A`. This follows from the same statement for
`GLₙ` by restriction. No flatness of `A` is needed.

## Main definitions

* `TauCeti.SpecialLinear.homogeneousComoduleBaseChangeIso`: the value of `extendScalars` on
  `TauCeti.SpecialLinear.homogeneousComodule R n d`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.7 and §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- Extension of scalars carries the representation of `SLₙ` over `R` on homogeneous polynomials of
degree `d` in the matrix entries to the one over `A`. -/
noncomputable def homogeneousComoduleBaseChangeIso (d : ℕ) :
    (extendScalars R A n).obj (homogeneousComodule R n d) ≅ homogeneousComodule A n d :=
  (extendScalars R A n).mapIso (restrictTwistedPolynomialComoduleIso R n d 0).symm ≪≫
    ((GeneralLinear.extendScalarsRestrictSpecialLinearIso R A n).app _).symm ≪≫
      (GeneralLinear.restrictSpecialLinear A n).mapIso
        (GeneralLinear.twistedPolynomialComoduleBaseChangeIso R A n d 0) ≪≫
          restrictTwistedPolynomialComoduleIso A n d 0

-- The next two lemmas are `simp↓` because `simp` would otherwise first rewrite the carriers of the
-- two comodules in their left-hand sides (`FGComoduleCat.corestrict_obj_coe`).

/-- On elements, `homogeneousComoduleBaseChangeIso` is the comparison of homogeneous polynomials
`MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv`. -/
@[simp↓]
theorem homogeneousComoduleBaseChangeIso_hom_apply (d : ℕ)
    (z : A ⊗[R] (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (homogeneousComoduleBaseChangeIso R A n d).hom z =
      MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d z := by
  have h : (restrictTwistedPolynomialComoduleIso R n d 0).symm.hom.hom.toLinearMap =
      LinearMap.id := LinearMap.ext fun p ↦ (FGComoduleCat.hom_toLinearMap_apply _ p).trans
        (restrictTwistedPolynomialComoduleIso_inv_apply R n d 0 p)
  -- By `ConcreteCategory.comp_apply`, `FGComoduleCat.corestrict_map_apply` and
  -- `FGComoduleCat.hom_toLinearMap_apply`, which hold by definition, the left side is the composite
  -- of the four maps applied to `z`. All of them but the third are the identity.
  refine (restrictTwistedPolynomialComoduleIso_hom_apply A n d 0 _).trans <|
    (GeneralLinear.twistedPolynomialComoduleBaseChangeIso_hom_apply R A n d 0 _).trans <|
      congrArg _ <| (LinearMap.congr_fun
        (GeneralLinear.extendScalarsRestrictSpecialLinearIso_inv_app_toLinearMap R A n
          (GeneralLinear.twistedPolynomialComodule R n d 0)) _).trans ?_
  exact (LinearMap.congr_fun (FGComoduleCat.baseChange_map_toLinearMap R _ A
    (restrictTwistedPolynomialComoduleIso R n d 0).symm.hom) z).trans <|
      LinearMap.congr_fun ((congrArg (LinearMap.baseChange A) h).trans (LinearMap.baseChange_id
        (R := R) (A := A) (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule))) z

/-- On elements, the inverse of `homogeneousComoduleBaseChangeIso` is the inverse of
`MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv`. -/
@[simp↓]
theorem homogeneousComoduleBaseChangeIso_inv_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra A (Fin n) d).toSubmodule) :
    (homogeneousComoduleBaseChangeIso R A n d).inv p =
      (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d).symm p :=
  EquivLike.injective (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d) <|
    (homogeneousComoduleBaseChangeIso_hom_apply R A n d _).symm.trans <|
      (ConcreteCategory.congr_hom (homogeneousComoduleBaseChangeIso R A n d).inv_hom_id p).trans <|
        (ConcreteCategory.id_apply (X := homogeneousComodule A n d) p).trans
          ((MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d).apply_symm_apply
            p).symm

end TauCeti.SpecialLinear
