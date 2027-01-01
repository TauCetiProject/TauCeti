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
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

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

## Main results

* `TauCeti.SpecialLinear.lTensor_coalgHomDesc_homogeneousCoalgHom_injective`: the restrictions to
  `SLₙ` of homogeneous polynomials with degrees pairwise distinct modulo `n` jointly inject into the
  coordinate ring of `SLₙ` over `R` also after the tensor product with `A`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.7 and §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v

section Coordinate

variable (R : Type u) (A : Type max u v) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- The identification of `A ⊗ O` with the coordinate ring of `SLₙ` over `A` carries the restriction
`a ⊗ p` of a homogeneous polynomial `p` over `R` to the restriction of `a • p`. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_tmul_homogeneousCoalgHom (d : ℕ) (a : A)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (coordinateHopfAlgebraBaseChangeIso R A n).hom.hom (a ⊗ₜ[R] homogeneousCoalgHom R n d p) =
      homogeneousCoalgHom A n d
        (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d (a ⊗ₜ[R] p)) := by
  rw [← coordinateMap_comp_twistedPolynomialCoalgHom R n d 0,
    ← coordinateMap_comp_twistedPolynomialCoalgHom A n d 0, CoalgHom.comp_apply,
    CoalgHom.comp_apply, BialgHom.toCoalgHom_apply, BialgHom.toCoalgHom_apply,
    coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap,
    GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_eq_bialgEquiv,
    GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_twistedPolynomialCoalgHom]

variable {n} in
/-- For degrees `d i` which are pairwise distinct modulo `n`, the joint restriction to `SLₙ` of the
homogeneous polynomials over `R` of degrees `d i` stays injective after the tensor product with
every `R`-algebra `A`, because it becomes the same map over `A`. -/
theorem lTensor_coalgHomDesc_homogeneousCoalgHom_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : Function.Injective fun i ↦ (d i : ZMod n)) :
    Function.Injective
      ((Pi.coalgHomDesc fun i ↦ homogeneousCoalgHom R n (d i)).toLinearMap.lTensor A) := by
  have h := coalgHomDesc_homogeneousCoalgHom_injective A hd
  rw [← CoalgHom.coe_toLinearMap, Pi.coalgHomDesc_toLinearMap] at h
  rw [Pi.coalgHomDesc_toLinearMap]
  exact LinearMap.lTensor_lsum_injective _ _
    (fun i ↦ (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) (d i) : _ →+ _))
    (fun i ↦ (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) (d i)).injective)
    ((coordinateHopfAlgebraBaseChangeIso R A n).hom.hom : _ →+ _)
    (fun i ↦ coordinateHopfAlgebraBaseChangeIso_hom_tmul_homogeneousCoalgHom R A n (d i)) h

end Coordinate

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
