/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.BaseChange

/-!
# Extension of scalars for the polynomial representations of `GLₙ`

Let `A` be an algebra over a commutative ring `R`. This file shows that the extension of scalars
`TauCeti.GeneralLinear.extendScalars` from representations of `GLₙ` over `R` to representations of
`GLₙ` over `A` carries the representation on homogeneous polynomials of degree `d` in the matrix
entries, twisted by `det ^ m`, to the representation of the same kind over `A`. No flatness of `A`
is needed.

## Main definitions

* `TauCeti.GeneralLinear.twistedPolynomialComoduleBaseChangeIso`: the value of `extendScalars` on
  `TauCeti.GeneralLinear.twistedPolynomialComodule R n d m`.

## Main results

* `TauCeti.GeneralLinear.lTensor_coalgHomDesc_twistedPolynomialCoalgHom_injective`: polynomials of
  degrees at most `N`, multiplied by `det ^ m`, inject into the coordinate ring of `GLₙ` over `R`
  also after the tensor product with `A`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.7 and §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

section Coordinate

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- The identification of `A ⊗ O` with the coordinate ring of `GLₙ` over `A` carries
`a ⊗ (p · det ^ m)` to `a • p · det ^ m`, for a homogeneous polynomial `p` over `R`. -/
theorem coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_twistedPolynomialCoalgHom (d : ℕ) (m : ℤ)
    (a : A) (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    coordinateHopfAlgebraBaseChangeBialgEquiv R A n (a ⊗ₜ[R] twistedPolynomialCoalgHom R n d m p) =
      twistedPolynomialCoalgHom A n d m
        (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d (a ⊗ₜ[R] p)) := by
  obtain ⟨q, hq⟩ := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).surjective p
  have h (x y : coordinateHopfAlgebra R n) : a ⊗ₜ[R] (x * y) = (a ⊗ₜ[R] x) * ((1 : A) ⊗ₜ[R] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [twistedPolynomialCoalgHom_apply, twistedPolynomialCoalgHom_apply,
    MatrixMonoid.coe_homogeneousSubcoalgebraBaseChangeEquiv_tmul, ← hq, h, map_mul,
    coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_determinantGroupLike_zpow,
    polynomialCoordinateBialgHom_apply,
    coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_coordinateRingMap]
  simp

/-- For a fixed power of the determinant, the joint inclusion of the homogeneous polynomials over
`R` of degrees at most `N` in the coordinate ring of `GLₙ` stays injective after the tensor product
with every `R`-algebra `A`, because it becomes the same map over `A`. -/
theorem lTensor_coalgHomDesc_twistedPolynomialCoalgHom_injective (N : ℕ) (m : ℤ) :
    Function.Injective ((Pi.coalgHomDesc fun d : Fin (N + 1) ↦
      twistedPolynomialCoalgHom R n d m).toLinearMap.lTensor A) := by
  let ε := TensorProduct.piRight R A A (fun d : Fin (N + 1) ↦
      (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) (d : ℕ)).toSubmodule) ≪≫ₗ
    LinearEquiv.piCongrRight fun d : Fin (N + 1) ↦
      (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d).toLinearEquiv
  refine .of_comp (f := coordinateHopfAlgebraBaseChangeBialgEquiv R A n) ?_
  convert (coalgHomDesc_twistedPolynomialCoalgHom_injective A n N m).comp ε.injective using 1
  ext z
  dsimp only [Function.comp_apply]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a p =>
    simpa [ε, TensorProduct.tmul_sum, -twistedPolynomialCoalgHom_apply] using
      Finset.sum_congr rfl fun (d : Fin (N + 1)) _ ↦
        coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_twistedPolynomialCoalgHom R A n d m a (p d)

end Coordinate

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- The comparison of homogeneous polynomials over `A` with the scalar extension of those over `R`
respects the coactions of the coordinate ring of `GLₙ` over `A`. -/
private theorem homogeneousSubcoalgebraBaseChangeEquiv_coact (d : ℕ) (m : ℤ) :
    letI := Comodule.Corestrict
      (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)
      (twistedPolynomialCoalgHom R n d m)
    let φ := MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d
    TensorProduct.map φ.toLinearEquiv.toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map LinearMap.id
          (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom.toLinearMap ∘ₗ
            (Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n)
              (M := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) A).coact =
      (TensorProduct.map LinearMap.id (twistedPolynomialCoalgHom A n d m).toLinearMap ∘ₗ
        Coalgebra.comul) ∘ₗ φ.toLinearEquiv.toLinearMap := by
  let D := (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule
  let f := twistedPolynomialCoalgHom R n d m
  let e := (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom.toCoalgHom
  let g := Coalgebra.TensorProduct.map (CoalgHom.id A A) f
  let := Comodule.Corestrict (M := D) f
  intro φ
  have hg : e.toLinearMap ∘ₗ g.toLinearMap =
      (twistedPolynomialCoalgHom A n d m).toLinearMap ∘ₗ φ.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a p =>
      simpa [e, g, f, φ, -twistedPolynomialCoalgHom_apply] using
        coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_twistedPolynomialCoalgHom R A n d m a p
  have h : (Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := D) A).coact =
      TensorProduct.map LinearMap.id g.toLinearMap ∘ₗ Coalgebra.comul := by
    rw [Comodule.baseChange_corestrict (M := D) A f, Comodule.baseChange_self,
      Comodule.corestrict_coact, Comodule.corestrictCoact, Comodule.instSelf_coact]
  have hφ : TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap ∘ₗ
      Coalgebra.comul = Coalgebra.comul ∘ₗ φ.toLinearEquiv.toLinearMap :=
    φ.toCoalgHom.map_comp_comul
  calc
    _ = TensorProduct.map φ.toLinearEquiv.toLinearMap (e.toLinearMap ∘ₗ g.toLinearMap) ∘ₗ
          Coalgebra.comul := by
      rw [h]
      simp only [e, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id]
    _ = _ := by
      rw [hg, LinearMap.comp_assoc, ← hφ, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
        LinearMap.id_comp]

/-- Extension of scalars carries the representation of `GLₙ` over `R` on homogeneous polynomials of
degree `d` in the matrix entries, twisted by `det ^ m`, to the one over `A`. -/
noncomputable def twistedPolynomialComoduleBaseChangeIso (d : ℕ) (m : ℤ) :
    (extendScalars R A n).obj (twistedPolynomialComodule R n d m) ≅
      twistedPolynomialComodule A n d m :=
  FGComoduleCat.isoOfLinearEquiv
    (M := (extendScalars R A n).obj (twistedPolynomialComodule R n d m))
    (N := twistedPolynomialComodule A n d m)
    (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d).toLinearEquiv <|
      -- By definition, `baseChange` and `corestrict` have the underlying modules and coactions
      -- which appear in this lemma.
      homogeneousSubcoalgebraBaseChangeEquiv_coact R A n d m

-- The next two lemmas are not `@[simp]`: in their left-hand sides, `simp` rewrites the carriers of
-- the two comodules (`FGComoduleCat.corestrict_obj_coe`).

/-- On elements, `twistedPolynomialComoduleBaseChangeIso` is the comparison of homogeneous
polynomials `MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv`. -/
theorem twistedPolynomialComoduleBaseChangeIso_hom_apply (d : ℕ) (m : ℤ)
    (z : A ⊗[R] (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (twistedPolynomialComoduleBaseChangeIso R A n d m).hom z =
      MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d z :=
  -- As in the definition, the underlying modules are `A ⊗ P_d` and the homogeneous polynomials.
  FGComoduleCat.isoOfLinearEquiv_hom_apply
    (M := (extendScalars R A n).obj (twistedPolynomialComodule R n d m))
    (N := twistedPolynomialComodule A n d m) _ _ z

/-- On elements, the inverse of `twistedPolynomialComoduleBaseChangeIso` is the inverse of
`MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv`. -/
theorem twistedPolynomialComoduleBaseChangeIso_inv_apply (d : ℕ) (m : ℤ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra A (Fin n) d).toSubmodule) :
    (twistedPolynomialComoduleBaseChangeIso R A n d m).inv p =
      (MatrixMonoid.homogeneousSubcoalgebraBaseChangeEquiv R A (Fin n) d).symm p :=
  -- As in the definition, the underlying modules are `A ⊗ P_d` and the homogeneous polynomials.
  FGComoduleCat.isoOfLinearEquiv_inv_apply
    (M := (extendScalars R A n).obj (twistedPolynomialComodule R n d m))
    (N := twistedPolynomialComodule A n d m) _ _ p

end TauCeti.GeneralLinear
