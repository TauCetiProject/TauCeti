/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

/-!
# Base change of the special linear group

For a morphism of commutative rings `R → K`, scalar extension of the coordinate Hopf algebra
of `SLₙ` is canonically the coordinate Hopf algebra constructed directly over `K`.

The proof starts from the corresponding base-change isomorphism for `GLₙ`. It sends the
base-changed generic determinant to the generic determinant over `K`, and therefore carries the
base change of the determinant-one Hopf ideal onto the determinant-one Hopf ideal over `K`.
The result then follows from the general theorem that a Hopf-ideal quotient commutes with base
change.

## Main declarations

* `TauCeti.SpecialLinear.map_baseChangeHopfIdeal_definingHopfIdeal`: base change of the
  determinant-one Hopf ideal.
* `TauCeti.SpecialLinear.coordinateHopfAlgebraBaseChangeIso`: base change of the coordinate Hopf
  algebra of `SLₙ`.
* `TauCeti.SpecialLinear.coordinateMap_comp_coordinateHopfAlgebraBaseChangeBialgEquiv`: it is
  compatible with the restriction of functions from `GLₙ`, as an identity of coalgebra maps.
* `TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebraBaseChangeIso`: the finite-type form of
  the same isomorphism.
* `TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebraBaseChangeIso_hom`: its underlying
  commutative-Hopf-algebra morphism.
* `TauCeti.SpecialLinear.baseChangeHom`: the base change of a morphism from an affine group to
  `SLₙ`.

## References

* J. S. Milne, *Basic Theory of Affine Group Schemes*, Chapter IV, §1.8.
* The Stacks Project, Tags [01JO](https://stacks.math.columbia.edu/tag/01JO) and
  [022W](https://stacks.math.columbia.edu/tag/022W).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

variable (R : Type u) (K : Type max u v) [CommRing R] [CommRing K] [Algebra R K]
variable (n : ℕ)

namespace SpecialLinear

/-- The general-linear base-change isomorphism carries the base-changed determinant-one Hopf
ideal onto the determinant-one Hopf ideal over the new base. -/
theorem map_baseChangeHopfIdeal_definingHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal R n)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom =
      definingHopfIdeal K n := by
  have hdet :
      ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom :
          CommHopfAlgCat.baseChange (K := K)
              (GeneralLinear.coordinateHopfAlgebra R n) →+*
            GeneralLinear.coordinateHopfAlgebra K n)
          (1 ⊗ₜ[R]
            (GeneralLinear.determinantGroupLike R n :
              GeneralLinear.coordinateHopfAlgebra R n)) =
        (GeneralLinear.determinantGroupLike K n :
          GeneralLinear.coordinateHopfAlgebra K n) :=
    GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_determinantGroupLike R K n
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (definingHopfIdeal R n) (definingHopfIdeal K n)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (definingHopfIdeal_toIdeal R n) (definingHopfIdeal_toIdeal K n) ?_
  simp only [Set.image_singleton, TensorProduct.tmul_sub, map_sub,
    ← Algebra.TensorProduct.one_def, map_one]
  congr 1
  exact congrArg (fun x => x - 1) hdet

/-- Base change of the special-linear coordinate Hopf algebra is canonically the
special-linear coordinate Hopf algebra over the new base. -/
noncomputable def coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n) ≅
      coordinateHopfAlgebra K n :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq
    (definingHopfIdeal R n) (definingHopfIdeal K n)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_definingHopfIdeal R K n)

/-- The special-linear base-change isomorphism is compatible with the quotient coordinate
morphisms from the corresponding general-linear coordinate Hopf algebras. -/
@[simp]
theorem baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (coordinateMap R n) ≫
        (coordinateHopfAlgebraBaseChangeIso R K n).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom ≫ coordinateMap K n := by
  exact CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom
    (definingHopfIdeal R n) (definingHopfIdeal K n)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_definingHopfIdeal R K n)

/-- Restriction of functions from `GLₙ` to `SLₙ` commutes with extension of scalars, as an identity
of coalgebra maps out of `K ⊗ O` for the coordinate ring `O` of `GLₙ` over `R`. -/
theorem coordinateMap_comp_coordinateHopfAlgebraBaseChangeBialgEquiv :
    (coordinateMap K n).hom.toCoalgHom.comp
        (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv R K n).toBialgHom.toCoalgHom =
      (coordinateHopfAlgebraBaseChangeIso R K n).hom.hom.toCoalgHom.comp
        (Coalgebra.TensorProduct.map (CoalgHom.id K K) (coordinateMap R n).hom.toCoalgHom) := by
  have h := congrArg (fun f ↦ f.hom.toCoalgHom)
    (baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom R K n)
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_toCoalgHom, CommHopfAlgCat.hom_baseChangeMap,
    Bialgebra.TensorProduct.map_toCoalgHom] at h
  refine Eq.trans ?_ h.symm
  exact congrArg (coordinateMap K n).hom.toCoalgHom.comp <| CoalgHom.ext fun z ↦
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_eq_bialgEquiv.{u, v} R K n z).symm

/-- On a pure tensor of a restricted general-linear function, the special-linear
base-change isomorphism is the general-linear isomorphism followed by restriction. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap
    (s : K) (x : GeneralLinear.coordinateHopfAlgebra R n) :
    (coordinateHopfAlgebraBaseChangeIso R K n).hom.hom
        (s ⊗ₜ[R] (coordinateMap R n).hom x) =
      (coordinateMap K n).hom
        ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (s ⊗ₜ[R] x)) := by
  have h := congrArg (fun f ↦ f.hom (s ⊗ₜ[R] x))
    (baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom R K n)
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h
  rw [CommHopfAlgCat.baseChangeMap_apply_tmul (K := K)] at h
  exact h

/-- The special-linear base-change isomorphism sends the scalar extension of an entry of the generic
matrix to the corresponding entry over the new base. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix (i j : Fin n) :
    (coordinateHopfAlgebraBaseChangeIso R K n).hom.hom
        (1 ⊗ₜ[R] (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom i j) =
      (GeneralLinear.genericMatrix K n).map (coordinateMap K n).hom i j := by
  rw [Matrix.map_apply, coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap,
    GeneralLinear.genericMatrix_apply,
    GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X, Matrix.map_apply,
    GeneralLinear.genericMatrix_apply]

section BaseChangeHom

variable {R n} {B : Type w} [Semiring B] [Bialgebra R B] (q : coordinateHopfAlgebra R n →ₐc[R] B)

/-- **The base change of a morphism from an affine group to `SLₙ`**, on coordinate rings, with the
base change of `O(SLₙ)` identified with the coordinate ring of `SLₙ` over the new base. -/
noncomputable def baseChangeHom : coordinateHopfAlgebra K n →ₐc[K] K ⊗[R] B :=
  (Bialgebra.TensorProduct.map (BialgHom.id K K) q).comp
    (coordinateHopfAlgebraBaseChangeIso R K n).inv.hom

/-- The base change of a morphism, on the functions coming from the original base. -/
@[simp]
theorem baseChangeHom_coordinateHopfAlgebraBaseChangeIso_hom_tmul (s : K)
    (y : coordinateHopfAlgebra R n) :
    baseChangeHom K q ((coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (s ⊗ₜ[R] y)) =
      s ⊗ₜ[R] q y := by
  rw [baseChangeHom, BialgHom.comp_apply, Iso.hom_inv_id_apply, Bialgebra.TensorProduct.map_tmul,
    BialgHom.id_apply]

-- `simp↓` because `simp` would otherwise first rewrite the entry of the generic matrix in the
-- argument to the class of a coordinate of `GLₙ`.
/-- The base change of a morphism to `SLₙ` takes the coordinate functions of `SLₙ` over the new base
to the scalar extensions of the values on the coordinate functions over the original one. -/
@[simp↓]
theorem baseChangeHom_genericMatrix (i j : Fin n) :
    baseChangeHom K q ((GeneralLinear.genericMatrix K n).map (coordinateMap K n).hom i j) =
      1 ⊗ₜ[R] q ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom i j) := by
  rw [← coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix.{u, v} R K n,
    baseChangeHom_coordinateHopfAlgebraBaseChangeIso_hom_tmul]

/-- The base change of a morphism to `SLₙ` is injective on coordinate rings exactly when the
extension of scalars of the underlying linear map is. -/
theorem baseChangeHom_injective_iff :
    Function.Injective (baseChangeHom K q) ↔
      Function.Injective ((q : coordinateHopfAlgebra R n →ₗ[R] B).lTensor K) := by
  rw [baseChangeHom, BialgHom.coe_comp, BialgHom.coe_tensorProduct_map_id,
    LinearMap.baseChange_eq_lTensor]
  exact Function.Injective.of_comp_iff' _
    (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraBaseChangeIso R K n).inv)

end BaseChangeHom

/-- The finite-type coordinate Hopf algebra of `SLₙ` commutes with base change. -/
noncomputable def finiteTypeCoordinateHopfAlgebraBaseChangeIso :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) (finiteTypeCoordinateHopfAlgebra R n) ≅
      finiteTypeCoordinateHopfAlgebra K n :=
  FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso
    (finiteTypeCoordinateHopfAlgebra_obj R n) (finiteTypeCoordinateHopfAlgebra_obj K n)
    (coordinateHopfAlgebraBaseChangeIso R K n)

/-- The underlying commutative-Hopf-algebra morphism of the finite-type base-change isomorphism
is the coordinate-Hopf-algebra base-change isomorphism, with the object equalities made explicit.
-/
@[simp]
theorem finiteTypeCoordinateHopfAlgebraBaseChangeIso_hom :
    (finiteTypeCoordinateHopfAlgebraBaseChangeIso R K n).hom.hom =
      (eqToIso (congrArg (CommHopfAlgCat.baseChange (K := K))
          (finiteTypeCoordinateHopfAlgebra_obj R n)) ≪≫
        coordinateHopfAlgebraBaseChangeIso R K n ≪≫
        eqToIso (finiteTypeCoordinateHopfAlgebra_obj K n).symm).hom := by
  exact FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso_hom
    (finiteTypeCoordinateHopfAlgebra_obj R n) (finiteTypeCoordinateHopfAlgebra_obj K n)
    (coordinateHopfAlgebraBaseChangeIso R K n)

end SpecialLinear

end TauCeti
