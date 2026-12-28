/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation

/-!
# Base change of the projective general linear group

For a morphism of commutative rings `R → K`, scalar extension of the coordinate Hopf algebra of
`PGLₙ` is canonically the coordinate Hopf algebra constructed directly over `K`: the structure
constants of the matrix algebra are defined over the base. The identification is compatible with
the conjugation homomorphisms `GLₙ → PGLₙ` and `SLₙ → PGLₙ` over `R` and over `K`.

## Main declarations

* `TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso`: base change of the
  coordinate Hopf algebra of `PGLₙ`.
* `TauCeti.ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp`: compatibility with
  `GLₙ → PGLₙ`.
* `TauCeti.SpecialLinear.baseChangeMap_conjugationMap_comp`: compatibility with `SLₙ → PGLₙ`.

## References

* J. S. Milne, *Basic Theory of Affine Group Schemes*, Chapter IV, §1.8.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable (n : ℕ) (R : Type u) (K : Type max u v) [CommRing R] [CommRing K] [Algebra R K]

/-- The structure matrices of `Mₙ` are compatible with scalar extension. -/
theorem structureMatrix_map (k : Fin (n * n)) :
    (structureMatrix n R k).map (algebraMap R K) = structureMatrix n K k := by
  rw [← toMatrix_mulLeft_matrixUnitBasis, toMatrix_mulLeft_matrixUnitBasis n K K k,
    Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]

/-- **Base change of `PGLₙ`**: scalar extension of the coordinate Hopf algebra of `PGLₙ` is
canonically the coordinate Hopf algebra of `PGLₙ` over the new base. -/
noncomputable def coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra n R) ≅ coordinateHopfAlgebra n K :=
  ConstantMultiplication.coordinateHopfAlgebraBaseChangeIso (structureMatrix_map n R K)

/-- The base-change isomorphism of `PGLₙ` is compatible with the quotient maps from
`O(GL_{n²})`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K)
          (ConstantMultiplication.coordinateMap R (n * n) (structureMatrix n R)) ≫
        (coordinateHopfAlgebraBaseChangeIso n R K).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K (n * n)).hom ≫
        ConstantMultiplication.coordinateMap K (n * n) (structureMatrix n K) :=
  ConstantMultiplication.baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom _

/-- **The conjugation homomorphism `GLₙ → PGLₙ` commutes with base change.** -/
@[reassoc]
theorem baseChangeMap_conjugationMap_comp :
    CommHopfAlgCat.baseChangeMap (K := K) (conjugationMap n R) ≫
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom =
      (coordinateHopfAlgebraBaseChangeIso n R K).hom ≫ conjugationMap n K := by
  let _ : Algebra R (GeneralLinear.coordinateHopfAlgebra K n) :=
    Algebra.compHom _ (algebraMap R K)
  have _ : IsScalarTower R K (GeneralLinear.coordinateHopfAlgebra K n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- It suffices to compare the two maps on `O(GL_{n²})`, on the entries of the generic matrix.
  have := ConcreteCategory.epi_of_surjective _ (CommHopfAlgCat.baseChangeMap_surjective (K := K) _
    (CommHopfAlgCat.mkQuotient_surjective _ (definingHopfIdeal n R)))
  rw [← cancel_epi (CommHopfAlgCat.baseChangeMap (K := K)
    (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal n R)))]
  have hmk := baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom n R K
  rw [ConstantMultiplication.coordinateMap_def, ConstantMultiplication.coordinateMap_def] at hmk
  rw [reassoc_of% hmk]
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinear.coordinateHopfAlgebra_baseChange_algHom_ext R K (n * n)
  intro a c
  rw [← GeneralLinear.genericMatrix_apply]
  let ψ : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] GeneralLinear.coordinateHopfAlgebra K n :=
    ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom.toAlgHom.restrictScalars
      R).comp Algebra.TensorProduct.includeRight
  have hψ : (GeneralLinear.genericMatrix R n).map ψ = GeneralLinear.genericMatrix K n :=
    GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_genericMatrix R K n
  have hψ_apply (x : GeneralLinear.coordinateHopfAlgebra R n) :
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (1 ⊗ₜ[R] x) = ψ x := by
    simp [ψ]
  have hL := congrFun (congrFun (map_genericMatrix_conjugationMap n R) a) c
  have hR := congrFun (congrFun (map_genericMatrix_conjugationMap n K) a) c
  rw [Matrix.map_apply] at hL hR
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, BialgHom.comp_apply] at hL hR ⊢
  rw [CommHopfAlgCat.baseChangeMap_apply_tmul, CommHopfAlgCat.baseChangeMap_apply_tmul, hL,
    GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix.{u, v}, hR,
    hψ_apply, ← Matrix.map_apply (f := ψ), conjugationMatrix_map,
    GeneralLinear.map_inv_genericMatrix, hψ]

end TauCeti.ProjectiveGeneralLinear

/-- **The homomorphism `SLₙ → PGLₙ` commutes with base change.** -/
@[reassoc]
theorem TauCeti.SpecialLinear.baseChangeMap_conjugationMap_comp (n : ℕ) (R : Type u) [CommRing R]
    (K : Type (max u v)) [CommRing K] [Algebra R K] :
    CommHopfAlgCat.baseChangeMap (K := K) (conjugationMap n R) ≫
        (coordinateHopfAlgebraBaseChangeIso R K n).hom =
      (ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso n R K).hom ≫
        conjugationMap n K := by
  rw [conjugationMap_def, conjugationMap_def,
    ← ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp_assoc,
    ← baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom]
  exact (CommHopfAlgCat.baseChangeFunctor (k := R) (K := K)).map_comp_assoc _ _ _
