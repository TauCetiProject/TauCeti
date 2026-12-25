/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Base change of the subgroup scheme preserving a constant multiplication

For a morphism of commutative rings `R → K` and structure matrices `C` over `R` and `C'` over `K`
with `(C k).map (algebraMap R K) = C' k` for all `k`, the general-linear base-change isomorphism
`K ⊗[R] O(GLₙ, R) ≅ O(GLₙ, K)` carries the scalar-extended relations of `C` to the relations of
`C'`. Hence the scalar extension of the coordinate Hopf algebra of the subgroup scheme preserving
the multiplication `C` is that of the subgroup scheme preserving `C'`, compatibly with the quotient
maps from `O(GLₙ)`.

## Main declarations

* `TauCeti.ConstantMultiplication.image_relationSet_baseChange`: transport of the relation set.
* `TauCeti.ConstantMultiplication.map_baseChangeHopfIdeal_definingHopfIdeal`: transport of the
  defining Hopf ideal.
* `TauCeti.ConstantMultiplication.coordinateHopfAlgebraBaseChangeIso`: base change of the
  coordinate Hopf algebra of the subgroup scheme preserving `C`.

## References

* J. S. Milne, *Basic Theory of Affine Group Schemes*, Chapter IV, §1.8.

The arrangement follows `TauCeti.ConstantForm`, which treats the relation `X C Xᵀ - C` of a single
constant matrix.
-/

public section

open CategoryTheory Matrix
open scoped TensorProduct

namespace TauCeti.ConstantMultiplication

universe u v

variable {R : Type u} {K : Type max u v} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}
variable {C : Fin n → Matrix (Fin n) (Fin n) R} {C' : Fin n → Matrix (Fin n) (Fin n) K}

/-- The general-linear base-change isomorphism carries each scalar-extended relation of `C` to the
corresponding relation of `C'`, when `C` maps to `C'`. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_relationMatrix
    (hC : ∀ k, (C k).map (algebraMap R K) = C' k) (k i j : Fin n) :
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom
        (1 ⊗ₜ[R] relationMatrix R n C (GeneralLinear.genericMatrix R n) k i j) =
      relationMatrix K n C' (GeneralLinear.genericMatrix K n) k i j := by
  let _ : Algebra R (GeneralLinear.coordinateHopfAlgebra K n) :=
    Algebra.compHom _ (algebraMap R K)
  have _ : IsScalarTower R K (GeneralLinear.coordinateHopfAlgebra K n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hC' (a : Fin n) : (C a).map (algebraMap R (GeneralLinear.coordinateHopfAlgebra K n)) =
      (C' a).map (algebraMap K (GeneralLinear.coordinateHopfAlgebra K n)) := by
    rw [← hC, Matrix.map_map, IsScalarTower.algebraMap_eq R K, RingHom.coe_comp]
  have h := relationMatrix_map R n C
    (((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom.toAlgHom.restrictScalars
      R).comp Algebra.TensorProduct.includeRight) (GeneralLinear.genericMatrix R n) k
  rw [GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_genericMatrix R K n] at h
  have hrel : relationMatrix R n C (GeneralLinear.genericMatrix K n) k =
      relationMatrix K n C' (GeneralLinear.genericMatrix K n) k := by
    simp only [relationMatrix_def, imageStructureMatrix_def, hC']
  have hij := congrFun (congrFun (h.trans hrel) i) j
  rwa [Matrix.map_apply, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom] at hij

/-- The general-linear base-change isomorphism carries the scalar-extended relation set of `C`
onto the relation set of `C'`, when `C` maps to `C'`. -/
theorem image_relationSet_baseChange (hC : ∀ k, (C k).map (algebraMap R K) = C' k) :
    (fun x : GeneralLinear.coordinateHopfAlgebra R n ↦
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (1 ⊗ₜ[R] x)) ''
        relationSet R n C =
      relationSet K n C' := by
  ext x
  simp only [Set.mem_image, mem_relationSet_iff]
  constructor
  · rintro ⟨_, ⟨k, i, j, rfl⟩, rfl⟩
    exact ⟨k, i, j, (coordinateHopfAlgebraBaseChangeIso_hom_relationMatrix hC k i j).symm⟩
  · rintro ⟨k, i, j, rfl⟩
    exact ⟨_, ⟨k, i, j, rfl⟩, coordinateHopfAlgebraBaseChangeIso_hom_relationMatrix hC k i j⟩

/-- The general-linear base-change isomorphism carries the base-changed defining Hopf ideal of
`C` onto the defining Hopf ideal of `C'`, when `C` maps to `C'`. -/
theorem map_baseChangeHopfIdeal_definingHopfIdeal
    (hC : ∀ k, (C k).map (algebraMap R K) = C' k) :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal R n C)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom =
      definingHopfIdeal K n C' :=
  CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (definingHopfIdeal R n C) (definingHopfIdeal K n C')
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (definingHopfIdeal_toIdeal R n C) (definingHopfIdeal_toIdeal K n C')
    (image_relationSet_baseChange hC)

/-- **Base change of the subgroup scheme preserving a constant multiplication.** If `C` maps to
`C'` over `K`, scalar extension of the coordinate Hopf algebra of the subgroup scheme preserving
`C` is that of the subgroup scheme preserving `C'`. -/
noncomputable def coordinateHopfAlgebraBaseChangeIso
    (hC : ∀ k, (C k).map (algebraMap R K) = C' k) :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C) ≅
      coordinateHopfAlgebra K n C' :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (definingHopfIdeal R n C) (definingHopfIdeal K n C')
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_definingHopfIdeal hC)

/-- The base-change isomorphism is compatible with the quotient maps from `O(GLₙ)`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom
    (hC : ∀ k, (C k).map (algebraMap R K) = C' k) :
    CommHopfAlgCat.baseChangeMap (K := K) (coordinateMap R n C) ≫
        (coordinateHopfAlgebraBaseChangeIso hC).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom ≫ coordinateMap K n C' := by
  rw [coordinateMap_def, coordinateMap_def, coordinateHopfAlgebraBaseChangeIso]
  exact CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _ _

end TauCeti.ConstantMultiplication
