/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient

/-!
# The adjoint modulus and the unipotent radical

Let `F` be a nonarchimedean local field and `H` an affine group of finite type over `F`. If the
identity component of `H` is reductive, then `|det Ad(h)| = 1` for all `h ∈ H(F)`: some power of `h`
lies in the identity component, where the determinant is one, and a positive real number with a
power equal to one is one. The determinant itself can be a nontrivial root of unity, as for the
orthogonal group `O₂`.

In characteristic zero the quotient of `H` by its unipotent radical `R_u(H)` has reductive identity
component. So the adjoint modulus of every `H` is computed on the unipotent radical:

`|det (Ad h | Lie H)| = |det (Ad h | Lie R_u(H))|`.

## Main results

* `TauCeti.LocalIntegration.adjointModulus_eq_one_of_reductive_identityComponent`: the adjoint
  modulus of a group with reductive identity component is trivial, in every characteristic.
* `TauCeti.LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical`: in
  characteristic zero the adjoint modulus is computed on the unipotent radical.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§1.2, 11.21 and 14.2.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open CategoryTheory
open TauCeti.FiniteTypeCommHopfAlgCat
  (unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical)
open scoped NNReal

universe u

namespace TauCeti.LocalIntegration

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **The adjoint modulus of a group with reductive identity component is trivial**, over a
nonarchimedean local field of any characteristic. The group may be disconnected. -/
theorem adjointModulus_eq_one_of_reductive_identityComponent
    {H : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hH : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent H)) :
    adjointModulus F H F = 1 := by
  ext1 g
  let I := HopfAlgebra.identityComponentHopfIdeal (k := F) (H := H)
  -- A power of `g` is a point `x` of the identity component.
  obtain ⟨n, hn, -, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints H).index_ne_zero g
  obtain ⟨x, hx⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 hg)
  -- The identity component has the same Lie algebra as the group.
  have hb : Function.Bijective
      (derivationComp (B := F) (CommHopfAlgCat.mkQuotient H.obj I).hom) := by
    refine ⟨fun a b h ↦ derivationCompLieHom_injective_of_surjective _
      (CommHopfAlgCat.mkQuotient_surjective _ _)
      (by simpa only [derivationCompLieHom_apply]), fun d ↦ ?_⟩
    obtain ⟨d', hd'⟩ := (I.quotientLieEquiv (B := F)).surjective
      ⟨d, (HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top (k := F) (H := H)).ge trivial⟩
    exact ⟨d', (I.quotientLieHom_apply _).symm.trans
      ((I.quotientLieEquiv_apply_coe _).symm.trans (congrArg Subtype.val hd'))⟩
  have hx₁ : adjointModulus F (FiniteTypeCommHopfAlgCat.identityComponent H) F x = 1 := by
    rw [adjointModulus_apply, hH.det_adjointRepresentation_eq_one, map_one, NNRat.cast_one]
  have h : adjointModulus F H F g ^ n = 1 := by
    rw [← map_pow, ← hx]
    exact (adjointModulus_mapDomain _ hb x).trans hx₁
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h

/-- The statement of `adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical`, for a given
quotient map with kernel the unipotent radical. -/
private theorem adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq [CharZero F]
    {Q H : FiniteTypeCommHopfAlgCat.{u, u} F} (f : Q.obj ⟶ H.obj) (hf : Function.Injective f.hom)
    (hker : CommHopfAlgCat.kernelHopfIdeal f =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H) (h : WithConv (H →ₐ[F] F)) :
    adjointModulus F H F h = (normalizedAbsoluteValue F (LinearMap.det
      ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H).adjointRepresentation
        F h)) : ℝ≥0) := by
  have : IsReduced Q := HopfAlgebra.isReduced_of_charZero F Q
  have := HopfAlgebra.smooth_of_charZero F
    (CommHopfAlgCat.quotient H.obj (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H))
  have hQ := Q.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation <| by
    apply unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical f _ hker
    exact (CommHopfAlgCat.Hom.faithfullyFlat_iff_injective f).mpr hf
  have hQ₁ := DFunLike.congr_fun (adjointModulus_eq_one_of_reductive_identityComponent hQ)
    (BialgHom.mapDomain f.hom h)
  rw [adjointModulus_apply, one_apply] at hQ₁
  rw [adjointModulus_apply,
    FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_mul_of_kernelHopfIdeal_eq f hf hker
      (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H),
    map_mul, NNRat.cast_mul, hQ₁, mul_one]

/-- **In characteristic zero the adjoint modulus is computed on the unipotent radical**, for every
affine group `H` of finite type over a nonarchimedean local field: `|det (Ad h | Lie H)|` is
`|det (Ad h | Lie R_u(H))|`. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical [CharZero F]
    (H : FiniteTypeCommHopfAlgCat.{u, u} F) (h : WithConv (H →ₐ[F] F)) :
    adjointModulus F H F h = (normalizedAbsoluteValue F (LinearMap.det
      ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H).adjointRepresentation
        F h)) : ℝ≥0) :=
  have hN := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H
  adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq
    (Q := ⟨CommHopfAlgCat.coinvariants hN,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩)
    (CommHopfAlgCat.coinvariantsι hN) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN) h

end TauCeti.LocalIntegration
