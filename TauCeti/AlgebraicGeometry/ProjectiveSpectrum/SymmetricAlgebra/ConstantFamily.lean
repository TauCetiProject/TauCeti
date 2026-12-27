/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FamilyLinearAction

/-!
# Constant families of projective linear transformations

A linear automorphism of the coordinate module defines a projective transformation over the
base ring. Extending its coefficients to an arbitrary algebra gives the constant family of
that transformation: projection from the family to projective space intertwines the two maps.
These identities include the structure sheaves and require no flatness or finiteness.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

universe u

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Projective pullback along a scalar-extended linear equivalence commutes with projection
to the original projective space. -/
@[reassoc]
theorem symmetricAlgebraMapIso_baseChange_projection
    {N : Type u} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    (symmetricAlgebraMapIso S (e.baseChange R S)).hom ≫
        (symmetricAlgebraBaseChangeIso R S M).hom ≫ pullback.fst _ _ =
      (symmetricAlgebraBaseChangeIso R S N).hom ≫ pullback.fst _ _ ≫
        (symmetricAlgebraMapIso R e).hom := by
  rw [symmetricAlgebraBaseChangeIso_hom_fst,
    symmetricAlgebraBaseChangeIso_hom_fst_assoc]
  simp only [← Category.assoc, symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection]
  rw [symmetricAlgebraMapIso_hom, symmetricAlgebraMapIso_hom, ← map_comp, ← map_comp]
  apply map_congr
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext r
    simp [TauCeti.GradedAlgebra.baseChangeMap_apply,
      TensorProduct.scalarTensorGradedAlgHom_apply,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
      _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one]
  · intro m
    simp [TauCeti.GradedAlgebra.baseChangeMap_apply,
      TensorProduct.scalarTensorGradedAlgHom_apply,
      _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι]

/-- Extending a linear automorphism's coefficients gives the constant family of its
projective scheme automorphism. -/
@[reassoc]
theorem symmetricAlgebraFamilyAut_baseChange_fst (e : M ≃ₗ[R] M) :
    (symmetricAlgebraFamilyAut R S M (e.baseChange R S)).asIso.hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (symmetricAlgebraAut R e).asIso.hom := by
  apply (cancel_epi (symmetricAlgebraBaseChangeIso R S M).hom).mp
  rw [symmetricAlgebraFamilyAut_apply, symmetricAlgebraAut_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← LinearEquiv.baseChange_symm]
  exact symmetricAlgebraMapIso_baseChange_projection R S M e.symm

end AlgebraicGeometry.Proj
