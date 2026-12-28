/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import Mathlib.CategoryTheory.Conj

/-!
# Families of projective linear transformations

A linear automorphism of `S ⊗[R] M` induces an automorphism of
`Proj(Sym_R M) ×_{Spec R} Spec S` fixing the second projection. Thus a matrix with
coefficients in `S` defines a scheme-theoretic family of projective transformations,
including over nonreduced parameter rings. Unit scalars give the identity family
(`Proj.symmetricAlgebraFamilyAut_smulOfUnit`), and the base change of a linear automorphism
defined over `R` gives the constant family
(`Proj.symmetricAlgebraFamilyAut_baseChange_hom_fst`, with inverse form
`Proj.symmetricAlgebraFamilyAut_baseChange_inv_fst`). No flatness assumption on `S`, or finiteness
or projectivity assumption on `M`, is needed.

We use the convention that `M` is the module of homogeneous linear coordinates.
For projective lines in a finite projective module `V`, use `M = V∨` and the
contragredient action. The construction combines `Proj.symmetricAlgebraScalarTensorIso`,
`Proj.baseChangeIso`, `Proj.symmetricAlgebraAut`, and Mathlib's `Iso.conjAut`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective actions and homogeneous spaces.
-/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

universe u

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Linear automorphisms with parameter coefficients give projective scheme automorphisms
of the fiber product. Multiplication is ordinary function composition. -/
noncomputable def symmetricAlgebraFamilyAut :
    ((S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M)) →*
      Aut (pullback (toSpecCoeff (homogeneousSubmodule R M))
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :=
  (symmetricAlgebraBaseChangeIso R S M).conjAut.toMonoidHom.comp
    (symmetricAlgebraAut S)

/-- The family is obtained by transporting inverse projective pullback through the
base-change comparison. -/
theorem symmetricAlgebraFamilyAut_apply (e : (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M)) :
    (symmetricAlgebraFamilyAut R S M e).asIso =
      (symmetricAlgebraBaseChangeIso R S M).symm ≪≫
        symmetricAlgebraMapIso S e.symm ≪≫ symmetricAlgebraBaseChangeIso R S M := by
  simp only [symmetricAlgebraFamilyAut, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, Iso.conjAut_apply, symmetricAlgebraAut_apply]

/-- A projective linear family fixes its parameter coordinate as a scheme morphism. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraFamilyAut_hom_snd (e : (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M)) :
    (symmetricAlgebraFamilyAut R S M e).asIso.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [symmetricAlgebraFamilyAut_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    symmetricAlgebraBaseChangeIso_hom_snd]
  rw [toSpecCoeff_def (homogeneousSubmodule S (S ⊗[R] M)),
    symmetricAlgebraMapIso_hom_toSpecZero_assoc,
    ← toSpecCoeff_def (homogeneousSubmodule S (S ⊗[R] M))]
  exact symmetricAlgebraBaseChangeIso_inv_toSpecCoeff R S M

/-- The inverse family fixes its parameter coordinate as well. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraFamilyAut_inv_snd (e : (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M)) :
    (symmetricAlgebraFamilyAut R S M e).asIso.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact (Iso.inv_comp_eq (symmetricAlgebraFamilyAut R S M e).asIso).mpr
    (symmetricAlgebraFamilyAut_hom_snd R S M e).symm

/-- Scalar matrices in a family act trivially on the entire base-changed projective
scheme, for arbitrary coefficient algebras. -/
@[simp]
theorem symmetricAlgebraFamilyAut_smulOfUnit (c : Sˣ) :
    symmetricAlgebraFamilyAut R S M
      (LinearEquiv.smulOfUnit (M := S ⊗[R] M) c) = 1 := by
  simp only [symmetricAlgebraFamilyAut, MonoidHom.comp_apply, symmetricAlgebraAut_smulOfUnit,
    map_one]

/-- **Constant families.** The family of projective transformations given by the base change
`S ⊗[R] M ≃ S ⊗[R] M` of a linear automorphism `e` of `M` is the base change of the single
projective transformation of `e`: it commutes with the projection to `Proj (Sym_R M)`. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraFamilyAut_baseChange_hom_fst (e : M ≃ₗ[R] M) :
    (symmetricAlgebraFamilyAut R S M (e.baseChange R S M M)).asIso.hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (symmetricAlgebraAut R e).asIso.hom := by
  rw [symmetricAlgebraFamilyAut_apply, symmetricAlgebraAut_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, symmetricAlgebraBaseChangeIso_hom_fst]
  rw [Iso.inv_comp_eq, symmetricAlgebraBaseChangeIso_hom_fst_assoc]
  simp only [symmetricAlgebraScalarTensorIso_hom, symmetricAlgebraMapIso_hom,
    baseChangeProjection_def, ← map_comp]
  refine map_congr ?_ _ _
  ext a
  simp only [GradedRingHom.comp_apply, SymmetricAlgebra.gradedMap_apply,
    TauCeti.GradedAlgebra.baseChangeMap_apply]
  have h := AlgHom.congr_fun
    (LinearMap.scalarTensorBialgEquiv_comp_map (S := S) (e.symm : M →ₗ[R] M)) (1 ⊗ₜ[R] a)
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h
  have he : ((e.baseChange R S M M).symm : S ⊗[R] M →ₗ[S] S ⊗[R] M) =
      (e.symm : M →ₗ[R] M).baseChange S := by
    rw [← LinearEquiv.baseChange_symm, LinearEquiv.coe_baseChange]
  -- the coercions of a graded algebra map and of its underlying graded ring map agree
  have hc (x : S ⊗[R] _root_.SymmetricAlgebra R M) :
      (scalarTensorGradedAlgHom (R := R) (S := S) (M := M)).toGradedRingHom x =
        _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) x :=
    TensorProduct.scalarTensorGradedAlgHom_apply x
  rw [he, hc, hc]
  exact h.symm

/-- **Constant families, inverse form.** The inverse of the constant family of projective
transformations given by the base change of `e` commutes with the projection to `Proj (Sym_R M)`,
where it is the inverse of the projective transformation of `e`. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraFamilyAut_baseChange_inv_fst (e : M ≃ₗ[R] M) :
    (symmetricAlgebraFamilyAut R S M (e.baseChange R S M M)).asIso.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (symmetricAlgebraAut R e).asIso.inv := by
  rw [Iso.inv_comp_eq, symmetricAlgebraFamilyAut_baseChange_hom_fst_assoc, Iso.hom_inv_id,
    Category.comp_id]

end AlgebraicGeometry.Proj
