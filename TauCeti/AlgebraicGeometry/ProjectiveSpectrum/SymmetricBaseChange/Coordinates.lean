/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Homogeneous coordinates under scalar extension

The graded homomorphism defining the projective base-change projection preserves basis
monomials and acts on scalar coefficients via the base-ring homomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Proj

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

local notation "A" => homogeneousSubmodule R M
local notation "B" => homogeneousSubmodule S (TensorProduct R S M)

/-- Extension of coefficients sends each symmetric algebra generator to its scalar extension. -/
theorem scalarTensorGradedAlgHom_comp_baseChangeMap_ι (v : M) :
    (scalarTensorGradedAlgHom.toGradedRingHom.comp (baseChangeMap S A))
        (SymmetricAlgebra.ι R M v) =
      SymmetricAlgebra.ι S (S ⊗[R] M) (1 ⊗ₜ[R] v) := by
  -- The graded ring projection and the graded algebra map have the same function.
  change scalarTensorGradedAlgHom (baseChangeMap S A (SymmetricAlgebra.ι R M v)) = _
  rw [baseChangeMap_apply, TensorProduct.scalarTensorGradedAlgHom_apply,
    SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι]

/-- The inverse image of a homogeneous-coordinate chart is the corresponding chart after
extension of coefficients. -/
theorem symmetricBaseChangeProjection_preimage_basicOpen_ι (v : M) :
    ((symmetricAlgebraScalarTensorIso R S M).hom ≫ baseChangeProjection A S) ⁻¹ᵁ
      basicOpen A (SymmetricAlgebra.ι R M v) =
      basicOpen B (SymmetricAlgebra.ι S (S ⊗[R] M) (1 ⊗ₜ[R] v)) := by
  rw [symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection, map_preimage_basicOpen,
    scalarTensorGradedAlgHom_comp_baseChangeMap_ι]

/-- Extension of coefficients acts on scalar constants through `R → S`. -/
theorem scalarTensorGradedAlgHom_comp_baseChangeMap_algebraMap (c : R) :
    (scalarTensorGradedAlgHom.toGradedRingHom.comp (baseChangeMap S A))
        (algebraMap R (SymmetricAlgebra R M) c) =
      algebraMap S (SymmetricAlgebra S (S ⊗[R] M)) (algebraMap R S c) := by
  -- The graded ring projection and the graded algebra map have the same function.
  change scalarTensorGradedAlgHom
    (baseChangeMap S A (algebraMap R (SymmetricAlgebra R M) c)) = _
  have hc : algebraMap R (SymmetricAlgebra R M) c = c • 1 :=
    Algebra.algebraMap_eq_smul_one c
  have hcs : c • (1 : S) = algebraMap R S c :=
    (Algebra.algebraMap_eq_smul_one c).symm
  rw [baseChangeMap_apply, TensorProduct.scalarTensorGradedAlgHom_apply, hc,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', hcs,
    SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one]

private lemma symmetricAlgebra_basis_apply_eq_prod {κ : Type u} (b : Module.Basis κ R M)
    (d : κ →₀ ℕ) :
    b.symmetricAlgebra d = ∏ i ∈ d.support, SymmetricAlgebra.ι R M (b i) ^ d i := by
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  rw [Module.Basis.equivMvPolynomial_symmetricAlgebra_apply, map_prod]
  simp only [map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact MvPolynomial.prod_X_pow_eq_monomial.symm

/-- Extension of coefficients preserves the exponent of every basis monomial. -/
theorem scalarTensorGradedAlgHom_comp_baseChangeMap_basisMonomial {κ : Type u}
    (b : Module.Basis κ R M) (d : κ →₀ ℕ) :
    (scalarTensorGradedAlgHom.toGradedRingHom.comp (baseChangeMap S A)) (b.symmetricAlgebra d) =
      (b.baseChange S).symmetricAlgebra d := by
  rw [symmetricAlgebra_basis_apply_eq_prod, symmetricAlgebra_basis_apply_eq_prod, map_prod]
  simp only [map_pow, scalarTensorGradedAlgHom_comp_baseChangeMap_ι, Module.Basis.baseChange_apply]

end AlgebraicGeometry.Proj
