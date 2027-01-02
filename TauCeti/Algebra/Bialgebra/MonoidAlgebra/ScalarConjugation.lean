/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ScalarConjugation

/-!
# Scalar conjugation of homomorphisms to a monoid algebra

An automorphism `σ` of `S` over `R` acts on the homomorphisms of coordinate bialgebras
`ν : S ⊗[R] H → S[X]`, for any commutative additive exponent monoid `X`, through the coefficients.
For `X = ℤ` these are the cocharacters of `Spec (S ⊗[R] H)`.

## Main definitions

* `BialgHom.scalarConjCoeff`: the homomorphism `σ ν`.

## Main results

* `BialgHom.scalarConjCoeff_one`, `BialgHom.scalarConjCoeff_mul`: this is an action.
* `BialgHom.scalarConjCoeff_smul`: the value of `σ ν` at `σ • x`.
* `BialgHom.scalarConjCoeff_comp`: compatibility with homomorphisms of groups over `S`.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {R S H : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring H]
  [Bialgebra R H] (σ τ : S ≃ₐ[R] S)

/-- An automorphism `σ` of `S` over `R` acts on the homomorphisms of coordinate bialgebras
`ν : S ⊗[R] H → S[X]`, for any commutative additive exponent monoid `X`, through the
coefficients. -/
noncomputable def scalarConjCoeff {X : Type*} [AddCommMonoid X]
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X :=
  (AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := X)).toBialgHom.comp
    (((AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := X)).symm.toBialgHom.comp ν).scalarConj σ)

/-- On the original coordinate algebra, `σ` acts on the coefficients. -/
@[simp]
theorem scalarConjCoeff_one_tmul {X : Type*} [AddCommMonoid X]
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) (h : H) :
    ν.scalarConjCoeff σ (1 ⊗ₜ h) =
      AddMonoidAlgebra.mapRingEquiv X σ.toRingEquiv (ν (1 ⊗ₜ h)) := by
  simpa [scalarConjCoeff] using
    AddMonoidAlgebra.scalarTensorBialgEquiv_smul_symm σ (ν (1 ⊗ₜ h))

/-- The identity automorphism fixes every such homomorphism. -/
@[simp]
theorem scalarConjCoeff_one {X : Type*} [AddCommMonoid X]
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) : ν.scalarConjCoeff 1 = ν := by
  ext x : 1
  simp [scalarConjCoeff]

/-- A product of automorphisms acts by successive transport. -/
theorem scalarConjCoeff_mul {X : Type*} [AddCommMonoid X]
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) :
    ν.scalarConjCoeff (σ * τ) = (ν.scalarConjCoeff τ).scalarConjCoeff σ := by
  ext x : 1
  simp [scalarConjCoeff, ← BialgHom.comp_assoc, BialgHom.scalarConj_mul]

/-- The action of `σ` is compatible with a homomorphism of groups over `S`. -/
theorem scalarConjCoeff_comp {X H' : Type*} [AddCommMonoid X] [Semiring H'] [Bialgebra R H']
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) (f : S ⊗[R] H' →ₐc[S] S ⊗[R] H) :
    (ν.comp f).scalarConjCoeff σ = (ν.scalarConjCoeff σ).comp (f.scalarConj σ) := by
  rw [scalarConjCoeff, scalarConjCoeff, BialgHom.comp_assoc, ← scalarConj_comp,
    BialgHom.comp_assoc]

/-- **Evaluation is equivariant** under simultaneous transport of the homomorphism and its
argument: the value of `σ ν` at `σ • x` is `σ` applied to the coefficients of the value of `ν`
at `x`. -/
@[simp]
theorem scalarConjCoeff_smul {X : Type*} [AddCommMonoid X]
    (ν : S ⊗[R] H →ₐc[S] AddMonoidAlgebra S X) (x : S ⊗[R] H) :
    ν.scalarConjCoeff σ (σ • x) = AddMonoidAlgebra.mapRingEquiv X σ.toRingEquiv (ν x) := by
  -- `inv_smul_smul` is about the action from `MulAction`, and `rw` does not unify that instance
  -- with the direct `SMul` instance on the tensor product
  rw [scalarConjCoeff, comp_apply, scalarConj_apply,
    show σ⁻¹ • σ • x = x from inv_smul_smul σ x]
  simpa using AddMonoidAlgebra.scalarTensorBialgEquiv_smul_symm σ (ν x)

end BialgHom
