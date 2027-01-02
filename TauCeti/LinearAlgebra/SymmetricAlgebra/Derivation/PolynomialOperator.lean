/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.Algebra.MvPolynomial.PolynomialOperator
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.OfEnd
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The derivation induced by an endomorphism, in coordinates

A linear endomorphism `f` of a module `M` extends to the derivation
`SymmetricAlgebra.derivationOfEnd R M f` of the symmetric algebra of `M`. In the polynomial
coordinates given by a finite basis of `M`, in which `f` has matrix `A`, this derivation is
`∑ᵢⱼ Aᵢⱼ X i ∂ⱼ`, a combination of the operators `TauCeti.polynomialOperator`.

## Main results

* `SymmetricAlgebra.equivMvPolynomial_derivationOfEnd`: the derivation induced by `f` is
  `∑ᵢⱼ Aᵢⱼ X i ∂ⱼ`, where `A` is the matrix of `f`.
-/

public section

open TauCeti

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The derivation induced by an endomorphism, in coordinates**: in the polynomial coordinates
given by a finite basis `b`, the derivation extending a linear endomorphism `f` with matrix `A` is
`∑ᵢⱼ Aᵢⱼ X i ∂ⱼ`. -/
theorem equivMvPolynomial_derivationOfEnd {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ R M) (f : Module.End R M) (p : SymmetricAlgebra R M) :
    equivMvPolynomial b (derivationOfEnd R M f p) =
      ∑ i, ∑ j, LinearMap.toMatrix b b f i j •
        polynomialOperator R i j (equivMvPolynomial b p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
    have key : (equivMvPolynomial b).toLinearMap ∘ₗ ι R M ∘ₗ f =
        ∑ i, ∑ j, LinearMap.toMatrix b b f i j •
          ((polynomialOperator R i j).toLinearMap ∘ₗ
            (equivMvPolynomial b).toLinearMap ∘ₗ ι R M) := b.ext fun k ↦ by
      simp [LinearMap.sum_apply, polynomialOperator_X, Module.Basis.constr_apply_fintype,
        LinearMap.toMatrix_apply]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun key x
  | mul p q hp hq =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hq, Finset.mul_sum,
      smul_add, Finset.sum_add_distrib, mul_smul_comm]
  | add p q hp hq => simp only [map_add, smul_add, Finset.sum_add_distrib, hp, hq]

end SymmetricAlgebra
