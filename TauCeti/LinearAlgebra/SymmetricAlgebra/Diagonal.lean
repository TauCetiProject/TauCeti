/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Diagonal endomorphisms and the symmetric algebra

A basis `b` of a module `M` identifies the symmetric algebra `Sym M` with the polynomial ring in the
variables `b i`. A linear endomorphism of `M` that is diagonal in `b`, multiplying each `b i` by a
scalar `a i`, induces on `Sym M` the substitution `X i ↦ a i * X i`, which multiplies the
coefficient of the monomial with exponent vector `e` by `∏ᵢ a i ^ e i`
(`MvPolynomial.coeff_rescale`).

## Main results

* `Module.Basis.equivMvPolynomial_map_of_apply_eq_smul`: a linear endomorphism diagonal in a basis
  acts on the polynomial ring of the basis by rescaling the variables.
-/

public section

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A linear map multiplying each basis vector `b i` by a scalar `a i` acts on the polynomial ring
of the basis by rescaling the variables by the `a i`. -/
theorem equivMvPolynomial_map_of_apply_eq_smul (b : Basis ι R M) (f : M →ₗ[R] M) (a : ι → R)
    (h : ∀ i, f (b i) = a i • b i) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.map R f x) =
      MvPolynomial.rescale a (SymmetricAlgebra.equivMvPolynomial b x) := by
  have : (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.comp (SymmetricAlgebra.map R f) =
      (MvPolynomial.rescale a).comp (SymmetricAlgebra.equivMvPolynomial b).toAlgHom :=
    SymmetricAlgebra.algHom_ext <| b.ext fun i ↦ by simp [h i, MvPolynomial.smul_eq_C_mul]
  exact AlgHom.congr_fun this x

end Module.Basis
