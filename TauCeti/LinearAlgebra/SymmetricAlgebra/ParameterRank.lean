/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.Rank

/-!
# The rank of a symmetric algebra over a homogeneous system of parameters

Let `W` be a vector space of finite dimension `n` over a field `K`, and let `θ₁, …, θₙ` be
homogeneous elements of `Sym W`, of degrees `d₁, …, dₙ`, such that `Sym W` is a finite module over
the subalgebra `K[θ₁, …, θₙ]`. Then the `θᵢ` are algebraically independent and `Sym W` has rank
`d₁ ⋯ dₙ` over this subalgebra
(`TauCeti.SymmetricAlgebra.algebraicIndependent_and_finrank_adjoin_eq_prod`).

This is the case of generators of degree one of the corresponding statement for graded polynomial
algebras, `TauCeti.GradedAlgebra.algebraicIndependent_and_finrank_adjoin_mul_prod_eq_prod`.

## References

* H. Derksen, G. Kemper, *Computational Invariant Theory*, Springer (2002), Theorem 3.9.4, p. 115.
* L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), Proposition 4.4.3, p. 103.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
  `POLY/Invariants/SymmetricFree.lean`.
-/

public section

namespace TauCeti.SymmetricAlgebra

/-- **The rank over a homogeneous system of parameters.** Let `W` be a vector space of dimension
`n` over a field, and let `θ i` be `n` homogeneous elements of `Sym W` of degrees `d i`, such that
`Sym W` is a finite module over the subalgebra they generate. Then the `θ i` are algebraically
independent, and the rank of `Sym W` over this subalgebra is `∏ i, d i`. For `n = 0` both sides are
`1`. The dimension of `W` is `Module.finrank K W`; that `W` is finite-dimensional follows from the
finiteness of `Sym W` over a finitely generated algebra. -/
theorem algebraicIndependent_and_finrank_adjoin_eq_prod {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {ι : Type*} [Fintype ι]
    (θ : ι → SymmetricAlgebra K W) (d : ι → ℕ) (hn : Fintype.card ι = Module.finrank K W)
    (hθ : ∀ i, θ i ∈ homogeneousSubmodule K W (d i))
    [Module.Finite (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K W)] :
    AlgebraicIndependent K θ ∧
      Module.finrank (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K W) = ∏ i, d i := by
  have : Algebra.FiniteType K (Algebra.adjoin K (Set.range θ)) :=
    .adjoin_of_finite (Set.finite_range θ)
  have := (Algebra.adjoin K (Set.range θ)).module_finite_of_isAlgebraic_symmetricAlgebra
  let b := Module.finBasis K W
  have hbij : Function.Bijective
      (MvPolynomial.aeval (R := K) fun j ↦ SymmetricAlgebra.ι K W (b j)) := by
    have h := MvPolynomial.aeval_unique (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom
    simp only [Function.comp_def, AlgEquiv.coe_toAlgHom,
      SymmetricAlgebra.equivMvPolynomial_symm_X] at h
    rw [← h, AlgEquiv.coe_toAlgHom]
    exact (SymmetricAlgebra.equivMvPolynomial b).symm.bijective
  simpa using GradedAlgebra.algebraicIndependent_and_finrank_adjoin_mul_prod_eq_prod
    (homogeneousSubmodule K W) (by simpa using hn)
    (fun j ↦ ι_mem_homogeneousSubmodule K W (b j)) hbij hθ

end TauCeti.SymmetricAlgebra
