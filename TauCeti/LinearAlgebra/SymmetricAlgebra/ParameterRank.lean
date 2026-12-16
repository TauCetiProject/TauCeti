/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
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
`1`. -/
theorem algebraicIndependent_and_finrank_adjoin_eq_prod {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n : ℕ}
    (θ : Fin n → SymmetricAlgebra K W) (d : Fin n → ℕ) (hn : n = Module.finrank K W)
    (hθ : ∀ i, θ i ∈ homogeneousSubmodule K W (d i))
    [Module.Finite (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K W)] :
    AlgebraicIndependent K θ ∧
      Module.finrank (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K W) = ∏ i, d i := by
  let b := Module.finBasis K W
  have hbij : Function.Bijective
      (MvPolynomial.aeval (R := K) fun j ↦ SymmetricAlgebra.ι K W (b j)) := by
    have h : MvPolynomial.aeval (R := K) (fun j ↦ SymmetricAlgebra.ι K W (b j)) =
        (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom :=
      MvPolynomial.algHom_ext fun j ↦ by simp
    rw [h]
    exact (SymmetricAlgebra.equivMvPolynomial b).symm.bijective
  have h0 (x : SymmetricAlgebra K W) (hx : x ∈ homogeneousSubmodule K W 0) :
      x ∈ (⊥ : Subalgebra K (SymmetricAlgebra K W)) :=
    Algebra.mem_bot.2 ⟨homogeneousSubmoduleZeroEquiv K W ⟨x, hx⟩,
      algebraMap_homogeneousSubmoduleZeroEquiv_apply K W ⟨x, hx⟩⟩
  simpa using GradedAlgebra.algebraicIndependent_and_finrank_adjoin_mul_prod_eq_prod
    (homogeneousSubmodule K W) h0 (by simpa using hn)
    (fun j ↦ ι_mem_homogeneousSubmodule K W (b j)) hbij hθ

end TauCeti.SymmetricAlgebra
