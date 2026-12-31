/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.LinearAlgebra.End.CyclicVector

/-!
# The centralizer of a matrix with a cyclic vector

Over a commutative semiring `R`, let `A` be a square matrix with a cyclic vector `v`: the vectors
`A ^ k *ᵥ v`, `k : ℕ`, span `n → R`. Then the centralizer of `A` is the commutative subalgebra
`R[A]`, so every matrix commuting with `A` is a polynomial in `A`. These are the matrix forms of
`Module.End.centralizer_singleton_eq_adjoin_of_span_pow_eq_top`, transported along
`Matrix.toLinAlgEquiv'`.

## Main results

* `Matrix.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top`: the centralizer of a matrix
  `A` with a cyclic vector is `R[A]`.
* `Matrix.exists_aeval_eq_of_commute_of_span_pow_mulVec_eq_top`: a matrix commuting with such an
  `A` is `aeval A q` for a polynomial `q`.
-/

public section

namespace Matrix

open Polynomial

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- **The centralizer of a matrix with a cyclic vector** is the subalgebra `R[A]` of polynomials
in `A`, when the vectors `A ^ k *ᵥ v`, `k : ℕ`, span `n → R`. -/
theorem centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top (A : Matrix n n R)
    {v : n → R} (hv : Submodule.span R (Set.range fun k : ℕ ↦ (A ^ k) *ᵥ v) = ⊤) :
    Subalgebra.centralizer R {A} = Algebra.adjoin R {A} := by
  have hv' : Submodule.span R (Set.range fun k : ℕ ↦ (toLinAlgEquiv' A ^ k) v) = ⊤ := by
    simpa only [← map_pow, toLinAlgEquiv'_apply] using hv
  apply Subalgebra.map_injective (f := (toLinAlgEquiv' : Matrix n n R ≃ₐ[R] _).toAlgHom)
    toLinAlgEquiv'.injective
  rw [AlgEquiv.map_centralizer, Set.image_singleton, AlgHom.map_adjoin_singleton,
    AlgEquiv.coe_toAlgHom]
  exact Module.End.centralizer_singleton_eq_adjoin_of_span_pow_eq_top hv'

/-- **A matrix commuting with a matrix with a cyclic vector is a polynomial in it.** If the vectors
`A ^ k *ᵥ v`, `k : ℕ`, span `n → R` and `N` commutes with `A`, then `N = aeval A q` for some
polynomial `q`. -/
theorem exists_aeval_eq_of_commute_of_span_pow_mulVec_eq_top (A : Matrix n n R) {v : n → R}
    (hv : Submodule.span R (Set.range fun k : ℕ ↦ (A ^ k) *ᵥ v) = ⊤) {N : Matrix n n R}
    (hN : Commute A N) : ∃ q : R[X], aeval A q = N := by
  have hN' : N ∈ Algebra.adjoin R {A} := by
    rw [← A.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top hv]
    exact Subalgebra.mem_centralizer_singleton_iff.mpr hN
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hN'
  exact (AlgHom.mem_range _).mp hN'

end Matrix
