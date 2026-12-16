/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.AlgebraicCircuit.MulComplexity
public import TauCeti.LinearAlgebra.CoordTensor.OfArray3

/-!
# Multiplicative complexity and tensor rank

For an array `T : Fin a → Fin b → Fin c → R` over a commutative semiring, let `L` be the
multiplicative complexity of its bilinear forms `∑ i, ∑ j, T i j l x_i y_j` (the least number of
nonscalar multiplications of a circuit without divisions computing all of them) and `R` the
tensor rank of the three-party tensor `ofArray3 R a b c T`. Then `L ≤ R ≤ 2 L`.

The lower bound computes the bilinear forms from a decomposition with `R` terms: the products of
the linear forms given by the first two factor matrices, combined linearly with the coefficients
of the third. The upper bound reads a decomposition with `2 L` terms off the degree-two parts of
the values of a circuit. Neither direction divides, so no hypothesis on `R` is needed: the
elimination of divisions, which needs an infinite field, is not used, since the circuits have no
division gates.

## Main results

* `TauCeti.mulComplexity_bilinearForms_le_tensorRank`: `L ≤ R`.
* `TauCeti.tensorRank_ofArray3_le_two_mul_mulComplexity`: `R ≤ 2 L`.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Theorem 4.7, p. 17, in Ostrowski's measure for circuits with divisions.
-/

public section

noncomputable section

namespace TauCeti

open CoordTensor

variable {R : Type*} [CommSemiring R] {a b c : ℕ}

/-- **Multiplications are bounded by rank.** The bilinear forms of an array are computed with
at most as many nonscalar multiplications as the tensor rank of its three-party tensor. -/
theorem mulComplexity_bilinearForms_le_tensorRank (T : Fin a → Fin b → Fin c → R) :
    mulComplexity (bilinearForms T) ≤ (ofArray3 R a b c T).tensorRank := by
  obtain ⟨A₀, A₁, A₂, h⟩ := hasDecomposition_ofArray3_iff.mp
    ((tensorRank_le_iff (t := ofArray3 R a b c T)).mp le_rfl)
  exact mulComplexity_bilinearForms_le A₀ A₁ A₂ h

/-- **Rank is bounded by twice the multiplications.** The tensor rank of the three-party tensor
of an array is at most twice the multiplicative complexity of its bilinear forms. -/
theorem tensorRank_ofArray3_le_two_mul_mulComplexity (T : Fin a → Fin b → Fin c → R) :
    (ofArray3 R a b c T).tensorRank ≤ 2 * mulComplexity (bilinearForms T) :=
  tensorRank_le_iff.mpr <|
    hasDecomposition_ofArray3_iff.mpr (exists_eq_sum_two_mul_mulComplexity T)

end TauCeti
