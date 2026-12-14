/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.NormInnerSq

/-!
# The absolute bound for equiangular lines

An equiangular family of `n` unit vectors with angle `α < 1` in a real inner product space of
dimension `d` has `2 n ≤ d (d + 1)`; in a complex inner product space of dimension `d` it has
`n ≤ d ^ 2`.

The classical proof shows that the rank-one operators `x i ⊗ x i` are linearly independent in the
real vector space of self-adjoint operators, whose real dimension is `d (d + 1) / 2` in the real
case and `d ^ 2` in the complex case. We argue with matrices instead. The rows of the real matrix
`(‖⟪x i, x j⟫‖ ^ 2)` are linearly independent
(`TauCeti.IsEquiangular.linearIndependent_norm_inner_sq`): when the family has two distinct
indices, `0 ≤ α < 1` gives `α ^ 2 < 1`, and the matrix is `(1 - α ^ 2) I + α ^ 2 J` on every
finite set of indices, which is positive definite; a family with at most one member has the unit
diagonal `‖⟪x i, x i⟫‖ ^ 2 = 1` and no off-diagonal entries. The dimension bounds
`TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq` and
`TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq` then bound the number of rows through the
rank of the entrywise square of the Gram matrix.

## Main results

* `TauCeti.two_mul_card_le_of_isEquiangular`: the absolute bound.
* `TauCeti.card_le_sq_of_isEquiangular`: the absolute bound over `ℂ`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Module

namespace TauCeti

variable {E ι : Type*} [Fintype ι]

/-- The absolute bound: an equiangular family of unit vectors with angle `α < 1` in a real inner
product space of dimension `d` has at most `d (d + 1) / 2` members. -/
theorem two_mul_card_le_of_isEquiangular [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α) (hα : α < 1) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) :=
  two_mul_card_le_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

/-- The absolute bound over `ℂ`: an equiangular family of unit vectors with angle `α < 1` in a
complex inner product space of dimension `d` has at most `d ^ 2` members. -/
theorem card_le_sq_of_isEquiangular [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℂ x α) (hα : α < 1) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 :=
  card_le_sq_of_linearIndependent_norm_inner_sq (hx.linearIndependent_norm_inner_sq hα)

end TauCeti
