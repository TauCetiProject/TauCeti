/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.Orthogonal.Basic

import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.ComplexRank
import TauCeti.Algebra.Lie.Orthogonal.Split

/-!
# The real rank of `𝔰𝔬(n, n)` and `𝔰𝔬(n, n + 1)`

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔬(p, q)`, `p ≤ q`, the span `𝔞` of the matrices
`H_i = E_(i, e i) + E_(e i, i)` for an injection `e : p → q`
(`LieAlgebra.Orthogonal.splitCartanSubmodule`) is a maximal abelian subspace of `𝔭` of dimension
`p`. So the real rank of `𝔰𝔬(p, q)` is at least `p` when `3 ≤ p + q`. If also `q ≤ p + 1`, then
`𝔪 = 0`, so `𝔞` has the dimension of a Cartan subalgebra of the complexification, which bounds the
real rank, and the real rank is `p`. The assumption `3 ≤ p + q` makes `𝔰𝔬(p, q)` semisimple; the
abelian `𝔰𝔬(1, 1)` has real rank `0`.

## Main results

* `TauCeti.card_le_realRank_so'`: the real rank of `𝔰𝔬(p, q)` is at least `p` for `p ≤ q` and
  `3 ≤ p + q`.
* `TauCeti.realRank_so'`: the real rank of `𝔰𝔬(p, q)` is `p` for `p ≤ q ≤ p + 1` and
  `3 ≤ p + q`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The real rank of `𝔰𝔬(p, q)` is at least `p` for `p ≤ q` and `p + q ≥ 3`. -/
theorem card_le_realRank_so' (hpq : 3 ≤ Fintype.card p + Fintype.card q)
    (h : Fintype.card p ≤ Fintype.card q) : Fintype.card p ≤ realRank (so' p q ℝ) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rw [← finrank_splitCartanSubmodule e]
  exact finrank_le_realRank (isCartanInvolution_restrictNegConjTranspose_so' hpq)
    (isMaximalAbelianInP_splitCartanSubmodule e.injective)

/-- **The real rank of `𝔰𝔬(n, n)` and of `𝔰𝔬(n, n + 1)` is `n`**: for `p ≤ q ≤ p + 1` and
`p + q ≥ 3`, the real rank of `𝔰𝔬(p, q)` is `p`. -/
theorem realRank_so' (hpq : 3 ≤ Fintype.card p + Fintype.card q)
    (h : Fintype.card p ≤ Fintype.card q) (h' : Fintype.card q ≤ Fintype.card p + 1) :
    realRank (so' p q ℝ) = Fintype.card p := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have hc : (Set.range e)ᶜ.Subsingleton := by
    rw [← Set.ncard_le_one_iff_subsingleton, Set.ncard_compl, Set.ncard_range_of_injective
      e.injective, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  have h𝔞 := isMaximalAbelianInP_splitCartanSubmodule e.injective
  have hθ := isCartanInvolution_restrictNegConjTranspose_so' hpq
  have h𝔪 := restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule e.injective hc
  rw [← h𝔞.finrank_eq_realRank_of_eq_bot hθ h𝔪, finrank_splitCartanSubmodule]

end TauCeti
