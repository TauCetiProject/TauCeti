/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Combinatorics.Enumerative.BinomialPoset
public import TauCeti.LinearAlgebra.FiniteDimensional.Subspace
import TauCeti.LinearAlgebra.Submodule.Flag.Card

/-!
# The binomial poset of finite-dimensional subspaces

Let `K` be a finite division ring with `q` elements and `V` an infinite vector space over `K`, for
instance the space `ℕ →₀ K` of finitely supported sequences. The finite-dimensional subspaces of `V`
form a binomial poset, whose factorial function is the `q`-factorial `[n]_q!`. This is the
`q`-analogue of the poset of finite subsets of an infinite set, whose factorial function is `n!`
(`TauCeti.isBinomialPoset_finset`); its generating functions are the series `∑ aₙ xⁿ / [n]_q!`.

## Main results

* `TauCeti.isBinomialPoset_finiteDimensionalSubspace`: the finite-dimensional subspaces of `V` form
  a binomial poset with factorial function `n ↦ [n]_q!`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(c).
* The statement and its proof by counting the flags of an interval are adapted from
  `EnumerativeCombinatorics.FinDimSubspace.isBinomialPoset` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where `V` is `ℕ →₀ F` for a finite field `F`.
-/

public section

namespace TauCeti

/-- The finite-dimensional subspaces of an infinite vector space over a finite division ring with
`q` elements form a binomial poset, in which an interval of length `n` has `[n]_q!` maximal
chains. -/
theorem isBinomialPoset_finiteDimensionalSubspace (K V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [Infinite V] :
    IsBinomialPoset (FiniteDimensionalSubspace K V) (qFactorial (Nat.card K)) where
  infinite_chain := by
    have : NoMaxOrder (FiniteDimensionalSubspace K V) :=
      Submodule.noMaxOrder_subtype_fg_iff.2 fun _ ↦
        not_finite_iff_infinite.2 ‹_› (Module.finite_of_finite K)
    obtain ⟨f, hf⟩ := Nat.exists_strictMono (FiniteDimensionalSubspace K V)
    exact ⟨.ofStrictMono f hf⟩
  card_flag W U h := by
    rw [Nat.card_congr (Flag.map (Submodule.iccSubtypeFGOrderIso h)), card_flag_submodule,
      FiniteDimensionalSubspace.finrank_quotient_eq_grade_sub_grade h]

end TauCeti
