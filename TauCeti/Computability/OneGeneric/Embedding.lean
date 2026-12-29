/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.OneGeneric.Independence
import TauCeti.Computability.OneGeneric.Existence

/-!
# Embedding countable partial orders into the degrees below `0′`

The columns of a `1`-generic set `G` form a very independent sequence whose join is `G`. So every
countable partial order embeds into the set degrees below the degree of `G`. As `∅′` computes a
`1`-generic set, every countable partial order embeds into the set degrees below `0′`.

## Main results

* `Set.IsOneGeneric.exists_orderEmbedding_le`: every countable partial order embeds into the set
  degrees below the degree of a `1`-generic set.
* `TauCeti.exists_isVeryIndependent_joinOn_univ_turingReducible`: there is a very independent
  sequence of sets, uniformly computable from `∅′`.
* `TauCeti.SetDegree.exists_orderEmbedding_le_zeroJump`: every countable partial order embeds into
  the set degrees below `0′`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Corollary 5.1.23,
  Exercise 5.1.32 and Proposition 6.2.23.
-/

public section

open TauCeti

/-- Every countable partial order embeds into the set degrees below the degree of a `1`-generic
set. -/
theorem Set.IsOneGeneric.exists_orderEmbedding_le {G : Set ℕ} (hG : G.IsOneGeneric) (P : Type*)
    [PartialOrder P] [Countable P] : ∃ f : P ↪o SetDegree, ∀ p, f p ≤ .of G := by
  simpa only [joinOn_preimage_pair, Set.preimage_univ, Set.inter_univ] using
    hG.isVeryIndependent_preimage_pair.exists_orderEmbedding_le P

namespace TauCeti

/-- There is a very independent sequence of sets that is uniformly computable from `∅′`: the join of
all its members is computable from `∅′`. -/
theorem exists_isVeryIndependent_joinOn_univ_turingReducible :
    ∃ A : ℕ → Set ℕ, IsVeryIndependent A ∧
      TuringReducible (joinOn A Set.univ).oracle (∅ : Set ℕ).jump.oracle := by
  obtain ⟨G, hG, hGj⟩ := Set.exists_isOneGeneric_turingReducible_jump_empty
  exact ⟨_, hG.isVeryIndependent_preimage_pair, by
    simpa only [joinOn_preimage_pair, Set.preimage_univ, Set.inter_univ] using hGj⟩

/-- **Every countable partial order embeds into the set degrees below `0′`.** -/
theorem SetDegree.exists_orderEmbedding_le_zeroJump (P : Type*) [PartialOrder P] [Countable P] :
    ∃ f : P ↪o SetDegree, ∀ p, f p ≤ zeroJump := by
  obtain ⟨A, hA, hAj⟩ := exists_isVeryIndependent_joinOn_univ_turingReducible
  obtain ⟨f, hf⟩ := hA.exists_orderEmbedding_le P
  exact ⟨f, fun p => (hf p).trans (of_jump_empty ▸ of_le_of.2 hAj)⟩

end TauCeti
