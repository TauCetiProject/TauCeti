/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse

/-!
# The signed reversal of chains representing relative classes

The signed reversal of the coordinates on the algebra of normalized cubical chains
(`TauCeti.cubicalChainSumReverse`) does not change the relative class represented by a chain: this
is `TopPair.IsCubicalRepresentative.reverse`, read in the algebra of cubical chains through
`TauCeti.IsRepresentingChain`.

## Main results

* `TauCeti.IsRepresentingChain.cubicalChainSumReverse`: the signed reversal of a chain
  representing a relative class represents the same class.
-/

public section

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- **The signed reversal of a representing chain represents the same class.** If an element `a`
of the algebra of normalized cubical chains of `X` represents the class `μ` of the relative
homology `Hₙ(X, A)`, so does its signed reversal. -/
theorem IsRepresentingChain.cubicalChainSumReverse {X : TopCat.{u}} {A : Set X} {n : ℕ}
    {a : normalizedCubicalChainAlgebra X R}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex R).homology n} (ha : IsRepresentingChain a μ) :
    IsRepresentingChain (TauCeti.cubicalChainSumReverse X R a) μ := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ _).1 ha
  exact (isRepresentingChain_iff _ _).2 ⟨_, (cubicalChainSumReverse_lof c).symm, hc.reverse⟩

end TauCeti
