/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Positive coroots at dominant weights shifted by the Weyl vector

Let `ρ` be the Weyl vector of a base of a finite, reduced, crystallographic root pairing over a
linearly ordered commutative ring. If `x` is dominant, then `x + ρ` is strictly dominant
(`TauCeti.add_weylVector_mem_openDominantChamber`), so `⟨x + ρ, β^∨⟩ > 0` for every positive root
`β`, not only for the simple ones. The weights whose pairings with the simple coroots are natural
numbers are dominant, so this applies to the dominant integral weights.

## Main results

* `TauCeti.coroot'_add_weylVector_pos`: `0 < ⟨x + ρ, β^∨⟩` for `x` dominant and `β` positive.
* `TauCeti.mem_dominantChamber_of_forall_exists_natCast`: a weight with natural values on the simple
  coroots is dominant.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {b : P.Base} {x : M}

/-- A weight that takes natural number values on the simple coroots is dominant. -/
theorem mem_dominantChamber_of_forall_exists_natCast [PartialOrder R] [IsOrderedRing R]
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) : x ∈ dominantChamber P b :=
  (mem_dominantChamber P b x).mpr fun i hi ↦ by
    obtain ⟨n, hn⟩ := hx i hi
    exact hn ▸ n.cast_nonneg

/-- **The coroot of every positive root is positive on a dominant weight shifted by `ρ`.** For the
simple coroots this is `TauCeti.add_weylVector_mem_openDominantChamber`. -/
theorem coroot'_add_weylVector_pos [Finite ι] [LinearOrder R] [IsStrictOrderedRing R]
    [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced]
    (hx : x ∈ dominantChamber P b) {j : ι} (hj : b.IsPos j) :
    0 < P.coroot' j (x + weylVector P b) :=
  have := P.flip_isReduced
  coroot'_pos_of_mem_posRoots P b (add_weylVector_mem_openDominantChamber P b hx)
    ((mem_posRoots P b j).mpr hj)

end TauCeti
