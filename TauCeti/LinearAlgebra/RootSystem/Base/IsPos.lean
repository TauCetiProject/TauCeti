/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Positive roots for pairings sharing the reflections

Let `P` and `Q` be root pairings on the same root indices whose reflections permute the indices in
the same way, for instance a root pairing and a rescaling of it or of its flip. If `b` is a base of
`P` and `b'` a base of `Q` with the same simple indices, then a root index is positive for `b`
exactly when it is positive for `b'` (`RootPairing.Base.isPos_iff_of_reflectionPerm_eq`). The
argument is the positive-root induction of `TauCeti.RootPairing.Base.isPos_flip_iff`, which is the
case `Q = P.flip`: both notions hold on the simple roots, are exchanged by negation, and away from a
simple root and its negative are preserved by the corresponding simple reflection.

## Main results

* `RootPairing.Base.isPos_iff_of_reflectionPerm_eq`: positivity agrees for bases with the same
  simple indices of root pairings with the same reflection permutations.
-/

public section

namespace RootPairing

open TauCeti

/-- **Positivity agrees for bases with the same simple indices of root pairings with the same
reflection permutations.** -/
theorem Base.isPos_iff_of_reflectionPerm_eq {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {S M' N' : Type*} [CommRing S] [CharZero S] [IsDomain S] [AddCommGroup M'] [Module S M']
    [AddCommGroup N'] [Module S N'] {Q : RootPairing ι S M' N'} [Q.IsCrystallographic]
    [Q.IsReduced] (b' : Q.Base) (hs : b'.support = b.support)
    (hQ : ∀ i j, Q.reflectionPerm i j = P.reflectionPerm i j) (i : ι) :
    b'.IsPos i ↔ b.IsPos i := by
  have hsimple : ∀ k ∈ b.support, (b'.IsPos k ↔ b.IsPos k) := fun k hk ↦ by
    simp only [b.isPos_of_mem_support hk, iff_true]
    exact b'.isPos_of_mem_support (hs ▸ hk)
  have hneg : ∀ k : ι, (b'.IsPos k ↔ b.IsPos k) →
      (b'.IsPos (P.reflectionPerm k k) ↔ b.IsPos (P.reflectionPerm k k)) := fun k hk ↦ by
    rw [isPos_reflectionPerm_self_iff_mem_negRoots P b k, mem_negRoots P b k, ← hQ k k,
      isPos_reflectionPerm_self_iff_mem_negRoots Q b' k, mem_negRoots Q b' k, hk]
  refine b.induction_reflect (p := fun k ↦ b'.IsPos k ↔ b.IsPos k) i hneg hsimple
    fun j k hj hk ↦ ?_
  rcases eq_or_ne j k with rfl | hjk
  · exact hneg j hj
  rcases eq_or_ne j (P.reflectionPerm k k) with rfl | hjk'
  · rw [P.reflectionPerm_self k k]
    exact hsimple k hk
  · rw [RootPairing.Base.isPos_reflectionPerm_iff P b hk hjk hjk', ← hQ k j,
      RootPairing.Base.isPos_reflectionPerm_iff Q b' (hs ▸ hk) hjk (by rwa [hQ k k])]
    exact hj

end RootPairing
