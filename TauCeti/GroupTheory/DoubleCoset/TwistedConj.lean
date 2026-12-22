/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Twisted conjugation and double cosets

When `i ∈ H` and `σ i ∈ K`, `MonoidHom.twistedConjugate_mul_mem_doubleCoset_iff`
shows that twisted conjugation by `g * i` and by `g` gives the same membership test in `H w K`.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- Right multiplication of the conjugating element by `i ∈ H` preserves membership
in the double coset `H w K` when `σ i ∈ K`. This is not a simp lemma:
use it explicitly with the two subgroup membership proofs. -/
theorem twistedConjugate_mul_mem_doubleCoset_iff {σ : G →* G} {H K : Subgroup G}
    {i : G} (hi : i ∈ H) (hσi : σ i ∈ K) (b w g : G) :
    σ.twistedConjugate b (g * i) ∈ DoubleCoset.doubleCoset w H K ↔
      σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w H K := by
  rw [twistedConjugate_mul, DoubleCoset.mul_mem_doubleCoset_iff_right hσi,
    DoubleCoset.mul_mem_doubleCoset_iff (H.inv_mem hi)]

end MonoidHom
