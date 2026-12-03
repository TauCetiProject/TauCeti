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

`MonoidHom.twistedConjugate_mul_mem_doubleCoset_iff` shows that the twisted conjugates
by `g * i` and `g` belong to the same `I`-double coset if both `i` and `σ i` lie in `I`.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- Right multiplication of the conjugating element by `i ∈ I` preserves membership
in any `I`-double coset when `σ i` also lies in `I`. -/
theorem twistedConjugate_mul_mem_doubleCoset_iff {σ : G →* G} {I : Subgroup G}
    {i : G} (hi : i ∈ I) (hσi : σ i ∈ I) (b w g : G) :
    σ.twistedConjugate b (g * i) ∈ DoubleCoset.doubleCoset w I I ↔
      σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I := by
  rw [twistedConjugate_mul, DoubleCoset.mul_mem_doubleCoset_iff_right hσi,
    DoubleCoset.mul_mem_doubleCoset_iff (I.inv_mem hi)]

end MonoidHom
