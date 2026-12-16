/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Distinct roots from their pairing

A root pairs to `2` with its own coroot, so two roots whose pairing is `-1` are distinct as soon
as `2 ≠ -1`, that is, as soon as `3 ≠ 0` in the coefficient ring.

## Main results

* `RootPairing.ne_of_pairing_eq_neg_one`: roots with `⟨αᵢ, αⱼ^∨⟩ = -1` are distinct when `3 ≠ 0`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

variable {P} in
/-- **Roots with pairing `-1` are distinct**: a root pairs to `2` with its own coroot, and
`2 ≠ -1` when `3 ≠ 0`. -/
theorem ne_of_pairing_eq_neg_one [NeZero (3 : R)] {i j : ι} (h : P.pairing i j = -1) : i ≠ j := by
  rintro rfl
  rw [pairing_same] at h
  exact NeZero.ne (3 : R) (by linear_combination h)

end RootPairing
