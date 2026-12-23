/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.WittVector.Big.RestrictionKernel
import TauCeti.RingTheory.WittVector.Big.Teichmuller

/-!
# Checks for the kernel of restriction of big Witt vectors

Removing the even indices from `{1, 2, 3, 4}` leaves `{1, 3}`: the index `2` itself is removed.
Over `ℤ`, the vector `V_2(τ(1))` restricts to zero on `{1, 3}` and lies in the image of `V_2`,
whereas `τ(1)` does not. Removing the multiples of `1` leaves the empty truncation set, in
accordance with the surjectivity of `V_1`. For `S = {1, …, re}` with `e ≠ 0`, the source of `V_e` is
`W_{{1, …, r}}(R)`.
-/

open TauCeti BigWitt BigWittVector

example (m : ℕ) : m ∈ (TruncationSet.Ioc 4).withoutMultiples {2} ↔ m = 1 ∨ m = 3 := by
  simp only [TruncationSet.mem_withoutMultiples, TruncationSet.mem_Ioc, Set.mem_singleton_iff,
    forall_eq]
  omega

example : restrict ((TruncationSet.Ioc 4).withoutMultiples_le {2})
    (verschiebung 2 (teichmuller _ (1 : ℤ))) = 0 := by
  rw [← RingHom.mem_ker, ker_restrict_withoutMultiples_singleton]
  exact verschiebung_mem_verschiebungIdeal 2 _

example : teichmuller (TruncationSet.Ioc 4) (1 : ℤ) ∉
    verschiebungIdeal (TruncationSet.Ioc 4) ℤ 2 := fun h ↦ by
  simpa using mem_verschiebungIdeal_iff_coeff.1 h 1 (by decide)

example (S : TruncationSet) : S.withoutMultiples {1} = ⊥ :=
  TruncationSet.withoutMultiples_eq_bot rfl

example (r : ℕ) {e : ℕ} (he : 0 < e) :
    TruncationSet.Ioc (r * e) / e = TruncationSet.Ioc r := by
  rw [TruncationSet.Ioc_div, Nat.mul_div_cancel r he]

example (R : Type*) [CommRing R] (x : BigWittVector (TruncationSet.Ioc 4) R) :
    quotientVerschiebungIdealEquiv (TruncationSet.Ioc 4) R 2 (Ideal.Quotient.mk _ x) =
      restrict ((TruncationSet.Ioc 4).withoutMultiples_le {2}) x := by
  simp
