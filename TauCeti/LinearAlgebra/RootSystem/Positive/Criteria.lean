/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.IsValuedIn
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Criteria for the positivity of a root

Two sufficient conditions for a root to be positive with respect to a base `b` of a root pairing
over a ring of characteristic zero.

## Main results

* `RootPairing.Base.isPos_of_height_reflectionPerm_self_le`: a root at least as high as its negative
  is positive.
* `RootPairing.Base.isPos_of_forall_pairingIn_nonneg`: for a finite crystallographic root pairing, a
  root pairing nonnegatively with every simple coroot is positive.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] (b : P.Base)

/-- A root at least as high as its negative is positive. -/
theorem isPos_of_height_reflectionPerm_self_le {i : ι}
    (h : b.height (P.reflectionPerm i i) ≤ b.height i) : b.IsPos i := by
  let := P.indexNeg
  have h' := b.height_reflectionPerm_self i
  rw [indexNeg_neg] at h'
  exact b.isPos_iff'.mpr (by omega)

/-- **A dominant root is positive**: a root pairing nonnegatively with every simple coroot is a
positive root. -/
theorem isPos_of_forall_pairingIn_nonneg [Finite ι] [P.IsCrystallographic] {i : ι}
    (h : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k) : b.IsPos i := by
  -- were `-α` positive, `⟨-α, α^∨⟩ = -2` would be a natural combination of the `⟨αₖ, α^∨⟩`, which
  -- are nonnegative since the `⟨α, αₖ^∨⟩` are
  by_contra hi
  let := P.indexNeg
  obtain ⟨g, -, hg⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b _).mpr ((IsPos.neg_iff_not b i).mpr hi))
  have hgz : P.root (-i) = ∑ k ∈ b.support, (g k : ℤ) • P.root k := by simpa using hg
  have h2 := pairingIn_eq_sum_of_root_eq_sum hgz i
  have hneg : P.pairingIn ℤ (-i) i = -2 := by
    rw [indexNeg_neg, pairingIn_reflectionPerm_self_left, pairingIn_same]
  have hnn : 0 ≤ ∑ k ∈ b.support, (g k : ℤ) * P.pairingIn ℤ k i :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (by positivity)
      (not_lt.mp fun hlt ↦ (h k hk).not_gt ((P.pairingIn_lt_zero_iff ℤ).mp hlt))
  omega

end RootPairing.Base
