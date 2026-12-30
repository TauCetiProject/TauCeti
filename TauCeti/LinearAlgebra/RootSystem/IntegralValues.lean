/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Dual.Divisibility

/-!
# The values of a root and of its coroot

For a root pairing over `ℤ`, the values of a root on the coweight lattice and the values of its
coroot on the weight lattice cannot all be even. Either family may be even on its own: the root of
`SL₂` and the coroot of `PGL₂` are divisible by two. The values of the coroot are all even exactly
when the coroot is divisible by two.

## Main results

* `RootPairing.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero`: an element of
  an additive group annihilated by all values of a root and of its coroot is zero.
* `RootPairing.exists_intCast_coroot'_ne_zero_iff`: some value of a coroot is nonzero in a ring `S`
  exactly when `2 ≠ 0` in `S` or the coroot is not divisible by two.
-/

public section

open Module

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)

/-- An element of an additive group is zero if it is annihilated by all values of a root and all
values of its coroot. These values cannot all be even, since the root and its coroot pair to
two. -/
theorem eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero
    {G : Type*} [AddGroup G] {a : G} (i : ι)
    (hroot : ∀ y, P.root' i y • a = 0) (hcoroot : ∀ x, P.coroot' i x • a = 0) : a = 0 := by
  by_cases h : ∀ y, 2 ∣ P.root' i y
  · obtain ⟨x, hx⟩ := (LinearMap.forall_dvd_apply_iff_exists_smul_eq
      (LinearMap.IsPerfPair.bijective_left P.toLinearMap)
      (IsRegular.of_ne_zero two_ne_zero).left).mp h
    have hone : P.coroot' i x = 1 := by
      have := P.root_coroot'_eq_pairing i i
      rw [P.pairing_same, ← hx, map_smul, smul_eq_mul] at this
      omega
    simpa [hone] using hcoroot x
  · push Not at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hy)
    have htwo : (2 : ℤ) • a = 0 := by simpa using hroot (P.coroot i)
    simpa [hk, add_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, htwo] using hroot y

/-- Let `S` be a nonzero ring. Some value of the coroot `α_i^∨` on the weight lattice is nonzero in
`S`, unless `2 = 0` in `S` and `α_i^∨` is divisible by two in the coweight lattice. -/
theorem exists_intCast_coroot'_ne_zero_iff {S : Type*} [Ring S] [Nontrivial S] (i : ι) :
    (∃ x, (P.coroot' i x : S) ≠ 0) ↔ (2 : S) ≠ 0 ∨ ¬ ∃ y, (2 : ℤ) • y = P.coroot i := by
  by_cases h2 : (2 : S) = 0
  · have : CharP S 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    -- `P.coroot' i x` is by definition the pairing of `x` with `P.coroot i`.
    have h : (∀ x, 2 ∣ P.coroot' i x) ↔ ∃ y, (2 : ℤ) • y = P.coroot i :=
      LinearMap.forall_dvd_apply_iff_exists_smul_eq
        (LinearMap.IsPerfPair.bijective_right P.toLinearMap) (IsRegular.of_ne_zero two_ne_zero).left
    simp only [← h, h2, ne_eq, not_true_eq_false, false_or, not_forall,
      CharP.intCast_eq_zero_iff S 2, Nat.cast_ofNat]
  · refine iff_of_true ⟨P.root i, ?_⟩ (Or.inl h2)
    rw [P.root_coroot'_eq_pairing, P.pairing_same, Int.cast_ofNat]
    exact h2

end RootPairing
