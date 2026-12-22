/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Data.Nat.GCD

/-!
# Roots in subgroups of finite index

Let `ℓ` be a natural number and `H` a subgroup of finite index of a group. An element of `H` which
has `ℓ ^ n`-th roots in the group for all `n` has `ℓ ^ n`-th roots in `H` for all `n`.
-/

public section

/-- Let `H` be a subgroup of finite index of a group. If `x ∈ H` has an `ℓ ^ n`-th root in the group
for each `n`, then it has an `ℓ ^ n`-th root in `H` for each `n`. -/
@[to_additive /-- Let `H` be a subgroup of finite index of an additive group. If `x ∈ H` is
divisible by `ℓ ^ n` in the group for each `n`, then it is divisible by `ℓ ^ n` in `H` for
each `n`. -/]
theorem Subgroup.exists_mem_pow_pow_eq {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    {ℓ : ℕ} {x : G} (hx : x ∈ H) (h : ∀ n : ℕ, ∃ y, y ^ ℓ ^ n = x) (n : ℕ) :
    ∃ y ∈ H, y ^ ℓ ^ n = x := by
  obtain ⟨y, hy⟩ := h (n + H.index)
  -- `y ^ ℓ ^ H.index` lies in `H`, because its powers with coprime exponents `c` and `ℓ ^ n` do.
  obtain ⟨m, hm0, hm, hym⟩ := exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite y
  obtain ⟨a, c, rfl, ha, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime hm0.ne' ℓ
  have h1 : (y ^ ℓ ^ H.index) ^ c ∈ H := by
    obtain ⟨k, hk⟩ := ha.trans (pow_dvd_pow ℓ hm)
    rw [← pow_mul, hk, mul_right_comm, pow_mul]
    exact H.pow_mem hym k
  have h2 : (y ^ ℓ ^ H.index) ^ ℓ ^ n = x := by rw [← pow_mul, ← pow_add, add_comm, hy]
  refine ⟨y ^ ℓ ^ H.index, ?_, h2⟩
  rw [← h2] at hx
  generalize y ^ ℓ ^ H.index = z at h1 hx ⊢
  have := H.mul_mem (H.zpow_mem h1 (c.gcdA (ℓ ^ n))) (H.zpow_mem hx (c.gcdB (ℓ ^ n)))
  rwa [← zpow_natCast z c, ← zpow_natCast z (ℓ ^ n), ← zpow_mul, ← zpow_mul, ← zpow_add,
    ← Nat.gcd_eq_gcd_ab, (hc.pow_right n).gcd_eq_one, Nat.cast_one, zpow_one] at this
