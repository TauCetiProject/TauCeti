/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Functions additive on nonzero products

A function `ℓ` from a monoid with zero to an additive monoid that satisfies
`ℓ (x * y) = ℓ x + ℓ y` for nonzero `x` and `y` and vanishes at `1` is a homomorphism from the
nonzero elements to the additive monoid. Logarithms are the typical example: a branch of a
logarithm is only defined on nonzero elements, and its junk value at `0` plays no role. For a
function additive on all products see `TauCeti.map_pow_eq_nsmul_of_map_mul_eq_add`.

## Main results

* `TauCeti.map_pow_of_map_mul`: such a function turns powers of nonzero elements into multiples.
* `TauCeti.map_inv_of_map_mul`: over a group with zero, it turns inverses into negatives.
* `TauCeti.map_zpow_of_map_mul`: over a group with zero, it turns integer powers into multiples.
-/

public section

namespace TauCeti

variable {M A : Type*} {ℓ : M → A}

/-- A function that is additive on nonzero products and vanishes at `1` turns powers of nonzero
elements into multiples. -/
theorem map_pow_of_map_mul [MonoidWithZero M] [NoZeroDivisors M] [AddMonoid A]
    (hmul : ∀ {x y : M}, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y) (hone : ℓ 1 = 0) {x : M}
    (hx : x ≠ 0) (n : ℕ) : ℓ (x ^ n) = n • ℓ x := by
  induction n with
  | zero => rw [pow_zero, hone, zero_nsmul]
  | succ n ih => rw [pow_succ, hmul (pow_ne_zero n hx) hx, ih, succ_nsmul]

variable [GroupWithZero M] [AddGroup A]

/-- A function that is additive on nonzero products and vanishes at `1` turns inverses of nonzero
elements into negatives. -/
theorem map_inv_of_map_mul (hmul : ∀ {x y : M}, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y)
    (hone : ℓ 1 = 0) {x : M} (hx : x ≠ 0) : ℓ x⁻¹ = -ℓ x := by
  have h := hmul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, hone] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- A function that is additive on nonzero products and vanishes at `1` turns integer powers of
nonzero elements into multiples. -/
theorem map_zpow_of_map_mul (hmul : ∀ {x y : M}, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y)
    (hone : ℓ 1 = 0) {x : M} (hx : x ≠ 0) (n : ℤ) : ℓ (x ^ n) = n • ℓ x := by
  rcases n.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, map_pow_of_map_mul hmul hone hx, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, map_inv_of_map_mul hmul hone (pow_ne_zero n hx),
      map_pow_of_map_mul hmul hone hx, neg_zsmul, natCast_zsmul]

end TauCeti
