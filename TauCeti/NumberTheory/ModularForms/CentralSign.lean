/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# The central sign of a weight

For a newform of even weight `k ≥ 2` the central critical point is `h = k / 2`. The sign
`ε = (-1) ^ (h - 1)` selects the complex-conjugation eigenline on which Kato's zeta elements,
specialized at the central character, can be nonzero: Kato's zeta morphism sends `c γ` to
`-(-1) ^ h` times the class of `γ`, so the classes depend only on the `ε`-component of `γ`.
This file defines `TauCeti.centralSign k = (-1) ^ (k / 2 - 1)` as a total function of a natural
number `k`, with truncated division and subtraction, and records its arithmetic.

* Its square is `1` for every `k`, so in any ring `ε` is a square root of `1`
  (`TauCeti.intCast_centralSign_mul_self`). Hence, for an involution `c` of a module over a
  commutative ring in which `2` is invertible, `Module.End.eigenProjOfInvolutive` with `μ = ε`
  is the projection `v ↦ ½ (v + ε c v)` onto the `ε`-eigenspace of `c`. That projection fixes the
  `ε`-eigenspace, kills the `-ε`-eigenspace, and adds up with the `-ε`-projection to the
  identity. In characteristic zero, for instance on the `p`-adic realization of a newform at
  every prime `p` including `p = 2`, the division by `2` is legitimate; the projection need not
  preserve an integral lattice when `2` is not a unit.
* For `k ≥ 2`, `ε · (-1) ^ h = -1` (`TauCeti.centralSign_mul_neg_one_pow`): the sign attached to
  the weight and the value `(-1) ^ h` of the central character at `-1` always multiply to `-1`.
  This fails at the boundary `k = 0`, where both factors are `1`.
* For `k ≥ 2`, raising the weight by `2` flips the sign, and raising it by `4` preserves it.
  The sign is `1` in weight `2` and `-1` in weight `4`; in particular it is not `(-1) ^ (k - 1)`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), Theorem 12.5(1).
* A. Burungale and Y. Tian, *p-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin*,
  Invent. Math. 220 (2020), proof of Theorem 3.1.
-/

public section

namespace TauCeti

/-- The **central sign** `(-1) ^ (k / 2 - 1)` of the weight `k`, with truncated division and
subtraction. For even `k ≥ 2` it is `(-1) ^ (h - 1)` at the central point `h = k / 2`; it selects
the complex-conjugation eigenline on which the central specialization of Kato's zeta elements of a
weight `k` newform can be nonzero. -/
def centralSign (k : ℕ) : ℤ := (-1) ^ (k / 2 - 1)

theorem centralSign_def (k : ℕ) : centralSign k = (-1) ^ (k / 2 - 1) := (rfl)

/-- The central sign is a sign. -/
theorem centralSign_eq_one_or_eq_neg_one (k : ℕ) : centralSign k = 1 ∨ centralSign k = -1 := by
  rw [centralSign_def]
  exact neg_one_pow_eq_or ℤ _

/-- The square of the central sign is `1`, for every natural number `k`. -/
@[simp]
theorem centralSign_mul_self (k : ℕ) : centralSign k * centralSign k = 1 := by
  simp [centralSign_def, ← mul_pow]

/-- In any ring, the central sign is a square root of `1`. This is the hypothesis under which
`Module.End.eigenProjOfInvolutive` projects onto its eigenspace. -/
@[simp]
theorem intCast_centralSign_mul_self {R : Type*} [NonAssocRing R] (k : ℕ) :
    (centralSign k : R) * centralSign k = 1 := by
  rw [← Int.cast_mul, centralSign_mul_self, Int.cast_one]

/-- At the central point `h ≠ 0` of the weight `2 h`, the central sign is `-(-1) ^ h`. -/
theorem centralSign_two_mul {h : ℕ} (hh : h ≠ 0) : centralSign (2 * h) = -(-1) ^ h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
  simp [centralSign_def, pow_succ]

/-- For `k ≥ 2`, the central sign times `(-1) ^ (k / 2)` is `-1`. At `k = 0` both factors are `1`,
so the hypothesis cannot be dropped. -/
theorem centralSign_mul_neg_one_pow {k : ℕ} (hk : 2 ≤ k) : centralSign k * (-1) ^ (k / 2) = -1 := by
  obtain ⟨m, hm⟩ : ∃ m, k / 2 = m + 1 := ⟨k / 2 - 1, by omega⟩
  simp [centralSign_def, hm, pow_succ, ← mul_pow]

/-- For `k ≥ 2`, raising the weight by `2` changes the central sign. -/
theorem centralSign_add_two {k : ℕ} (hk : 2 ≤ k) : centralSign (k + 2) = -centralSign k := by
  obtain ⟨m, hm⟩ : ∃ m, k / 2 = m + 1 := ⟨k / 2 - 1, by omega⟩
  have hm2 : (k + 2) / 2 = m + 2 := by omega
  simp [centralSign_def, hm, hm2, pow_succ]

/-- For `k ≥ 2`, raising the weight by `4` preserves the central sign. At `k = 0` it does not:
the sign is `1` in weight `0` and `-1` in weight `4`. -/
theorem centralSign_add_four {k : ℕ} (hk : 2 ≤ k) : centralSign (k + 4) = centralSign k := by
  rw [show k + 4 = k + 2 + 2 by rfl, centralSign_add_two (by omega), centralSign_add_two hk,
    neg_neg]

/-- The central sign in weight `2` is `1`. -/
@[simp]
theorem centralSign_two : centralSign 2 = 1 := by
  simp [centralSign_def]

/-- The central sign in weight `4` is `-1`. -/
@[simp]
theorem centralSign_four : centralSign 4 = -1 := by
  simp [centralSign_def]

end TauCeti
