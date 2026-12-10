/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Equiv.Defs

/-!
# Pairs of natural numbers with a given integer difference

For an integer `n`, the pairs `(a, b)` of natural numbers with `a - b = n` in `ℤ` are the pairs
`(k + n⁺, k + n⁻)`, `k : ℕ`, where `n⁺ = n.toNat` and `n⁻ = (-n).toNat`. The index `k` is
`min a b`. This is the reindexing of a double series over `ℕ × ℕ` by the difference of the two
indices, as in the Cauchy product of a Laurent series.

## Main definitions

* `Int.subNatNatFiberEquiv n`: the equivalence between `ℕ` and the pairs `(a, b)` with `a - b = n`.
-/

public section

namespace Int

/-- The pairs `(a, b)` of natural numbers with integer difference `a - b = n` are the pairs
`(k + n.toNat, k + (-n).toNat)`, indexed by `k = min a b`. -/
def subNatNatFiberEquiv (n : ℤ) : ℕ ≃ ((fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) ⁻¹' {n}) where
  toFun k := ⟨(k + n.toNat, k + (-n).toNat), by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    omega⟩
  invFun p := min p.val.1 p.val.2
  left_inv k := by dsimp; omega
  right_inv p := by
    have hp : (p.val.1 : ℤ) - p.val.2 = n := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using p.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

/-- The `k`-th pair with integer difference `n` is `(k + n.toNat, k + (-n).toNat)`. -/
@[simp, grind =]
theorem subNatNatFiberEquiv_apply (n : ℤ) (k : ℕ) :
    (subNatNatFiberEquiv n k : ℕ × ℕ) = (k + n.toNat, k + (-n).toNat) :=
  (rfl)

/-- The index of a pair with integer difference `n` is the smaller of its two entries. -/
@[simp, grind =]
theorem subNatNatFiberEquiv_symm_apply (n : ℤ)
    (p : ((fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) ⁻¹' {n})) :
    (subNatNatFiberEquiv n).symm p = min p.val.1 p.val.2 :=
  (rfl)

end Int
