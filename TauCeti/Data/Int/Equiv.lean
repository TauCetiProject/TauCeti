/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.SplitIfs

/-!
# Parity reindexing of integer pairs

`TauCeti.parityEquivProd` partitions `ℤ × ℤ` by the parity of the sum of the coordinates.
The two copies of `ℤ × ℤ` parametrize the even and odd parts by sum and difference.
This reindexes double sums by sum and difference, as in Watson's theta identities.

The equivalence is adapted from `parityEquivProd` in
`DLMF/Theta/Identities/AdditionAndLanden.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).
-/

public section

namespace TauCeti

/-- The parity splitting `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ`, sending `(j, k)` on the left to
`(j + k, j − k)` and on the right to `(j + k + 1, j − k)`. -/
def parityEquivProd : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨j, k⟩ | ⟨j, k⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    · simp only [Sum.inl.injEq, Prod.mk.injEq]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs
    · simp only [Sum.elim_inl, Prod.mk.injEq]; omega
    · simp only [Sum.elim_inr, Prod.mk.injEq]; omega

/-- The left copy parametrizes pairs whose coordinate sum is even. -/
@[simp]
theorem parityEquivProd_inl (p : ℤ × ℤ) :
    parityEquivProd (Sum.inl p) = (p.1 + p.2, p.1 - p.2) := (rfl)

/-- The right copy parametrizes pairs whose coordinate sum is odd. -/
@[simp]
theorem parityEquivProd_inr (p : ℤ × ℤ) :
    parityEquivProd (Sum.inr p) = (p.1 + p.2 + 1, p.1 - p.2) := (rfl)

/-- Recover the sum-and-difference coordinates, selecting the copy by parity. -/
theorem parityEquivProd_symm_apply (p : ℤ × ℤ) :
    parityEquivProd.symm p =
      if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2) := (rfl)

/-- Recover the left coordinates from a pair with even coordinate sum. -/
@[simp]
theorem parityEquivProd_symm_apply_even (j k : ℤ) :
    parityEquivProd.symm (j + k, j - k) = Sum.inl (j, k) := by
  rw [← parityEquivProd_inl (j, k), Equiv.symm_apply_apply]

/-- Recover the right coordinates from a pair with odd coordinate sum. -/
@[simp]
theorem parityEquivProd_symm_apply_odd (j k : ℤ) :
    parityEquivProd.symm (j + k + 1, j - k) = Sum.inr (j, k) := by
  rw [← parityEquivProd_inr (j, k), Equiv.symm_apply_apply]

end TauCeti
