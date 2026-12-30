/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Embedding residue and quotient pairs into the natural numbers

`Nat.residueQuotientEmbedding p` sends a residue `i : Fin p` and a quotient `x` to
`i.val + p * x`. For positive `p` this is the inverse of `Nat.divModEquiv p` with the
coordinates reordered. For `p = 0` its domain is empty.
-/

public section

namespace Nat

/-- Recover a natural number from its residue and quotient, with empty domain at modulus zero. -/
def residueQuotientEmbedding (p : ℕ) : (Σ _ : Fin p, ℕ) ↪ ℕ where
  toFun a := a.1.val + p * a.2
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    dsimp only at h
    let : NeZero p := ⟨i.pos.ne'⟩
    have h' : (p.divModEquiv).symm (x, i) = (p.divModEquiv).symm (y, j) := by
      simpa only [Nat.divModEquiv_symm_apply, Nat.mul_comm p, Nat.add_comm] using h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((p.divModEquiv).symm.injective h')
    rfl

/-- The value encoded by residue `i` and quotient `x` modulo `p`. -/
@[simp] theorem residueQuotientEmbedding_apply {p : ℕ} (i : Fin p) (x : ℕ) :
    p.residueQuotientEmbedding ⟨i, x⟩ = i.val + p * x := (rfl)

end Nat
