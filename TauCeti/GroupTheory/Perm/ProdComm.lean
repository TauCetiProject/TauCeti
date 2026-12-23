/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of the exchange of coordinates

The exchange of the two coordinates of `α × α` fixes the diagonal and is a product of
`n (n - 1) / 2` disjoint transpositions, where `n` is the cardinality of `α`. So its sign is
`(-1) ^ (n (n - 1) / 2)` (`Equiv.Perm.sign_prodComm`).
-/

public section

namespace Equiv.Perm

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **The sign of the exchange of the two coordinates of `α × α`** is `(-1) ^ (n (n - 1) / 2)`,
where `n` is the cardinality of `α`. -/
theorem sign_prodComm :
    sign (Equiv.prodComm α α) = (-1) ^ (Fintype.card α * (Fintype.card α - 1) / 2) := by
  -- The fixed points are the points of the diagonal.
  have hfix : Fintype.card (Function.fixedPoints (Equiv.prodComm α α)) = Fintype.card α := by
    refine Fintype.card_congr (Equiv.ofBijective (fun p ↦ p.val.1) ⟨fun p q h ↦ ?_, fun a ↦
      ⟨⟨(a, a), Equiv.prodComm_apply ..⟩, rfl⟩⟩)
    have hp := Prod.ext_iff.mp p.property
    have hq := Prod.ext_iff.mp q.property
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hp hq
    exact Subtype.ext (Prod.ext h (hp.1.trans (h.trans hq.2)))
  rw [sign_of_pow_two_eq_one (Equiv.ext fun _ ↦ by simp [sq]), hfix, Fintype.card_prod,
    Nat.mul_sub_one]

end Equiv.Perm
