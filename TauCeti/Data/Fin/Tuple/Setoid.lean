/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Data.Setoid.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Equality patterns of pairs of tuples

The equality pattern of a pair of tuples `a : Fin k → β` and `b : Fin l → β` is the set partition
`Setoid.ker (Fin.append a b)` of `Fin (k + l)`: two positions lie in one block when the entries
there are equal. A partition is the pattern of some pair of tuples with values in `Fin n` exactly
when it has at most `n` blocks, and relabelling both tuples by one permutation of the values keeps
their pattern.

## Main declarations

* `TauCeti.exists_ker_append_eq_iff`: a partition of `Fin (k + l)` is the equality pattern of
  some pair of tuples with values in `Fin n` exactly when it has at most `n` blocks.
* `Equiv.Perm.ker_append_comp`: relabelling both tuples by the same permutation does not change
  their equality pattern.
-/

public section

namespace TauCeti

/-- A set partition `γ` of `Fin (k + l)` is the equality pattern of some pair of an input tuple
and an output tuple with values in `Fin n` exactly when `γ` has at most `n` blocks. -/
theorem exists_ker_append_eq_iff {n k l : ℕ} {γ : Setoid (Fin (k + l))} :
    (∃ (a : Fin k → Fin n) (b : Fin l → Fin n), Setoid.ker (Fin.append a b) = γ) ↔
      Nat.card (Quotient γ) ≤ n := by
  have h := Setoid.exists_ker_eq_iff_card_quotient_le (β := Fin n) (r := γ)
  rw [Nat.card_fin] at h
  simp only [← h, (Fin.appendEquiv k l).surjective.exists (p := fun c ↦ Setoid.ker c = γ),
    Prod.exists, Fin.appendEquiv, Equiv.coe_fn_mk]

end TauCeti

namespace Equiv.Perm

/-- Relabelling both tuples by the same permutation does not change their equality pattern. -/
@[simp]
theorem ker_append_comp {β : Type*} {k l : ℕ} (σ : Equiv.Perm β) (a : Fin k → β)
    (b : Fin l → β) :
    Setoid.ker (Fin.append (σ ∘ a) (σ ∘ b)) = Setoid.ker (Fin.append a b) := by
  rw [← Fin.comp_append, eq_comm, Setoid.ker_eq_ker_iff_exists_perm_comp_eq]
  exact ⟨σ, rfl⟩

end Equiv.Perm
