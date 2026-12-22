/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Defs
import TauCeti.Data.Int.Recursion
import TauCeti.Data.ZMod.Torsor

/-!
# Induction on `ℤ/N`

For `N ≠ 0`, every residue in `ZMod N` is reached from `0` by adding `1` finitely often, so a
property that holds at `0` and passes from `i` to `i + 1` holds everywhere (`ZMod.induction_on`).
In particular a sequence indexed by `ZMod N` that follows a recursion `z (i + 1) = G i (z i)` is
determined by its value at `0` (`ZMod.eq_of_forall_add_one`).

For every `N`, including `N = 0`, a property that holds at `0` and is invariant under adding `1`
holds everywhere (`ZMod.two_sided_induction_on`), and the recursion `g (i + 1) = g i + f i` has a
solution as soon as `f` sums to zero around the cycle when `N ≠ 0`
(`TauCeti.ZMod.exists_forall_add_one_eq_add`).
-/

public section

namespace ZMod

variable {N : ℕ}

section NeZero

variable [NeZero N]

/-- **Induction on `ℤ/N`.** For `N ≠ 0`, a property of residues that holds at `0` and passes from
`i` to `i + 1` holds at every residue. -/
@[elab_as_elim]
theorem induction_on {P : ZMod N → Prop} (i : ZMod N) (zero : P 0)
    (add_one : ∀ i, P i → P (i + 1)) : P i := by
  have key (n : ℕ) : P n := by
    induction n with
    | zero => simpa using zero
    | succ n ih => simpa using add_one _ ih
  simpa using key i.val

/-- A sequence indexed by `ℤ/N`, `N ≠ 0`, with `z (i + 1) = G i (z i)` is determined by `z 0`. -/
theorem eq_of_forall_add_one {α : Type*} {G : ZMod N → α → α} {z z' : ZMod N → α}
    (hz : ∀ i, G i (z i) = z (i + 1)) (hz' : ∀ i, G i (z' i) = z' (i + 1)) (h0 : z 0 = z' 0) :
    z = z' :=
  funext fun i ↦ i.induction_on h0 fun i ih ↦ by rw [← hz, ← hz', ih]

end NeZero

/-- **Two-sided induction on `ℤ/N`.** A property that holds at `0` and holds at `i + 1` exactly
when it holds at `i` holds everywhere. Unlike `ZMod.induction_on`, this includes `N = 0`. -/
theorem two_sided_induction_on {P : ZMod N → Prop} (i : ZMod N) (zero : P 0)
    (add_one_iff : ∀ i, P (i + 1) ↔ P i) : P i :=
  (TauCeti.eq_of_forall_vadd_one_eq (f := P)
    (fun j ↦ by rw [vadd_eq_add, add_comm, add_one_iff]) 0 i).mpr zero

end ZMod

namespace TauCeti.ZMod

/-- The recursion `g (i + 1) = g i + f i` on `ℤ/N` has a solution vanishing at `0` when `f` sums to
zero around the cycle. For `N = 0`, that is on `ℤ`, there is no condition on `f`. -/
theorem exists_forall_add_one_eq_add {N : ℕ} {M : Type*} [AddCommGroup M] (f : ZMod N → M)
    (hf : ∀ [NeZero N], ∑ i, f i = 0) :
    ∃ g : ZMod N → M, g 0 = 0 ∧ ∀ i, g (i + 1) = g i + f i := by
  obtain _ | N := N
  · exact Int.exists_forall_add_one_eq (fun i ↦ Equiv.addRight (f i)) 0
  · obtain ⟨z, hz⟩ := exists_forall_vadd_one_eq_add hf
    refine ⟨fun i ↦ z i - z 0, sub_self _, fun i ↦ ?_⟩
    have h := hz i
    rw [vadd_eq_add, add_comm (1 : ZMod _)] at h
    simp only [h, add_sub_right_comm]

end TauCeti.ZMod
