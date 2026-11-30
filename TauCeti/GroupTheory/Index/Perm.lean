/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm

/-!
# Kernels of permutation representations

A homomorphism from a group to the permutations of a finite type `α` has kernel of index
dividing `(Nat.card α)!`, since the quotient by the kernel embeds in `Equiv.Perm α`.

## Main results

* `MonoidHom.index_ker_dvd_factorial`: the kernel of `f : G →* Equiv.Perm α` has index dividing
  `(Nat.card α)!`.
-/

public section

namespace MonoidHom

/-- The kernel of a permutation representation on a finite type `α` has index dividing
`(Nat.card α)!`. -/
theorem index_ker_dvd_factorial {G α : Type*} [Group G] [Finite α] (f : G →* Equiv.Perm α) :
    f.ker.index ∣ (Nat.card α).factorial := by
  rw [Subgroup.index_ker, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end MonoidHom
