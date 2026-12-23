/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Indices of kernels

The kernel of a homomorphism `f : G →* H` has index dividing `Nat.card H`, since the quotient by
the kernel embeds in `H` (when `H` is infinite, `Nat.card H = 0` and this says nothing). For a
permutation representation on a finite type `α`, the index of the kernel therefore divides
`(Nat.card α)!`.

## Main results

* `MonoidHom.index_ker_dvd_card`: the kernel of `f : G →* H` has index dividing `Nat.card H`.
* `MonoidHom.index_ker_dvd_card_of_injective`: the index divides the order of any group into
  which the target embeds, in particular two for a copy of `ℤˣ`.
* `MonoidHom.index_ker_dvd_factorial`: the kernel of `f : G →* Equiv.Perm α` has index dividing
  `(Nat.card α)!`.
-/

public section

namespace MonoidHom

/-- The kernel of a homomorphism `f : G →* H` has index dividing `Nat.card H`; this is only
informative for finite `H`, as `Nat.card H = 0` otherwise. -/
theorem index_ker_dvd_card {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f.ker.index ∣ Nat.card H := by
  rw [Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

/-- The kernel index divides the order of any group into which the target embeds. -/
theorem index_ker_dvd_card_of_injective {G H J : Type*} [Group G] [MulOneClass H] [Group J]
    (f : G →* H) (g : H →* J) (hg : Function.Injective g) : f.ker.index ∣ Nat.card J := by
  let : Monoid H := { ‹MulOneClass H›, hg.semigroup g (map_mul g) with }
  rw [← f.ker_comp_of_injective_of_monoid g hg]
  exact (g.comp f).index_ker_dvd_card

/-- The kernel of a permutation representation on a finite type `α` has index dividing
`(Nat.card α)!`. -/
theorem index_ker_dvd_factorial {G α : Type*} [Group G] [Finite α] (f : G →* Equiv.Perm α) :
    f.ker.index ∣ (Nat.card α).factorial := by
  rw [← Nat.card_perm]
  exact f.index_ker_dvd_card

end MonoidHom
