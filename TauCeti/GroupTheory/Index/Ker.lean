/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm

/-!
# Indices of kernels

The kernel of a homomorphism `f : G →* H` has index dividing `Nat.card H`, since the quotient by
the kernel embeds in `H` (when `H` is infinite, `Nat.card H = 0` and this says nothing). For a
permutation representation on a finite type `α`, the index of the kernel therefore divides
`(Nat.card α)!`. For a surjective homomorphism out of a finite group every fibre has the size of
the kernel, which counts the preimage of any finite set.

## Main results

* `MonoidHom.index_ker_dvd_card`: the kernel of `f : G →* H` has index dividing `Nat.card H`.
* `MonoidHom.index_ker_dvd_factorial`: the kernel of `f : G →* Equiv.Perm α` has index dividing
  `(Nat.card α)!`.
* `MonoidHom.card_filter_mem_mul_card_eq_of_surjective`: for a surjective `f : G →* H` out of a
  finite group, the preimage of `S : Finset H` has `#{g | f g ∈ S} * Nat.card H = #S * Nat.card G`
  elements, since every fibre has the size of the kernel.
-/

public section

namespace MonoidHom

/-- The kernel of a homomorphism `f : G →* H` has index dividing `Nat.card H`; this is only
informative for finite `H`, as `Nat.card H = 0` otherwise. -/
theorem index_ker_dvd_card {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f.ker.index ∣ Nat.card H := by
  rw [Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

/-- The kernel of a permutation representation on a finite type `α` has index dividing
`(Nat.card α)!`. -/
theorem index_ker_dvd_factorial {G α : Type*} [Group G] [Finite α] (f : G →* Equiv.Perm α) :
    f.ker.index ∣ (Nat.card α).factorial := by
  rw [← Nat.card_perm]
  exact f.index_ker_dvd_card

open Finset in
/-- For a surjective homomorphism `f : G →* H` out of a finite group every fibre has the size of
the kernel, so the preimage of a finite set `S` satisfies
`#{g | f g ∈ S} * Nat.card H = #S * Nat.card G`. -/
@[to_additive card_filter_mem_mul_card_eq_of_surjective
  /-- For a surjective homomorphism `f : G →+ H` out of a finite group every fibre has the size
  of the kernel, so the preimage of a finite set `S` satisfies
  `#{g | f g ∈ S} * Nat.card H = #S * Nat.card G`. -/]
theorem card_filter_mem_mul_card_eq_of_surjective {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {f : G →* H} (hf : Function.Surjective f) (S : Finset H) :
    #{g | f g ∈ S} * Nat.card H = #S * Nat.card G := by
  have hfib (y : H) : #{g | f g = y} = Nat.card f.ker := by
    rw [card_fiber_eq_of_mem_range f (hf y) ⟨1, map_one f⟩, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ f.mem_ker.symm)
  have hS : ∀ y ∈ S, #{g ∈ {g | f g ∈ S} | f g = y} = Nat.card f.ker := fun y hy ↦ by
    rw [filter_filter, ← hfib y]
    exact congrArg card (filter_congr fun g _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩)
  rw [card_eq_sum_card_fiberwise (f := f) (t := S) fun g hg ↦ by simpa using hg,
    sum_congr rfl hS, sum_const, smul_eq_mul, mul_assoc,
    Subgroup.card_ker_mul_card_of_surjective hf]

end MonoidHom
