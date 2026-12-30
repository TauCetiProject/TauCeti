/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.Free

/-!
# The centralizer of a group of permutations

A permutation commuting with every element of a transitive group of permutations, and fixing one
letter, is the identity: transitivity carries the fixed letter to any other letter, and the
commutation then makes the permutation fix that letter too. So the centralizer of a transitive
group of permutations, acting on the letters by evaluation, acts freely, and its order divides the
number of letters.

For a group `G` acting on `Ω`, the centralizer in `Equiv.Perm Ω` of the image
`Set.range (MulAction.toPermHom G Ω)` of `G` consists of the equivariant permutations of `Ω`, so
its action commutes with that of `G`, and the image of a second group acting on `Ω` lies in it
exactly when the two actions commute.

## Main results

* `Subgroup.eq_one_of_mem_centralizer_of_apply_eq`: a permutation commuting with a transitive group
  of permutations and fixing a letter is the identity.
* `Subgroup.card_centralizer_dvd`: the `Nat.card` of that centralizer divides the `Nat.card` of
  the letters.
* `MulAction.mem_centralizer_range_toPermHom_iff`: a permutation centralizes the image of
  an action exactly when it is equivariant.
* `MulAction.range_toPermHom_le_centralizer_range_toPermHom_iff`: the image of a second
  group lies in the centralizer exactly when the two actions commute.
* `MulAction.smulCommClass_centralizer_range_toPermHom_right`,
  `MulAction.smulCommClass_centralizer_range_toPermHom_left`: the actions of a group and
  of the centralizer of its image in the permutations commute.
* `Equiv.Perm.center_eq_bot`: the permutations of at least three letters have trivial centre.
* `Equiv.Perm.not_isNilpotent`: the permutations of at least three letters are not a nilpotent
  group.

The counting step is `MulAction.natCard_dvd_natCard_of_isCancelSMul`: every orbit of a free action
is a copy of the acting group, so the order of the centralizer divides the number of letters.
-/

public section

namespace Subgroup

variable {α : Type*}

/-- A permutation commuting with a transitive group of permutations and fixing one letter is the
identity: transitivity moves the fixed letter to any other letter, where commutation forces it to
be fixed as well. -/
theorem eq_one_of_mem_centralizer_of_apply_eq
    {G : Subgroup (Equiv.Perm α)} (hG : MulAction.IsPretransitive G α)
    {τ : Equiv.Perm α} (hτ : τ ∈ centralizer (G : Set (Equiv.Perm α)))
    {i : α} (hi : τ i = i) : τ = 1 :=
  have := hG
  congrArg Subtype.val (isCancelSMul_iff_eq_one_of_smul_eq.mp inferInstance ⟨τ, hτ⟩ i hi)

/-- **The order of the centralizer of a transitive group of permutations divides the number of
letters**, the centralizer acting freely on them. Since `Nat.card` is `0` on an infinite type,
this bounds the order of the centralizer only on a finite set of letters. -/
theorem card_centralizer_dvd
    {G : Subgroup (Equiv.Perm α)} (hG : MulAction.IsPretransitive G α) :
    Nat.card (centralizer (G : Set (Equiv.Perm α))) ∣ Nat.card α :=
  have := hG
  MulAction.natCard_dvd_natCard_of_isCancelSMul

end Subgroup

namespace MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- A permutation centralizes the image of a group action exactly when it is equivariant. -/
@[simp]
theorem mem_centralizer_range_toPermHom_iff {σ : Equiv.Perm Ω} :
    σ ∈ Subgroup.centralizer (Set.range (toPermHom G Ω)) ↔
      ∀ (g : G) (x : Ω), σ (g • x) = g • σ x := by
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun g ↦ by simp [Equiv.ext_iff, eq_comm]

/-- The actions of a group and of the centralizer of its image in the permutations commute. -/
instance smulCommClass_centralizer_range_toPermHom_right :
    SMulCommClass G (Subgroup.centralizer (Set.range (toPermHom G Ω))) Ω where
  smul_comm g c a := (mem_centralizer_range_toPermHom_iff.mp c.property g a).symm

/-- The actions of the centralizer of the image of a group in the permutations and of the group
commute. -/
instance smulCommClass_centralizer_range_toPermHom_left :
    SMulCommClass (Subgroup.centralizer (Set.range (toPermHom G Ω))) G Ω :=
  .symm G (Subgroup.centralizer (Set.range (toPermHom G Ω))) Ω

/-- The image of a group `N` in the permutations centralizes the image of `G` exactly when the
actions of `G` and `N` commute. -/
theorem range_toPermHom_le_centralizer_range_toPermHom_iff {N : Type*} [Group N] [MulAction N Ω] :
    (toPermHom N Ω).range ≤ Subgroup.centralizer (Set.range (toPermHom G Ω)) ↔
      SMulCommClass G N Ω := by
  refine ⟨fun h ↦ ⟨fun g n x ↦ ?_⟩, fun _ ↦ ?_⟩
  · exact (mem_centralizer_range_toPermHom_iff.mp (h ⟨n, rfl⟩) g x).symm
  · rintro _ ⟨n, rfl⟩
    exact mem_centralizer_range_toPermHom_iff.mpr fun g x ↦ (smul_comm g n x).symm

end MulAction

namespace Equiv.Perm

/-- **The permutations of at least three letters have trivial centre.** A permutation `g` moving
a letter `a` does not commute with the transposition of `g a` and a third letter. -/
theorem center_eq_bot {α : Type*} (hα : 3 ≤ Cardinal.mk α) : Subgroup.center (Perm α) = ⊥ := by
  classical
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦
    Equiv.ext fun a ↦ by_contra fun (ha : g a ≠ a) ↦ ?_
  obtain ⟨c, hca, hcg⟩ := Cardinal.exists_ne_ne_of_three_le hα a (g a)
  -- `swap (g a) c * g` sends `a` to `c`, but `g * swap (g a) c` sends it to `g a`.
  have h := congr($(Subgroup.mem_center_iff.mp hg (swap (g a) c)) a)
  rw [mul_apply, mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm ha) hca.symm] at h
  exact hcg h

/-- **The permutations of at least three letters are not a nilpotent group**, since their centre is
trivial. -/
theorem not_isNilpotent {α : Type*} (hα : 3 ≤ Cardinal.mk α) : ¬ Group.IsNilpotent (Perm α) := by
  intro _
  have : Nontrivial α := Cardinal.one_lt_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hα)
  exact Group.IsNilpotent.center_ne_bot (Perm α) (center_eq_bot hα)

end Equiv.Perm
