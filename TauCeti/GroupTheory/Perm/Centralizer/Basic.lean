/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The centralizer of a group of permutations

A permutation commuting with every element of a transitive group of permutations, and fixing one
letter, is the identity: transitivity carries the fixed letter to any other letter, and the
commutation then makes the permutation fix that letter too. So the centralizer of a transitive
group of permutations, acting on the letters by evaluation, acts freely, and its order divides the
number of letters.

More generally, let a group `G` act on `Ω`. The centralizer in `Equiv.Perm Ω` of the image
`Set.range (MulAction.toPermHom G Ω)` of `G` consists of the equivariant permutations of `Ω`. Its
orbit through a point `a` is the set of points with the same stabilizer in `G` as `a`. So this
centralizer is transitive when `G` acts freely, and for a faithful action only then.

A subgroup `H` of `Equiv.Perm Ω` is the image of its own action
(`Subgroup.range_coe_mulActionToPermHom`), so for `G = H` these are statements about the
centralizer of `H`.

## Main results

* `Subgroup.eq_one_of_mem_centralizer_of_apply_eq`: a permutation commuting with a transitive group
  of permutations and fixing a letter is the identity.
* `Subgroup.card_centralizer_dvd`: the `Nat.card` of that centralizer divides the `Nat.card` of
  the letters.
* `Subgroup.range_mulActionToPermHom`, `Subgroup.range_coe_mulActionToPermHom`: a group of
  permutations is the image of its own action.
* `TauCeti.MulAction.mem_centralizer_range_toPermHom_iff`: a permutation centralizes the image of
  an action exactly when it is equivariant.
* `TauCeti.MulAction.orbit_centralizer_range_toPermHom_eq_setOf_stabilizer_eq`: the orbit of `a`
  under the centralizer of the image of an action is the set of points with the same stabilizer
  as `a`.
* `TauCeti.MulAction.isPretransitive_centralizer_range_toPermHom_of_isCancelSMul`,
  `TauCeti.MulAction.isPretransitive_centralizer_range_toPermHom_iff`: the centralizer of the image
  of a free action is transitive, and for a faithful action the centralizer is transitive exactly
  when the action is free.
* `Equiv.Perm.center_eq_bot`: the permutations of at least three letters have trivial centre.

The counting step is `MulAction.natCard_dvd_natCard_of_isCancelSMul`: every orbit of a free action
is a copy of the acting group, so the order of the centralizer divides the number of letters.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Lemma 4.2A and Theorem 4.2A, pp. 108-109.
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

/-- A group of permutations is the image of its own action, as a set of permutations. Rewriting
with this lemma turns a statement about the centralizer of `Set.range (MulAction.toPermHom H α)`
into one about the centralizer of `H`. -/
@[simp]
theorem range_coe_mulActionToPermHom (H : Subgroup (Equiv.Perm α)) :
    Set.range (MulAction.toPermHom H α) = H :=
  Set.ext fun σ ↦ ⟨fun ⟨h, hσ⟩ ↦ hσ ▸ h.property, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩

/-- A group of permutations is the image of its own action. -/
@[simp]
theorem range_mulActionToPermHom (H : Subgroup (Equiv.Perm α)) :
    (MulAction.toPermHom H α).range = H :=
  SetLike.coe_injective ((MonoidHom.coe_range _).trans H.range_coe_mulActionToPermHom)

end Subgroup

namespace TauCeti.MulAction

open _root_.MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- A permutation centralizes the image of a group action exactly when it is equivariant. -/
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

variable (G) in
/-- The orbit of a point under the centralizer of the image of a group action consists of the
points with the same stabilizer. -/
theorem orbit_centralizer_range_toPermHom_eq_setOf_stabilizer_eq (a : Ω) :
    orbit (Subgroup.centralizer (Set.range (toPermHom G Ω))) a =
      {b | stabilizer G b = stabilizer G a} := by
  ext b
  rw [mem_orbit_iff, Set.mem_ofPred_eq, eq_comm (a := stabilizer G b),
    ← exists_perm_map_smul_apply_eq_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, mem_centralizer_range_toPermHom_iff.mp c.property, hc⟩,
    fun ⟨σ, hσ, hσa⟩ ↦ ⟨⟨σ, mem_centralizer_range_toPermHom_iff.mpr hσ⟩, hσa⟩⟩

variable (G) in
/-- The centralizer of the image of a free action is transitive. -/
theorem isPretransitive_centralizer_range_toPermHom_of_isCancelSMul [IsCancelSMul G Ω] :
    IsPretransitive (Subgroup.centralizer (Set.range (toPermHom G Ω))) Ω :=
  ⟨fun a b ↦ mem_orbit_iff.mp <| by
    rw [orbit_centralizer_range_toPermHom_eq_setOf_stabilizer_eq, Set.mem_ofPred_eq,
      IsCancelSMul.stabilizer_eq_bot, IsCancelSMul.stabilizer_eq_bot]⟩

/-- The centralizer of the image of a faithful action is transitive exactly when the action is
free. -/
@[simp]
theorem isPretransitive_centralizer_range_toPermHom_iff [FaithfulSMul G Ω] :
    IsPretransitive (Subgroup.centralizer (Set.range (toPermHom G Ω))) Ω ↔ IsCancelSMul G Ω :=
  ⟨fun _ ↦ isCancelSMul_of_smulCommClass_of_isPretransitive
      (Subgroup.centralizer (Set.range (toPermHom G Ω))),
    fun _ ↦ isPretransitive_centralizer_range_toPermHom_of_isCancelSMul G⟩

end TauCeti.MulAction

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

end Equiv.Perm
