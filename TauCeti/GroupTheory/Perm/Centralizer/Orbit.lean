/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The orbits of the centralizer of a group action

Let a group `G` act on `Ω`. The centralizer in `Equiv.Perm Ω` of the image
`Set.range (MulAction.toPermHom G Ω)` of `G` consists of the equivariant permutations of `Ω`. Its
orbit through a point `a` is the set of points with the same stabilizer in `G` as `a`. So this
centralizer is transitive when `G` acts freely, and for a faithful action only then.

A subgroup `H` of `Equiv.Perm Ω` is the image of its own action
(`Subgroup.range_coe_mulActionToPermHom`), so for `G = H` these are statements about the
centralizer of `H`.

## Main results

* `TauCeti.MulAction.mem_centralizer_range_toPermHom_iff`: a permutation centralizes the image of
  an action exactly when it is equivariant.
* `TauCeti.MulAction.range_toPermHom_le_centralizer_range_toPermHom_iff`: the image of a second
  group lies in the centralizer exactly when the two actions commute.
* `TauCeti.MulAction.orbit_centralizer_range_toPermHom_eq_setOf_stabilizer_eq`: the orbit of `a`
  under the centralizer of the image of an action is the set of points with the same stabilizer
  as `a`.
* `TauCeti.MulAction.isPretransitive_centralizer_range_toPermHom_of_isCancelSMul`,
  `TauCeti.MulAction.isPretransitive_centralizer_range_toPermHom_iff`: the centralizer of the image
  of a free action is transitive, and for a faithful action the centralizer is transitive exactly
  when the action is free.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Lemma 4.2A and Theorem 4.2A, pp. 108-109.
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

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
