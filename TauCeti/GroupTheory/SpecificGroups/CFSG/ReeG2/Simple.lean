/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.NormalClosure
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.TitsSystem
import TauCeti.GroupTheory.DoubleCoset.Generation

/-!
# Simplicity of the Ree groups `²G₂(q)`

For `q = 3^(2m+1)` with `1 ≤ m`, let `H` be the group of Steinberg fixed points of the Ree family
`²G₂(q)`, with its Borel subgroup `B`, its unipotent subgroup `U`, its torus of elements `h(t)`
and its Weyl representative `n`. The Ree candidate group is the derived subgroup of `H` modulo
the centre of that derived subgroup. This file proves that the candidate group is simple, that it
is `H` itself, and that it has order `q³ (q³ + 1) (q - 1)`.

* A normal subgroup of `H` containing `U` contains `B` and `n`
  (`TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.NormalClosure`), and `B` and `n` generate `H`
  by the Bruhat decomposition `H = B ⊔ B n B`. So such a normal subgroup is `H`. This applies to
  the normal closure of `U` and, as `U` is the derived subgroup of `B`, to the derived subgroup
  of `H`: the conjugates of `U` generate `H`, and `H` is perfect.
* These are the two hypotheses of Tits's simplicity criterion for the split Tits system
  `(B, N, U)` of `TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.TitsSystem`, so the candidate
  group is simple.
* The centre of `H` is the intersection `Z` of the conjugates of `B`, as for every group with a
  Tits system and a subgroup `U` normalized by `B` whose conjugates generate and which `Z` meets
  trivially (`TauCeti.TitsSystem.center_eq_normalCore_of_normalClosure_eq_top`).
* An element of `Z` lies in `B` and in `n B n⁻¹`, so it is a torus element `h(t)`; as it is
  central, it commutes with `u(0, 0, 1)`, whose conjugate by `h(t)` is `u(0, 0, t)`, so it is
  trivial. So `Z` and the centre of `H` are trivial, and a perfect group with trivial centre is
  its own derived subgroup modulo the centre of that derived subgroup.

The hypothesis `1 ≤ m` is part of the validity of a Ree index; the group `²G₂(3)` is not perfect.

The comparison of the candidate group with the group of Steinberg fixed points
(`TauCeti.ReeG2LieIndex.groupEquivFixedPoints` and its two evaluation lemmas) follows the
construction for the Suzuki family, `TauCeti.SuzukiLieIndex.groupEquivFixedPoints` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Candidate`.

## Main definitions

* `TauCeti.ReeG2LieIndex.groupEquivFixedPoints`: the Ree candidate group is the group of
  Steinberg fixed points.

## Main results

* `TauCeti.ReeG2LieIndex.eq_top_of_fixedUnipotentSubgroup_le`: a normal subgroup containing the
  unipotent subgroup is the whole group of Steinberg fixed points.
* `TauCeti.ReeG2LieIndex.normalClosure_fixedUnipotentSubgroup_eq_top` and
  `TauCeti.ReeG2LieIndex.instIsPerfectFixedPoints`: the conjugates of the unipotent subgroup
  generate the group of Steinberg fixed points, which is perfect.
* `TauCeti.ReeG2LieIndex.isSimpleGroup_group`: the Ree candidate group is simple.
* `TauCeti.ReeG2LieIndex.normalCore_fixedBorelSubgroup_eq_bot` and
  `TauCeti.ReeG2LieIndex.center_fixedPoints_eq_bot`: the conjugates of the Borel subgroup
  intersect trivially, and the group of Steinberg fixed points has trivial centre.
* `TauCeti.ReeG2LieIndex.isSimpleGroup_fixedPoints`: the group of Steinberg fixed points is
  simple.
* `TauCeti.ReeG2LieIndex.natCard_group`: the Ree candidate group has order
  `q³ (q³ + 1) (q - 1)`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 14.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432--462.
* J. Tits, *Algebraic and abstract simple groups*, Annals of Mathematics **80** (1964), 313--329.
-/

public section

noncomputable section

namespace TauCeti.ReeG2LieIndex

variable (d : ReeG2LieIndex)

/-! ### Generation by the conjugates of the unipotent subgroup -/

variable {d} in
/-- **A normal subgroup of the Ree fixed-point group containing the unipotent subgroup is the
whole group**: it contains the Borel subgroup `B` and the Weyl representative `n`, and every
element outside `B` lies in the double coset `B n B`. -/
theorem eq_top_of_fixedUnipotentSubgroup_le {N : Subgroup d.FixedPoints} [N.Normal]
    (hN : d.fixedUnipotentSubgroup ≤ N) : N = ⊤ := by
  refine (Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset d.fixedBorelSubgroup N
    d.fixedWeylRepresentative
    (fun {g} hg ↦ (d.mem_doubleCoset_fixedWeylRepresentative_iff g).mpr hg)
    (fixedBorelSubgroup_le_of_fixedUnipotentSubgroup_le hN)).resolve_left fun h ↦ ?_
  have hn := fixedWeylRepresentative_mem_of_fixedUnipotentSubgroup_le hN
  rw [h] at hn
  exact d.fixedWeylRepresentative_notMem_fixedBorelSubgroup hn

/-- **The conjugates of the unipotent subgroup generate the Ree fixed-point group.** -/
@[simp]
theorem normalClosure_fixedUnipotentSubgroup_eq_top :
    Subgroup.normalClosure (d.fixedUnipotentSubgroup : Set d.FixedPoints) = ⊤ :=
  eq_top_of_fixedUnipotentSubgroup_le Subgroup.le_normalClosure

/-- **The Ree fixed-point group is perfect**: its derived subgroup is normal and contains the
derived subgroup of the Borel subgroup, which is the unipotent subgroup. Validity of the index
forces `1 ≤ m` for the parameter `q = 3^(2m+1)`; the group `²G₂(3)` has a derived subgroup of
index three. -/
instance instIsPerfectFixedPoints : Group.IsPerfect d.FixedPoints :=
  ⟨eq_top_of_fixedUnipotentSubgroup_le
    (d.commutator_fixedBorelSubgroup.ge.trans (Subgroup.commutator_mono le_top le_top))⟩

/-! ### Simplicity of the candidate group -/

/-- **The Ree candidate group is simple**: the derived subgroup of the group of Steinberg fixed
points of `²G₂(q)`, modulo the centre of that derived subgroup, is a simple group, for
`q = 3^(2m+1)` with `1 ≤ m`. -/
theorem isSimpleGroup_group : IsSimpleGroup d.Group := by
  have : Group.IsPerfect (commutator d.FixedPoints) := by
    rw [Group.IsPerfect.commutator_eq_top]
    infer_instance
  exact d.isSimpleGroup_group_of_normalClosure_eq_commutator
    (d.normalClosure_fixedUnipotentSubgroup_eq_top.trans Group.IsPerfect.commutator_eq_top.symm)

/-! ### The intersection of the conjugates of the Borel subgroup, and the centre -/

/-- The centre of the Ree fixed-point group is the intersection of the conjugates of the Borel
subgroup, by the general identity `TauCeti.TitsSystem.center_eq_normalCore_of_normalClosure_eq_top`
for a group with a Tits system and a subgroup which is normalized by the Borel subgroup, which
meets the intersection of the conjugates of the Borel subgroup trivially, and whose conjugates
generate the group: here the unipotent subgroup. Both subgroups are trivial, by
`TauCeti.ReeG2LieIndex.normalCore_fixedBorelSubgroup_eq_bot` and
`TauCeti.ReeG2LieIndex.center_fixedPoints_eq_bot`. -/
private theorem center_fixedPoints_eq_normalCore_fixedBorelSubgroup :
    Subgroup.center d.FixedPoints = d.fixedBorelSubgroup.normalCore := by
  rw [← titsSystem_subgroupB]
  exact d.titsSystem.center_eq_normalCore_of_normalClosure_eq_top
    (by
      rw [titsSystem_subgroupB]
      exact d.fixedBorelSubgroup_le_normalizer_fixedUnipotentSubgroup)
    (by
      rw [titsSystem_subgroupB]
      exact d.normalCore_fixedBorelSubgroup_inf_fixedUnipotentSubgroup)
    d.normalClosure_fixedUnipotentSubgroup_eq_top

/-- **The conjugates of the Borel subgroup of the Ree fixed-point group intersect trivially.** -/
@[simp]
theorem normalCore_fixedBorelSubgroup_eq_bot : d.fixedBorelSubgroup.normalCore = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  -- An element of the normal core lies in `B` and in `n B n⁻¹`, so it is a torus element `h(t)`.
  obtain ⟨t, rfl⟩ := (d.fixedWeylRepresentative_conj_mem_fixedBorelSubgroup_iff
    (d.fixedBorelSubgroup.normalCore_le hg)).mp
      (d.fixedBorelSubgroup.normalCore_le
        (d.fixedBorelSubgroup.normalCore_normal.conj_mem _ hg _))
  -- It is central, so it commutes with `u(0, 0, 1)`, whose conjugate by `h(t)` is `u(0, 0, t)`.
  have h := eq_mul_inv_of_mul_eq (Subgroup.mem_center_iff.mp
    (d.center_fixedPoints_eq_normalCore_fixedBorelSubgroup.ge hg) (d.fixedUnipotent 0 0 1))
  rw [fixedTorus_conj_fixedUnipotent, fixedUnipotent_inj, mul_one] at h
  rw [Subgroup.mem_bot, Units.val_eq_one.mp h.2.2.symm, map_one]

/-- **The Ree fixed-point group has trivial centre.** -/
@[simp]
theorem center_fixedPoints_eq_bot : Subgroup.center d.FixedPoints = ⊥ := by
  rw [center_fixedPoints_eq_normalCore_fixedBorelSubgroup, normalCore_fixedBorelSubgroup_eq_bot]

/-! ### The candidate group is the fixed-point group -/

/-- **The fixed-point recipe is the identity on the Ree family `²G₂`**: the candidate group of a
Ree index is its group of Steinberg fixed points, which is perfect with trivial centre and so is
its own derived subgroup modulo the centre of that derived subgroup. -/
def groupEquivFixedPoints : d.Group ≃* d.FixedPoints :=
  DerivedCentralQuotient.mulEquivOfCenterEqBot d.center_fixedPoints_eq_bot

/-- The fixed-point equivalence sends the class represented by an element of the derived subgroup
to that element of the fixed-point group. -/
@[simp]
theorem groupEquivFixedPoints_mk (x : ↥(commutator d.FixedPoints)) :
    d.groupEquivFixedPoints (x : d.Group) = (x : d.FixedPoints) :=
  DerivedCentralQuotient.mulEquivOfCenterEqBot_mk d.center_fixedPoints_eq_bot x

/-- Read backwards, the fixed-point equivalence sends a fixed point to its class in the candidate
group; every fixed point lies in the derived subgroup, the fixed points being perfect. -/
@[simp]
theorem groupEquivFixedPoints_symm_apply (x : d.FixedPoints) :
    d.groupEquivFixedPoints.symm x =
      ((⟨x, Group.IsPerfect.mem_commutator⟩ : ↥(commutator d.FixedPoints)) : d.Group) := by
  rw [MulEquiv.symm_apply_eq, groupEquivFixedPoints_mk]

/-- **The group of Steinberg fixed points of the Ree family `²G₂(q)` is simple**, for
`q = 3^(2m+1)` with `1 ≤ m`. -/
theorem isSimpleGroup_fixedPoints : IsSimpleGroup d.FixedPoints :=
  d.groupEquivFixedPoints.isSimpleGroup_congr.mp d.isSimpleGroup_group

/-- **The Ree candidate group has order `q³ (q³ + 1) (q - 1)`**, the order of the group of
Steinberg fixed points. -/
theorem natCard_group :
    Nat.card d.Group =
      d.val.fieldOrder ^ 3 * (d.val.fieldOrder ^ 3 + 1) * (d.val.fieldOrder - 1) := by
  rw [Nat.card_congr d.groupEquivFixedPoints.toEquiv, natCard_fixedPoints]

end TauCeti.ReeG2LieIndex
