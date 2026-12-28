/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Regular.Basic
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Point stabilizers, larger acting groups, and transitive normal subgroups in primitive actions

This file records facts about blocks, primitive actions and quasi-primitive actions.

The first is the fixed-point property that distinguishes a nonregular primitive action from a
regular one.  In a faithful primitive action, a nontrivial point stabilizer fixes only its base
point.  Equivalently, it moves every other point.  This is the local ingredient in the
primitivity of the product action of a permutation wreath product: a stabilizer element can
change one coordinate of a tuple while leaving a constant tuple fixed.

The second is monotonicity in the acting subgroup.  A block for a subgroup is a block for every
smaller subgroup, so primitivity passes from a subgroup to every larger one.  This is how
primitivity of a transitive permutation group is inherited by the groups containing it.  (The
corresponding statement for transitivity is Mathlib's `MulAction.IsPretransitive.of_compHom`.)
A group acting primitively and freely on a nonempty set is cyclic, since a trivial
stabilizer is then a maximal subgroup.

The third is the transitivity of nontrivial normal subgroups.  A nontrivial subgroup that acts
faithfully moves some point, so in a quasi-primitive action Mathlib's quasi-primitivity makes
every nontrivial normal subgroup that acts faithfully transitive; in a faithful quasi-primitive
action these are all the nontrivial normal subgroups.  This is the first step of the simplicity
criteria in
`TauCeti.GroupTheory.GroupAction.Simple.Basic` and
`TauCeti.GroupTheory.GroupAction.Simple.Stabilizer`.

In a quasi-primitive action, let `N` be a nontrivial normal subgroup such that `N` and its
centralizer act faithfully.  The centralizer of `N` therefore acts freely, and when that
centralizer is nontrivial it is transitive, so `N` acts freely as well and both are regular.  A
nontrivial commutative normal subgroup whose centralizer acts faithfully is regular and is its
own centralizer.  When the whole group acts faithfully, so do all its subgroups.

The fourth concerns the point stabilizer `N_x` of a normal subgroup `N` that acts faithfully, in a
primitive action on a finite set.  A nontrivial `N_x` has no fixed point other than `x`.  It is
normal in the stabilizer `G_x` of `x` in the whole group, so on an orbit `O` of `G_x` on which
`G_x` acts quasi-primitively it is either trivial or transitive; the first case is excluded by the
fixed-point property, so `N_x` is transitive on `O` and the length of `O` divides its order.

The fifth concerns the blocks of a normal subgroup `N`. Their translates by elements of the whole
group are again blocks of `N`, and translation preserves the blocks of `N` that are minimal among
those with at least two points. Such a minimal block is contained in every block with which it
shares two points, so two distinct ones share at most one point, and it is fixed by an element
fixing a point of each. A transitive action on a finite type that is not primitive has a minimal
block other than the whole type.

Finally, a block containing `a` is a union of stabilizer-`a` orbits. For a transitive
action covered by `a` and two such orbits, this gives primitivity when neither orbit size
plus one divides the degree. More generally, if the other points are labelled so that points with
a common label lie in one stabilizer-`a` orbit, a block containing `a` is `a` together with the
points carrying some set of labels, and divisibility rules out every set but the empty and the
full one.

Without counting, the same fact gives primitivity for a transitive action whose point stabilizers
have at most two orbits on the remaining points, the points related and unrelated to the base
point by a symmetric relation. A block with two points `a ≠ x` contains every point related to `a`
as `x` is and every point related to `x` as `a` is, so it is everything as soon as these two
families always reach both classes of `a`. This is the form in which the primitivity of a
classical group on its isotropic or singular points is proved.

## Main results

* `MulAction.IsBlock.orbit_stabilizer_subset`,
  `MulAction.IsBlock.orbit_inf_stabilizer_subset`: a block containing a point contains every
  orbit of its point stabilizer that it meets, also for an acting subgroup.
* `MulAction.isBlock_pair_inv`: for a monoid acting on a group by endomorphisms, an element
  together with its inverse is a block.
* `MulAction.IsBlock.translate_of_normal`, `MulAction.minimal_isBlock_nontrivial_smul_of_normal`:
  a translate of a block of a normal subgroup is a block of that subgroup, and is minimal among
  its blocks with at least two points if the block is.
* `MulAction.exists_minimal_isBlock_nontrivial_ne_univ`,
  `MulAction.IsBlock.subset_of_minimal_of_nontrivial_inter`,
  `MulAction.smul_eq_self_of_minimal_isBlock_nontrivial_of_ne`: a transitive action on a finite
  type that is not primitive has a block other than the whole type that is minimal among the
  blocks with at least two points; such a block is contained in every block with which it shares
  two points; and an element fixing a point of each of two distinct such blocks fixes their common
  points.
* `MulAction.IsBlock.of_le`, `MulAction.IsPreprimitive.of_le`: blocks pass to smaller subgroups
  and primitivity to larger ones.
* `MulAction.IsPreprimitive.isCyclic_of_isCancelSMul`: a group acting primitively and freely on
  a nonempty set is cyclic.
* `MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot`: in a quasi-primitive
  action, every nontrivial normal subgroup that acts faithfully acts transitively.
* `Subgroup.isCancelSMul_centralizer_of_normal_of_ne_bot`,
  `Subgroup.isCancelSMul_of_normal_of_centralizer_ne_bot`,
  `Subgroup.eq_centralizer_of_normal_of_le_centralizer`: in a quasi-primitive action, let a
  normal subgroup and its centralizer act faithfully. If the subgroup is nontrivial, its
  centralizer acts freely and is equal to every nontrivial normal subgroup that it contains; if
  the centralizer is nontrivial, the subgroup acts freely.
* `Subgroup.isCancelSMul_of_normal_of_isMulCommutative`,
  `Subgroup.centralizer_eq_self_of_normal_of_isMulCommutative`: in a quasi-primitive action, a
  commutative normal subgroup that acts faithfully acts freely, and is its own centralizer when
  it is nontrivial and the centralizer acts faithfully.
* `MulAction.IsPreprimitive.of_two_orbit_stabilizer`: a divisibility criterion for primitivity
  of transitive actions covered by two non-base-point suborbits.
* `MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer`: the divisibility criterion for a
  labelling of the non-base points by sets contained in stabilizer orbits.
* `MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer_of_ncard_eq`: the same criterion with
  a representative and the number of points for each label.
* `MulAction.IsPreprimitive.of_rel_of_forall_mem_orbit_stabilizer`: a criterion without counting
  for transitive actions whose point stabilizers have at most two orbits on the remaining points,
  described by a symmetric relation.
* `TauCeti.MulAction.fixedPoints_stabilizer_eq_singleton`: a nontrivial point stabilizer in a
  faithful primitive action fixes exactly its base point.
* `TauCeti.MulAction.exists_mem_stabilizer_smul_ne`: such a stabilizer moves every other point.
* `Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul`: a subgroup that acts
  faithfully, primitively and not freely has trivial centralizer, if the centralizer acts
  faithfully.
* `TauCeti.MulAction.eq_of_normal_of_le_of_stabilizer_eq_bot`,
  `TauCeti.MulAction.eq_top_of_characteristic_of_stabilizer_eq_bot`: in a quasi-primitive action,
  a subgroup acting regularly contains no nontrivial normal subgroup of the whole group other
  than itself, so a regular normal subgroup is characteristically simple.
* `MulAction.IsBlock.mem_normalCore_stabilizer_of_isMulCommutative`: an element of a transitive
  commutative subgroup that maps a block to itself lies in the normal core of the stabilizer of
  the block.
* `Subgroup.isPreprimitive_of_isMulCommutative_of_isPretransitive`: a quasi-primitive action of a
  group with a transitive commutative subgroup is primitive.
* `MulAction.IsBlock.setOf_stabilizer_eq_of_normal`: for a normal subgroup `N`, the points with a
  given stabilizer in `N` form a block.
* `MulAction.isBlock_preimage_singleton`, `MulAction.isBlock_closure_preimage_singleton`: the
  fibres of a map are blocks when the acting group, or a set of generators, preserves the equality
  of its values.
* `TauCeti.MulAction.fixedPoints_stabilizer_eq_singleton_of_normal`: in a primitive action on a
  finite set, a nontrivial point stabilizer of a normal subgroup that acts faithfully fixes
  exactly its base point.
* `TauCeti.MulAction.isPretransitive_subgroupOf_stabilizer_orbit`: in a primitive action on a
  finite set, a normal subgroup that acts faithfully, with a nontrivial stabilizer of `x`, meets
  the stabilizer of `x` in a subgroup acting transitively on each of its quasi-primitive orbits.
* `TauCeti.MulAction.natCard_orbit_stabilizer_dvd_natCard_stabilizer_of_normal`: the length of
  such an orbit divides the order of the stabilizer of `x` in the normal subgroup.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, §1.5 and §1.6 (blocks, and normal subgroups
  of primitive groups), and §3.2 (orbits of the point stabilizer).
-/

public section

open scoped Pointwise

namespace TauCeti.MulAction

open _root_.MulAction

section Blocks

variable {G X : Type*} [Group G] [MulAction G X] {B : Set X} {a x : X}

/-- A block containing `a` contains the orbit under the stabilizer of `a` of each of its points. -/
theorem _root_.MulAction.IsBlock.orbit_stabilizer_subset (hB : IsBlock G B)
    (ha : a ∈ B) (hx : x ∈ B) : orbit (stabilizer G a) x ⊆ B := by
  intro y hy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hy
  rw [Subgroup.smul_def, ← mem_stabilizer_iff.mp (hB.stabilizer_le ha g.property)]
  exact Set.smul_mem_smul_set hx

/-- For a subgroup action, a block containing `a` contains each orbit of the intersection
of the acting subgroup with the ambient stabilizer of `a` that it meets. -/
theorem _root_.MulAction.IsBlock.orbit_inf_stabilizer_subset {H : Subgroup G}
    (hB : IsBlock H B) (ha : a ∈ B) (hx : x ∈ B) :
    orbit ↥(H ⊓ stabilizer G a) x ⊆ B := by
  intro y hy
  apply hB.orbit_stabilizer_subset ha hx
  -- Use the orbit-relation bridge to compare the two subgroup action types.
  rw [← stabilizer_subgroupOf H a, ← orbitRel_apply, orbitRel_subgroupOf, inf_comm]
  exact orbitRel_apply.mpr hy

/-- For a normal subgroup `N`, the points whose stabilizer in `N` is that of `a` form a block. -/
theorem _root_.MulAction.IsBlock.setOf_stabilizer_eq_of_normal {N : Subgroup G} [N.Normal]
    (a : X) : IsBlock G {z : X | stabilizer N z = stabilizer N a} :=
  -- The preimage of a point under `z ↦ stabilizer N z`, which is equivariant along conjugation.
  (IsBlock.singleton (a := stabilizer N a)).preimage
    (⟨stabilizer N, stabilizer_smul_eq_conjNormal_smul⟩ :
      X →ₑ[(MulAut.conjNormal : G → MulAut N)] Subgroup N)

/-- The fibres of a map `f` are blocks when every element of `G` sends points with the same value
of `f` to points with the same value of `f`, that is, when the partition of `X` into the fibres
of `f` is invariant. -/
theorem _root_.MulAction.isBlock_preimage_singleton {Y : Type*} {f : X → Y}
    (hf : ∀ (g : G) (x z : X), f x = f z → f (g • x) = f (g • z)) (y : Y) :
    IsBlock G (f ⁻¹' {y}) := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro g a ha hga
  ext x
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_singleton_iff]
    at ha hga ⊢
  constructor
  · intro hx
    rw [← hga, ← smul_inv_smul g x]
    exact hf g _ _ (hx.trans ha.symm)
  · intro hx
    rw [← ha, ← inv_smul_smul g a]
    exact hf g⁻¹ _ _ (hx.trans hga.symm)

/-- The fibres of a map `f` are blocks of the subgroup generated by `S` when every element of `S`
preserves the equality of values of `f`. For a finite group acting on a finite set this is a
finite check on the generators. -/
theorem _root_.MulAction.isBlock_closure_preimage_singleton {Y : Type*} {S : Set G} {f : X → Y}
    (hS : ∀ g ∈ S, ∀ x z : X, f (g • x) = f (g • z) ↔ f x = f z) (y : Y) :
    IsBlock (Subgroup.closure S) (f ⁻¹' {y}) := by
  have h : ∀ g ∈ Subgroup.closure S, ∀ x z : X, f (g • x) = f (g • z) ↔ f x = f z := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS g hg
    | one => simp
    | mul g k _ _ hg hk => intro x z; rw [mul_smul, mul_smul, hg, hk]
    | inv g _ hg => intro x z; rw [← hg, smul_inv_smul, smul_inv_smul]
  exact isBlock_preimage_singleton (fun g x z hxz ↦ by
    simpa only [Subgroup.smul_def] using (h g g.property x z).mpr hxz) y

/-- For a monoid `M` acting on a group `N` by endomorphisms (`MulDistribMulAction M N`), an element
of `N` together with its inverse is a block. -/
theorem _root_.MulAction.isBlock_pair_inv {M N : Type*} [Monoid M] [Group N]
    [MulDistribMulAction M N] (n : N) : IsBlock M ({n, n⁻¹} : Set N) := by
  -- The translates are the sets `{g • n, (g • n)⁻¹}`, and two such sets that meet are equal.
  refine isBlock_iff_smul_eq_smul_of_nonempty.mpr fun g₁ g₂ ⟨z, hz₁, hz₂⟩ ↦ ?_
  simp only [Set.smul_set_insert, Set.smul_set_singleton, smul_inv', Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
  · rw [h]
  · rw [h, inv_inv, Set.pair_comm]
  · rw [← h, inv_inv, Set.pair_comm]
  · rw [inv_inj.mp h]

/-- Translating a block for a normal subgroup `N` by an element of the whole group gives a block
for `N`. -/
theorem _root_.MulAction.IsBlock.translate_of_normal {N : Subgroup G} [N.Normal]
    (hB : IsBlock N B) (g : G) : IsBlock N (g • B) := by
  have h := hB.of_subgroup_of_conjugate g
  rwa [MulEquiv.toMonoidHom_eq_coe, Subgroup.Normal.map_conj_eq N g] at h

end Blocks

section MinimalBlocks

/-- If a transitive action on a finite type is not primitive, it has a block other than the whole
type that is minimal among the blocks with at least two points. -/
theorem _root_.MulAction.exists_minimal_isBlock_nontrivial_ne_univ {M α : Type*} [SMul M α]
    [Finite α] [IsPretransitive M α] (h : ¬ IsPreprimitive M α) :
    ∃ B : Set α, Minimal (fun B : Set α ↦ IsBlock M B ∧ B.Nontrivial) B ∧ B ≠ Set.univ := by
  obtain ⟨C, hC, hCt⟩ : ∃ C : Set α, IsBlock M C ∧ ¬ IsTrivialBlock C := by
    by_contra! hall
    exact h ⟨fun hB ↦ hall _ hB⟩
  rw [IsTrivialBlock, not_or, Set.not_subsingleton_iff] at hCt
  obtain ⟨B, hBC, hB⟩ := exists_minimal_le_of_wellFoundedLT
    (fun B : Set α ↦ IsBlock M B ∧ B.Nontrivial) C ⟨hC, hCt.1⟩
  exact ⟨B, hB, fun hu ↦ hCt.2 (Set.univ_subset_iff.mp (hu ▸ hBC))⟩

variable {G X : Type*} [Group G] [MulAction G X] {B C : Set X}

/-- A block that is minimal among the blocks with at least two points is contained in every block
with which it shares two distinct points. -/
theorem _root_.MulAction.IsBlock.subset_of_minimal_of_nontrivial_inter (hC : IsBlock G C)
    (hB : Minimal (fun B : Set X ↦ IsBlock G B ∧ B.Nontrivial) B) (h : (B ∩ C).Nontrivial) :
    B ⊆ C :=
  (hB.le_of_le ⟨hB.prop.1.inter hC, h⟩ Set.inter_subset_left).trans Set.inter_subset_right

/-- Let `B` and `C` be distinct blocks, each minimal among the blocks with at least two points.
An element of the group fixing a point of `B` and a point of `C` fixes every point of `B ∩ C`. -/
theorem _root_.MulAction.smul_eq_self_of_minimal_isBlock_nontrivial_of_ne
    (hB : Minimal (fun B : Set X ↦ IsBlock G B ∧ B.Nontrivial) B)
    (hC : Minimal (fun B : Set X ↦ IsBlock G B ∧ B.Nontrivial) C) (hBC : B ≠ C) {g : G}
    {x y z : X} (hx : g • x = x) (hy : g • y = y) (hxB : x ∈ B) (hyC : y ∈ C) (hzB : z ∈ B)
    (hzC : z ∈ C) : g • z = z := by
  -- `g` maps `B` and `C` to themselves, so `g • z` and `z` are common points of `B` and `C`.
  have hgB : g • z ∈ B :=
    (hB.prop.1.smul_eq_of_mem hxB (hx.symm ▸ hxB)).subset (Set.smul_mem_smul_set hzB)
  have hgC : g • z ∈ C :=
    (hC.prop.1.smul_eq_of_mem hyC (hy.symm ▸ hyC)).subset (Set.smul_mem_smul_set hzC)
  by_contra hne
  exact hBC <| (hC.prop.1.subset_of_minimal_of_nontrivial_inter hB
    ⟨_, ⟨hgB, hgC⟩, _, ⟨hzB, hzC⟩, hne⟩).antisymm <|
      hB.prop.1.subset_of_minimal_of_nontrivial_inter hC ⟨_, ⟨hgC, hgB⟩, _, ⟨hzC, hzB⟩, hne⟩

/-- For a normal subgroup `N`, translating by an element of the whole group preserves the blocks
of `N` that are minimal among its blocks with at least two points. -/
theorem _root_.MulAction.minimal_isBlock_nontrivial_smul_of_normal {N : Subgroup G} [N.Normal]
    (hB : Minimal (fun B : Set X ↦ IsBlock N B ∧ B.Nontrivial) B) (g : G) :
    Minimal (fun B : Set X ↦ IsBlock N B ∧ B.Nontrivial) (g • B) := by
  have hnt (k : G) {C : Set X} (hC : C.Nontrivial) : (k • C).Nontrivial :=
    Set.image_smul (a := k) (t := C) ▸ hC.image (MulAction.injective k).injOn
  exact ⟨⟨hB.prop.1.translate_of_normal g, hnt g hB.prop.2⟩, fun _ hC hCB ↦
    Set.smul_set_subset_iff_subset_inv_smul_set.mpr <| hB.le_of_le
      ⟨hC.1.translate_of_normal g⁻¹, hnt g⁻¹ hC.2⟩ (Set.subset_smul_set_iff.mp hCB)⟩

end MinimalBlocks

section Enlarge

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G}

/-- The identity of `X`, equivariant along the inclusion of a subgroup `H` into a larger
subgroup `K`. -/
private def inclusionMulActionHom (h : H ≤ K) : X →ₑ[Subgroup.inclusion h] X where
  toFun := id
  map_smul' _ _ := rfl

/-- A block for a subgroup is a block for every smaller subgroup. -/
theorem _root_.MulAction.IsBlock.of_le (h : H ≤ K) {B : Set X} (hB : IsBlock K B) :
    IsBlock H B :=
  hB.preimage (inclusionMulActionHom h)

/-- A subgroup acting primitively makes every larger subgroup act primitively. -/
theorem _root_.MulAction.IsPreprimitive.of_le (h : H ≤ K) [IsPreprimitive H X] :
    IsPreprimitive K X :=
  IsPreprimitive.of_surjective (f := inclusionMulActionHom h) Function.surjective_id

end Enlarge

section Free

variable {G X : Type*} [Group G] [MulAction G X]

/-- A group acting primitively and freely on a nonempty set is cyclic, so in particular
commutative. When there are at least two points, the trivial point stabilizers are maximal
subgroups, so every nonidentity element generates the group. On the empty type every group acts
primitively and freely. -/
theorem _root_.MulAction.IsPreprimitive.isCyclic_of_isCancelSMul [Nonempty X]
    [IsPreprimitive G X] [IsCancelSMul G X] : IsCyclic G := by
  obtain ⟨a⟩ := ‹Nonempty X›
  rcases subsingleton_or_nontrivial X with hX | hX
  · -- On a single point, only the identity acts freely.
    have : Subsingleton G :=
      ⟨fun g h ↦ IsCancelSMul.right_cancel g h a (Subsingleton.elim _ _)⟩
    infer_instance
  rcases subsingleton_or_nontrivial G with hG | hG
  · infer_instance
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hco := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G a
  rw [IsCancelSMul.stabilizer_eq_bot] at hco
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, hco.2 _ (bot_lt_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr hg))⟩

end Free

section Normal

variable {G X : Type*} [Group G] [MulAction G X] [IsQuasiPreprimitive G X]

/-- In a quasi-primitive action, a nontrivial normal subgroup that acts faithfully acts
transitively: it moves some point, so quasi-primitivity makes it transitive. When the whole group
acts faithfully, so does every subgroup. -/
theorem _root_.MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot
    (N : Subgroup G) [N.Normal] [FaithfulSMul N X] (hN : N ≠ ⊥) : IsPretransitive N X := by
  have := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  -- The subgroup `⊤` of `N` is not trivial and `N` acts faithfully, so `N` moves a point.
  have hfix : fixedPoints N X ≠ Set.univ := (fixedPoints_top N X).symm.trans_ne
    (fixedPoints_ne_univ_of_ne_bot (G := N) (α := X) (N := ⊤) top_ne_bot)
  exact IsQuasiPreprimitive.isPretransitive_of_normal hfix

end Normal

section NormalCentralizer

variable {G X : Type*} [Group G] [MulAction G X]

/-- In a group acting quasi-primitively, let `N` be a nontrivial normal subgroup such that `N` and
its centralizer act faithfully. Then the centralizer of `N` acts freely. When the whole group acts
faithfully, so does every subgroup. -/
theorem _root_.Subgroup.isCancelSMul_centralizer_of_normal_of_ne_bot
    [IsQuasiPreprimitive G X] (N : Subgroup G) [N.Normal] [FaithfulSMul N X]
    [FaithfulSMul (Subgroup.centralizer (N : Set G)) X] (hN : N ≠ ⊥) :
    IsCancelSMul (Subgroup.centralizer (N : Set G)) X :=
  have := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := X) N hN
  inferInstance

/-- In a group acting quasi-primitively, let `N` be a normal subgroup such that `N` and its
centralizer act faithfully. If the centralizer of `N` is nontrivial, then `N` acts freely. The
centralizer is then transitive, by
`MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot`. When the whole group acts
faithfully, so does every subgroup. -/
theorem _root_.Subgroup.isCancelSMul_of_normal_of_centralizer_ne_bot
    [IsQuasiPreprimitive G X] (N : Subgroup G) [N.Normal] [FaithfulSMul N X]
    [FaithfulSMul (Subgroup.centralizer (N : Set G)) X]
    (hC : Subgroup.centralizer (N : Set G) ≠ ⊥) :
    IsCancelSMul N X :=
  have := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := X)
    (Subgroup.centralizer (N : Set G)) hC
  isCancelSMul_of_smulCommClass_of_isPretransitive (Subgroup.centralizer (N : Set G))

variable (X) in
/-- In a group acting quasi-primitively on `X`, let `K` and `L` be nontrivial normal subgroups
such that `L` centralizes `K`, and let `K` and its centralizer act faithfully on `X`. Then `L` is
the centralizer of `K`. When the whole group acts faithfully, so does every subgroup. -/
theorem _root_.Subgroup.eq_centralizer_of_normal_of_le_centralizer
    [IsQuasiPreprimitive G X] {K L : Subgroup G} [K.Normal] [L.Normal] [FaithfulSMul K X]
    [FaithfulSMul (Subgroup.centralizer (K : Set G)) X] (hK : K ≠ ⊥) (hL : L ≠ ⊥)
    (h : L ≤ Subgroup.centralizer (K : Set G)) : L = Subgroup.centralizer (K : Set G) :=
  have := Subgroup.isCancelSMul_centralizer_of_normal_of_ne_bot (X := X) K hK
  have := Subgroup.faithfulSMul_of_le (α := X) h
  have := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := X) L hL
  eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul (X := X) h

/-- In a group acting quasi-primitively, a commutative normal subgroup that acts faithfully acts
freely. When the whole group acts faithfully, so does every subgroup. -/
theorem _root_.Subgroup.isCancelSMul_of_normal_of_isMulCommutative
    [IsQuasiPreprimitive G X]
    (N : Subgroup G) [N.Normal] [FaithfulSMul N X] [IsMulCommutative N] : IsCancelSMul N X := by
  obtain rfl | hN := eq_or_ne N ⊥
  · exact isCancelSMul_of_subsingleton
  · have := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := X) N hN
    exact isCancelSMul_of_isMulCommutative

variable (X) in
/-- In a group acting quasi-primitively on `X`, a nontrivial commutative normal subgroup whose
centralizer acts faithfully on `X` is its own centralizer. When the whole group acts faithfully,
so does every subgroup. -/
theorem _root_.Subgroup.centralizer_eq_self_of_normal_of_isMulCommutative
    [IsQuasiPreprimitive G X] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    [FaithfulSMul (Subgroup.centralizer (N : Set G)) X] (hN : N ≠ ⊥) :
    Subgroup.centralizer (N : Set G) = N :=
  -- The commutative subgroup `N` is contained in its centralizer, so it acts faithfully.
  have := Subgroup.faithfulSMul_of_le (α := X)
    (Subgroup.le_centralizer_iff_isMulCommutative.mpr ‹IsMulCommutative N›)
  have := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := X) N hN
  Subgroup.centralizer_eq_self_of_isPretransitive_of_isMulCommutative X N

end NormalCentralizer

section Suborbits

variable {G X : Type*} [Group G] [MulAction G X]

/-- A transitive action is primitive if the points other than a base point `a` carry labels
such that two points with the same label lie in one orbit of the stabilizer of `a`, and for every
finite set `s` of labels, one more than the number of points other than `a` with a label in `s`
divides the degree only when no point other than `a`, or every point other than `a`, has its label
in `s`.

A block containing `a` consists of `a` and the points whose labels it meets, so its size is one
more than such a number. The points with a given label need not form a whole orbit of the
stabilizer: orbits known only from below suffice. -/
theorem _root_.MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer [IsPretransitive G X]
    {ι : Type*} (a : X) (f : X → ι)
    (hf : ∀ x y, x ≠ a → y ≠ a → f x = f y → y ∈ orbit (stabilizer G a) x)
    (hdvd : ∀ s : Finset ι, (1 + {x | x ≠ a ∧ f x ∈ s}.ncard) ∣ Nat.card X →
      (∀ x, x ≠ a → f x ∉ s) ∨ ∀ x, x ≠ a → f x ∈ s) :
    IsPreprimitive G X := by
  apply IsPreprimitive.of_isTrivialBlock_base a
  intro B ha hB
  have hmem {x y : X} (hx : x ∈ B) (hxa : x ≠ a) (hya : y ≠ a) (hxy : f x = f y) : y ∈ B :=
    hB.orbit_stabilizer_subset ha hx (hf x y hxa hya hxy)
  rcases finite_or_infinite X with hX | hX
  · -- `B` is `a` together with the points carrying a label that `B` meets away from `a`.
    let s := ((B \ {a}).toFinite.image f).toFinset
    have hB_eq : B = insert a {x | x ≠ a ∧ f x ∈ s} := by
      ext x
      simp only [s, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ or_iff_not_imp_left.2 fun hxa ↦ ⟨hxa, x, ⟨hx, hxa⟩, rfl⟩, ?_⟩
      rintro (rfl | ⟨hxa, y, ⟨hyB, hya⟩, hyx⟩)
      · exact ha
      · exact hmem hyB hya hxa hyx
    have ha' : a ∉ {x | x ≠ a ∧ f x ∈ s} := fun h ↦ h.1 rfl
    have hcard := hB.ncard_dvd_card ⟨a, ha⟩
    rw [hB_eq, Set.ncard_insert_of_notMem ha', Nat.add_comm] at hcard
    rcases hdvd s hcard with h | h
    · refine Or.inl (Set.subsingleton_of_subset_singleton (a := a) fun x hx ↦ ?_)
      rw [hB_eq] at hx
      exact hx.resolve_right fun hx ↦ h x hx.1 hx.2
    · refine Or.inr (Set.eq_univ_of_forall fun x ↦ ?_)
      rw [hB_eq]
      exact or_iff_not_imp_left.2 fun hxa ↦ ⟨hxa, h x hxa⟩
  · -- The degree is `0`, so a point `c ≠ a` of `B` forces every label to be the label of `c`.
    by_cases hsub : B ⊆ {a}
    · exact Or.inl (Set.subsingleton_of_subset_singleton hsub)
    obtain ⟨c, hcB, hca⟩ : ∃ c ∈ B, c ≠ a := by
      simpa [Set.subset_def] using hsub
    rcases hdvd {f c} (by rw [Nat.card_eq_zero_of_infinite]; exact dvd_zero _) with h | h
    · exact (h c hca (Finset.mem_singleton_self _)).elim
    · refine Or.inr (Set.eq_univ_of_forall fun x ↦ ?_)
      by_cases hxa : x = a
      · exact hxa ▸ ha
      · exact hmem hcB hca hxa (Finset.mem_singleton.mp (h x hxa)).symm

/-- The criterion `MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer` with the points counted
label by label. A transitive action is primitive if each point `x` other than a base point `a`
lies in the orbit under the stabilizer of `a` of a representative `r (f x)` of its label `f x`,
there are `n i` points other than `a` with the label `i`, and for every finite set `s` of labels,
one more than the sum of the `n i` over `s` divides the degree only when no point other than `a`,
or every point other than `a`, has its label in `s`.

A representative need not carry the label that it represents, and the points with a given label
need not form a whole orbit of the stabilizer. -/
theorem _root_.MulAction.IsPreprimitive.of_forall_mem_orbit_stabilizer_of_ncard_eq
    [IsPretransitive G X] {ι : Type*} (a : X) (f : X → ι) (r : ι → X) (n : ι → ℕ)
    (hr : ∀ x, x ≠ a → x ∈ orbit (stabilizer G a) (r (f x)))
    (hn : ∀ i, {x | x ≠ a ∧ f x = i}.ncard = n i)
    (hdvd : ∀ s : Finset ι, (1 + ∑ i ∈ s, n i) ∣ Nat.card X →
      (∀ x, x ≠ a → f x ∉ s) ∨ ∀ x, x ≠ a → f x ∈ s) :
    IsPreprimitive G X := by
  refine IsPreprimitive.of_forall_mem_orbit_stabilizer a f (fun x y hx hy h ↦ ?_) fun s hs ↦ ?_
  · -- Two points with the same label lie in the orbit of the representative of that label.
    rw [orbit_eq_iff.mpr (hr x hx), h]
    exact hr y hy
  rcases finite_or_infinite X with hX | hX
  · -- The points other than `a` with a label in `s` are counted label by label.
    classical
    have := Fintype.ofFinite X
    have hcard : {x | x ≠ a ∧ f x ∈ s}.ncard = ∑ i ∈ s, n i := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
        Finset.card_eq_sum_card_fiberwise (f := f) (t := s)
          fun x hx ↦ (Finset.mem_filter.mp hx).2.2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hn i, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.filter_filter]
      exact congrArg Finset.card (Finset.filter_congr fun x _ ↦
        ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩)
    exact hdvd s (hcard ▸ hs)
  · -- The degree is `0`, which every number divides.
    exact hdvd s (by rw [Nat.card_eq_zero_of_infinite]; exact dvd_zero _)

/-- A transitive action covered by a base point and two stabilizer orbits is primitive
if adjoining the base point to either orbit gives a size that does not divide the degree.
The orbits need not be assumed distinct or nontrivial. The degree is then nonzero, so the
action is finite. -/
theorem _root_.MulAction.IsPreprimitive.of_two_orbit_stabilizer
    [IsPretransitive G X] (a b c : X)
    (hcover : ∀ x, x = a ∨ x ∈ orbit (stabilizer G a) b ∨ x ∈ orbit (stabilizer G a) c)
    (hb : ¬ (1 + (orbit (stabilizer G a) b).ncard) ∣ Nat.card X)
    (hc : ¬ (1 + (orbit (stabilizer G a) c).ncard) ∣ Nat.card X) :
    IsPreprimitive G X := by
  classical
  -- Label each point other than `a` by whether it lies in the orbit of `b`.
  have horbit {x : X} (hxa : x ≠ a) (hxb : x ∉ orbit (stabilizer G a) b) :
      orbit (stabilizer G a) x = orbit (stabilizer G a) c :=
    orbit_eq_iff.mpr (((hcover x).resolve_left hxa).resolve_left hxb)
  have hf (x y : X) (hxa : x ≠ a) (hya : y ≠ a)
      (hxy : decide (x ∈ orbit (stabilizer G a) b) = decide (y ∈ orbit (stabilizer G a) b)) :
      y ∈ orbit (stabilizer G a) x := by
    rw [decide_eq_decide] at hxy
    by_cases hxb : x ∈ orbit (stabilizer G a) b
    · rw [orbit_eq_iff.mpr hxb]
      exact hxy.mp hxb
    · rw [horbit hxa hxb, ← horbit hya (hxy.not.mp hxb)]
      exact mem_orbit_self y
  refine IsPreprimitive.of_forall_mem_orbit_stabilizer a
    (fun x ↦ decide (x ∈ orbit (stabilizer G a) b)) hf fun s hs ↦ ?_
  by_contra! h
  obtain ⟨⟨x, hxa, hxs⟩, y, hya, hys⟩ := h
  -- The labelled points form the stabilizer orbit of `x`, which is the orbit of `b` or of `c`.
  have hset : {z | z ≠ a ∧ decide (z ∈ orbit (stabilizer G a) b) ∈ s} =
      orbit (stabilizer G a) x := by
    ext z
    refine ⟨fun ⟨hza, hzs⟩ ↦ hf x z hxa hza ?_, fun hz ↦ ⟨?_, ?_⟩⟩
    · revert hxs hys hzs
      cases decide (x ∈ orbit (stabilizer G a) b) <;>
        cases decide (y ∈ orbit (stabilizer G a) b) <;>
        cases decide (z ∈ orbit (stabilizer G a) b) <;> simp_all
    · rintro rfl
      obtain ⟨g, hg⟩ := mem_orbit_symm.mp hz
      exact hxa (hg.symm.trans (mem_stabilizer_iff.mp g.property))
    · have hzx : z ∈ orbit (stabilizer G a) b ↔ x ∈ orbit (stabilizer G a) b := by
        rw [← orbit_eq_iff, ← orbit_eq_iff, orbit_eq_iff.mpr hz]
      rwa [decide_eq_decide.mpr hzx]
  rw [hset] at hs
  by_cases hxb : x ∈ orbit (stabilizer G a) b
  · exact hb (orbit_eq_iff.mpr hxb ▸ hs)
  · exact hc (horbit hxa hxb ▸ hs)

/-- **A criterion for the primitivity of an action of rank at most three.** Let `G` act
transitively on `X`, and let `r` be a symmetric relation on `X` such that, for every point `a`,
two points other than `a` lie in one orbit of the stabilizer of `a` as soon as both are related to
`a` or neither is. Then the action is primitive provided that

* for related points `a ≠ x`, some point other than `a` is related to `x` and not to `a`;
* for unrelated points `a ≠ x`, if some point other than `a` is related to `a`, then some such
  point is not related to `x`.

A block containing two points `a ≠ x` contains every point related to `a` as `x` is, and every
point related to `x` as `a` is; the two conditions then put a point of each class of `a` in the
block. No finiteness is assumed, and `r` need not be preserved by `G`. -/
theorem _root_.MulAction.IsPreprimitive.of_rel_of_forall_mem_orbit_stabilizer
    [IsPretransitive G X] (r : X → X → Prop) (hr : ∀ a x, r a x → r x a)
    (horbit : ∀ a x y, x ≠ a → y ≠ a → (r a x ↔ r a y) → y ∈ orbit (stabilizer G a) x)
    (h₁ : ∀ a x, x ≠ a → r a x → ∃ s, s ≠ a ∧ r x s ∧ ¬r a s)
    (h₂ : ∀ a x y, x ≠ a → ¬r a x → y ≠ a → r a y → ∃ s, s ≠ a ∧ r a s ∧ ¬r x s) :
    IsPreprimitive G X := by
  refine ⟨fun {B} hB ↦ ?_⟩
  rcases B.subsingleton_or_nontrivial with hB₁ | ⟨a, ha, x, hx, hax⟩
  · exact Or.inl hB₁
  -- With two points `a ≠ x`, the block contains every `y ≠ a` related to `a` as `x` is.
  have hmem {a x y : X} (ha : a ∈ B) (hx : x ∈ B) (hxa : x ≠ a) (hya : y ≠ a)
      (h : r a x ↔ r a y) : y ∈ B :=
    hB.orbit_stabilizer_subset ha hx (horbit a x y hxa hya h)
  refine Or.inr (Set.eq_univ_of_forall fun y ↦ ?_)
  by_cases hya : y = a
  · exact hya ▸ ha
  by_cases hay : (r a x ↔ r a y)
  · exact hmem ha hx hax.symm hya hay
  -- Otherwise find in the block a point `s ≠ a` related to `a` as `y` is, through the base `x`.
  by_cases hrax : r a x
  · obtain ⟨s, hsa, hxs, has⟩ := h₁ a x hax.symm hrax
    have hs : s ∈ B := by
      by_cases hsx : s = x
      · exact hsx ▸ hx
      · exact hmem hx ha hax hsx (iff_of_true (hr _ _ hrax) hxs)
    exact hmem ha hs hsa hya (iff_of_false has fun h ↦ hay (iff_of_true hrax h))
  · have hray : r a y := by_contra fun h ↦ hay (iff_of_false hrax h)
    obtain ⟨s, hsa, has, hxs⟩ := h₂ a x y hax.symm hrax hya hray
    have hs : s ∈ B := by
      by_cases hsx : s = x
      · exact hsx ▸ hx
      · exact hmem hx ha hax hsx (iff_of_false (fun h ↦ hrax (hr _ _ h)) hxs)
    exact hmem ha hs hsa hya (iff_of_true has hray)

end Suborbits

section Regular

variable {G X : Type*} [Group G] [MulAction G X] [IsQuasiPreprimitive G X]

/-- In a quasi-primitive action, let `N` be a subgroup with a trivial point stabilizer. Then a
nontrivial normal subgroup of the whole group that is contained in `N` is equal to `N`. -/
theorem eq_of_normal_of_le_of_stabilizer_eq_bot {N H : Subgroup G} [H.Normal] {x : X}
    (hx : stabilizer N x = ⊥) (hHN : H ≤ N) (hH : H ≠ ⊥) : H = N := by
  -- A nonidentity element of `H` lies in `N`, so it moves `x`; hence `H` is transitive.
  have : IsPretransitive H X := by
    refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦ hH ?_
    refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
    have hmem : (⟨h, hHN hh⟩ : N) ∈ stabilizer N x := by
      rw [mem_stabilizer_iff, Subgroup.mk_smul, ← Subgroup.mk_smul h hh]
      exact mem_fixedPoints.mp (hfix ▸ Set.mem_univ x) ⟨h, hh⟩
    rw [hx, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  refine le_antisymm hHN fun n hn ↦ ?_
  obtain ⟨⟨h, hh⟩, hhn⟩ := exists_smul_eq H x (n • x)
  -- The elements `h` and `n` of `N` move `x` to the same point, so they are equal.
  have hmem : (⟨h⁻¹ * n, N.mul_mem (N.inv_mem (hHN hh)) hn⟩ : N) ∈ stabilizer N x := by
    rw [mem_stabilizer_iff, Subgroup.mk_smul, mul_smul, inv_smul_eq_iff, ← hhn, Subgroup.mk_smul]
  rw [hx, Subgroup.mem_bot] at hmem
  exact inv_mul_eq_one.mp (congrArg Subtype.val hmem) ▸ hh

/-- In a quasi-primitive action, a normal subgroup `N` with a trivial point stabilizer is
characteristically simple: every nontrivial characteristic subgroup `K` of `N` equals `⊤`. -/
theorem eq_top_of_characteristic_of_stabilizer_eq_bot {N : Subgroup G} [N.Normal] {x : X}
    (hx : stabilizer N x = ⊥) {K : Subgroup N} [K.Characteristic] (hK : K ≠ ⊥) : K = ⊤ := by
  have hmap : K.map N.subtype = N :=
    eq_of_normal_of_le_of_stabilizer_eq_bot hx (Subgroup.map_subtype_le K)
      (by rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective])
  apply Subgroup.map_injective N.subtype_injective
  rw [hmap, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end Regular

section Commutative

variable {G X : Type*} [Group G] [MulAction G X]

open scoped IsMulCommutative IsAddCommutative in
/-- Let `N` be a commutative subgroup of `G` that is transitive on `X`, and let `B` be a block of
`G`. An element of `N` mapping `B` to itself lies in every conjugate of the stabilizer of `B`: it
lies in the normal core of that stabilizer. -/
@[to_additive /-- Let `N` be a commutative additive subgroup of `G` that is transitive on `X`, and
let `B` be a block of `G`. An element of `N` mapping `B` to itself lies in every conjugate of the
stabilizer of `B`: it lies in the normal core of that stabilizer. -/]
theorem _root_.MulAction.IsBlock.mem_normalCore_stabilizer_of_isMulCommutative {N : Subgroup G}
    [IsMulCommutative N] [IsPretransitive N X] {B : Set X} (hB : IsBlock G B) (n : N)
    (hn : (n : G) ∈ stabilizer G B) : (n : G) ∈ (stabilizer G B).normalCore := by
  refine Subgroup.mem_normalCore_iff.mpr fun g ↦ ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact mem_stabilizer_iff.mpr (Set.smul_set_empty)
  -- Choose `m : N` with `g * m` fixing the point `a` of `B`, so that `g * m` maps `B` to itself.
  obtain ⟨m, hm⟩ := exists_smul_eq N a (g⁻¹ • a)
  have hgma : (g * m) • a = a := by
    rw [mul_smul, ← Subgroup.smul_def, hm, smul_inv_smul]
  have hgm : g * m ∈ stabilizer G B :=
    mem_stabilizer_iff.mpr (hB.smul_eq_of_mem ha (by rwa [hgma]))
  -- Conjugation by `m` fixes `n`, so conjugating `n` by `g` is conjugating it by `g * m`.
  have hmn : (m : G) * n * (m : G)⁻¹ = n := by
    rw [← Subgroup.coe_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul, mul_inv_cancel_comm]
  have hconj : g * m * n * (g * m)⁻¹ = g * n * g⁻¹ :=
    calc g * m * n * (g * m)⁻¹
      _ = g * (m * n * (m : G)⁻¹) * g⁻¹ := by simp only [mul_inv_rev, mul_assoc]
      _ = g * n * g⁻¹ := by rw [hmn]
  rw [← hconj]
  exact mul_mem (mul_mem hgm hn) (inv_mem hgm)

open scoped IsMulCommutative IsAddCommutative in
/-- A group `G` acting quasi-primitively on `X` (Mathlib's `MulAction.IsQuasiPreprimitive`: the
action is transitive, and so is every normal subgroup that does not fix every point) and having a
commutative subgroup `N` that is transitive on `X` is preprimitive on `X`. The subgroup `N` is not
assumed normal. -/
@[to_additive /-- An additive group `G` acting quasi-primitively on `X` (Mathlib's
`AddAction.IsQuasiPreprimitive`: the action is transitive, and so is every normal additive
subgroup that does not fix every point) and having a commutative additive subgroup `N` that is
transitive on `X` is preprimitive on `X`. The subgroup `N` is not assumed normal. -/]
theorem _root_.Subgroup.isPreprimitive_of_isMulCommutative_of_isPretransitive
    [IsQuasiPreprimitive G X] (N : Subgroup G) [IsMulCommutative N] [IsPretransitive N X] :
    IsPreprimitive G X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · exact .of_subsingleton
  refine .of_isTrivialBlock_base a fun {B} ha hB ↦ or_iff_not_imp_right.mpr fun hBuniv ↦ ?_
  -- The largest normal subgroup of `G` mapping the block `B` to itself is not transitive, since
  -- `B` is not the whole of `X`; so it fixes every point.
  have hfix : fixedPoints (stabilizer G B).normalCore X = Set.univ := by
    by_contra hne
    have := IsQuasiPreprimitive.isPretransitive_of_normal hne
    refine hBuniv (Set.eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨k, rfl⟩ := exists_smul_eq (stabilizer G B).normalCore a x
    have hk : (k : G) • B = B := mem_stabilizer_iff.mp (Subgroup.normalCore_le _ k.property)
    have hka : (k : G) • a ∈ (k : G) • B := Set.smul_mem_smul_set ha
    rwa [hk, ← Subgroup.smul_def] at hka
  -- An element `n` of `N` mapping `a` into `B` maps `B` to itself, so it lies in that normal
  -- subgroup and fixes `a`. Hence `a` is the only point of `B`.
  have hN (n : N) (hn : n • a ∈ B) : n • a = a := by
    rw [Subgroup.smul_def] at hn ⊢
    have hfixed := mem_fixedPoints.mp (hfix.ge (Set.mem_univ a))
      ⟨n, hB.mem_normalCore_stabilizer_of_isMulCommutative n
        (mem_stabilizer_iff.mpr (hB.smul_eq_of_mem ha hn))⟩
    rwa [Subgroup.mk_smul] at hfixed
  intro x hx y hy
  obtain ⟨n, rfl⟩ := exists_smul_eq N a x
  obtain ⟨m, rfl⟩ := exists_smul_eq N a y
  rw [hN n hx, hN m hy]

end Commutative

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
  [IsPreprimitive G X]

/-- In a faithful primitive action, the fixed-point set of a nontrivial point stabilizer is the
singleton consisting of that point. -/
@[simp]
theorem fixedPoints_stabilizer_eq_singleton (a : X) (ha : stabilizer G a ≠ ⊥) :
    fixedPoints (stabilizer G a) X = {a} := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_) (Set.singleton_subset_iff.mpr fun g ↦ g.property)
  -- By faithfulness, the nontrivial stabilizer moves some point; in particular `X` is nontrivial.
  have hfix := fixedPoints_ne_univ_of_ne_bot (α := X) ha
  have : Nontrivial X := nontrivial_of_fixedPoints_ne_univ hfix
  have hco := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G a
  obtain ⟨g, rfl⟩ := exists_smul_eq G a b
  -- The stabilizer of `g • a` contains the maximal stabilizer of `a`, so the two are equal.
  have heq : stabilizer G (g • a) = stabilizer G a :=
    (hco.le_iff_eq (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (g • a)).ne_top).mp
      fun h hh ↦ hb ⟨h, hh⟩
  -- Hence `g` normalizes the stabilizer of `a`. If `g` moved `a`, maximality would make the
  -- stabilizer normal, hence transitive by quasi-primitivity, although it fixes `a`.
  by_contra hga
  have : (stabilizer G a).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    refine hco.2 _ (lt_iff_le_and_exists_mem_notMem.mpr ⟨Subgroup.le_normalizer, g, ?_, hga⟩)
    rw [Subgroup.mem_normalizer_iff]
    intro h
    conv_rhs => rw [← heq]
    simp [mul_smul]
  obtain ⟨h, hh⟩ :=
    (IsQuasiPreprimitive.isPretransitive_of_normal hfix).exists_smul_eq a (g • a)
  exact hga (hh.symm.trans (mem_stabilizer_iff.mp h.property))

/-- A nontrivial point stabilizer in a faithful primitive action moves every other point. -/
theorem exists_mem_stabilizer_smul_ne (a : X) (ha : stabilizer G a ≠ ⊥) {b : X}
    (hab : b ≠ a) : ∃ g : G, g ∈ stabilizer G a ∧ g • b ≠ b := by
  have hb : b ∉ fixedPoints (stabilizer G a) X := by
    rwa [fixedPoints_stabilizer_eq_singleton a ha]
  simpa [mem_fixedPoints] using hb

omit [FaithfulSMul G X] in
/-- In a primitive action on a finite set, let `N` be a normal subgroup that acts faithfully. If
some nonidentity element of `N` fixes the point `a`, then the elements of `N` fixing `a` have no
other common fixed point. For `N = ⊤` this is `fixedPoints_stabilizer_eq_singleton`. -/
@[simp]
theorem fixedPoints_stabilizer_eq_singleton_of_normal [Finite X] {N : Subgroup G} [N.Normal]
    [FaithfulSMul N X] (a : X) (ha : stabilizer N a ≠ ⊥) :
    fixedPoints (stabilizer N a) X = {a} := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_) (Set.singleton_subset_iff.mpr fun g ↦
    (Subgroup.smul_def g a).trans (mem_stabilizer_iff.mp g.property))
  have hN : N ≠ ⊥ := by
    rintro rfl
    exact ha (Subsingleton.elim _ _)
  have : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN
  have : Nonempty X := ⟨a⟩
  -- The stabilizers of `a` and of `b` in `N` have the same finite index, so they are equal.
  have hle : stabilizer N a ≤ stabilizer N b := fun n hn ↦
    mem_stabilizer_iff.mpr ((Subgroup.mk_smul n hn b).symm.trans (mem_fixedPoints.mp hb ⟨n, hn⟩))
  have : (stabilizer N b).FiniteIndex :=
    ⟨by rw [index_stabilizer_of_transitive]; exact Nat.card_pos.ne'⟩
  have heq : stabilizer N a = stabilizer N b :=
    Subgroup.eq_of_index_dvd_index hle
      (by rw [index_stabilizer_of_transitive, index_stabilizer_of_transitive])
  -- The points with this stabilizer in `N` form a block containing `a` and `b`.
  rcases (IsBlock.setOf_stabilizer_eq_of_normal (N := N) a).subsingleton_or_eq_univ with hs | hu
  · exact hs (Set.mem_ofPred.mpr heq.symm) (Set.mem_ofPred.mpr rfl)
  · -- The block is everything, so the stabilizer of `a` in `N` fixes every point.
    refine (fixedPoints_ne_univ_of_ne_bot (α := X) ha (Set.eq_univ_iff_forall.mpr fun z ↦
      mem_fixedPoints.mpr fun n ↦ ?_)).elim
    have hz : z ∈ {z : X | stabilizer N z = stabilizer N a} := hu ▸ Set.mem_univ z
    rw [Subgroup.smul_def, ← mem_stabilizer_iff, Set.mem_ofPred.mp hz]
    exact n.property

omit [FaithfulSMul G X] in
/-- In a primitive action on a finite set, let the stabilizer of `x` act quasi-primitively on its
orbit `O` of `y`, and let `N` be a normal subgroup that acts faithfully and in which the
stabilizer of `x` is nontrivial. Then the elements of `N` fixing `x` act transitively on `O`. -/
theorem isPretransitive_subgroupOf_stabilizer_orbit [Finite X] {x : X} (y : X)
    [IsQuasiPreprimitive (stabilizer G x) (orbit (stabilizer G x) y)]
    {N : Subgroup G} [N.Normal] [FaithfulSMul N X] (hN : stabilizer N x ≠ ⊥) :
    IsPretransitive (N.subgroupOf (stabilizer G x)) (orbit (stabilizer G x) y) := by
  have hM : (N.subgroupOf (stabilizer G x)).Normal := Subgroup.Normal.subgroupOf ‹_› _
  by_cases hyx : y = x
  · -- The orbit of `x` under its own stabilizer is a single point.
    subst hyx
    have : Subsingleton (orbit (stabilizer G y) y) :=
      (subsingleton_orbit_iff_mem_fixedPoints.mpr (mem_fixedPoints.mpr fun g ↦
        (Subgroup.smul_def g y).trans (mem_stabilizer_iff.mp g.property))).coe_sort
    infer_instance
  -- Otherwise the elements of `N` fixing `x` would all fix `y`, a second fixed point.
  refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦ hyx ?_
  have hmem : y ∈ fixedPoints (stabilizer N x) X := by
    refine mem_fixedPoints.mpr fun n ↦ ?_
    have hn : (n : G) ∈ stabilizer G x :=
      mem_stabilizer_iff.mpr ((Subgroup.smul_def (n : N) x).symm.trans
        (mem_stabilizer_iff.mp n.property))
    have hy := mem_fixedPoints.mp
      (hfix ▸ Set.mem_univ (⟨y, mem_orbit_self y⟩ : orbit (stabilizer G x) y))
      ⟨⟨n, hn⟩, Subgroup.mem_subgroupOf.mpr (n : N).property⟩
    rw [Subtype.ext_iff, Subgroup.smul_def, orbit.coe_smul, Subgroup.mk_smul] at hy
    rw [Subgroup.smul_def, Subgroup.smul_def]
    exact hy
  rwa [fixedPoints_stabilizer_eq_singleton_of_normal x hN, Set.mem_singleton_iff] at hmem

omit [FaithfulSMul G X] in
/-- In a primitive action on a finite set, let the stabilizer of `x` act quasi-primitively on its
orbit of `y`, and let `N` be a normal subgroup that acts faithfully and in which the stabilizer
of `x` is nontrivial. Then the length of this orbit divides the order of the stabilizer of `x`
in `N`. -/
theorem natCard_orbit_stabilizer_dvd_natCard_stabilizer_of_normal [Finite X] {x : X} (y : X)
    [IsQuasiPreprimitive (stabilizer G x) (orbit (stabilizer G x) y)]
    {N : Subgroup G} [N.Normal] [FaithfulSMul N X] (hN : stabilizer N x ≠ ⊥) :
    Nat.card (orbit (stabilizer G x) y) ∣ Nat.card (stabilizer N x) := by
  have := isPretransitive_subgroupOf_stabilizer_orbit y hN
  have : Nonempty (orbit (stabilizer G x) y) := (nonempty_orbit y).to_subtype
  -- Both subgroups are copies of the intersection of `N` with the stabilizer of `x`.
  have hcard : Nat.card (N.subgroupOf (stabilizer G x)) = Nat.card (stabilizer N x) := by
    rw [← stabilizer_subgroupOf, ← Subgroup.inf_subgroupOf_right N,
      ← Subgroup.inf_subgroupOf_left (stabilizer G x) N]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv).trans
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
  exact hcard ▸ natCard_dvd_natCard_of_isPretransitive (N.subgroupOf (stabilizer G x))

omit [FaithfulSMul G X] [IsPreprimitive G X] in
/-- Let `K` be a subgroup of a group acting on `X` such that `K` and its centralizer act
faithfully. If `K` acts primitively and not freely, its centralizer is trivial: an element of the
centralizer preserves the fixed-point set of a nontrivial point stabilizer of `K`, which is one
point, and the centralizer acts freely. When the whole group acts faithfully, so does every
subgroup. -/
theorem _root_.Subgroup.centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul (K : Subgroup G)
    [FaithfulSMul K X] [FaithfulSMul (Subgroup.centralizer (K : Set G)) X] [IsPreprimitive K X]
    (hK : ¬ IsCancelSMul K X) : Subgroup.centralizer (K : Set G) = ⊥ := by
  rw [isCancelSMul_iff_stabilizer_eq_bot, not_forall] at hK
  obtain ⟨a, ha⟩ := hK
  refine (Subgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  have hfix : (⟨c, hc⟩ : Subgroup.centralizer (K : Set G)) • a ∈ fixedPoints (stabilizer K a) X :=
    mem_fixedPoints.mpr fun g ↦ by
      rw [Subgroup.smul_def g]
      exact mem_stabilizer_iff.mp ((stabilizer_smul_eq_right _ a).ge g.property)
  rw [fixedPoints_stabilizer_eq_singleton a ha, Set.mem_singleton_iff] at hfix
  exact congrArg Subtype.val (isCancelSMul_iff_eq_one_of_smul_eq.mp inferInstance ⟨c, hc⟩ a hfix)

end TauCeti.MulAction
