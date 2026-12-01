/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
public import TauCeti.GroupTheory.Complement.Overgroups
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Point stabilizers of a group with a regular normal subgroup

Let a group `G` act on `Ω`, let `N` be a normal subgroup of `G` that acts regularly on `Ω`
(`MulAction.IsPretransitive N Ω` and `IsCancelSMul N Ω`), and let `a : Ω`. The base-point
bijection `MulAction.regularEquiv N a : N ≃ Ω`, `n ↦ n • a`, identifies `Ω` with `N`, and under
this identification the stabilizer of `a` in `G` acts on `N` by conjugation: `g • (n • a)` is
`(g * n * g⁻¹) • a` for `g` fixing `a` (`MulAction.smul_regularEquiv_of_mem_stabilizer`).
Properties of the action of `G` on `Ω` then become properties of the conjugation action of the
stabilizer on `N`.

The group that acts on `N` is the image `(stabilizer G a).map MulAut.conjNormal` of the stabilizer
in `MulAut N`, through Mathlib's action of `MulAut N` on `N`. It fixes `1`, so it acts on the
elements of `N` other than `1`, which form `SubMulAction.complFixedPoint _ (1 : N) smul_one`. The
base-point bijection restricts to a bijection from these elements to the points other than `a`,
Mathlib's `SubMulAction.ofStabilizer G a`, which is equivariant along the surjection from the
stabilizer onto its image.

Multiple transitivity and multiple primitivity are Mathlib's predicates
`MulAction.IsMultiplyPretransitive` and `MulAction.IsMultiplyPreprimitive`, and primitivity is
`MulAction.IsPreprimitive`. None of them asks for a minimum number of points: an action on fewer
than `k` points is `k`-pretransitive, and an action on at most one point is preprimitive.

* The group `G` is `(k + 1)`-pretransitive on `Ω` if and only if the image of the stabilizer is
  `k`-pretransitive on the elements of `N` other than `1`. For `k = 1`: `G` is 2-pretransitive if
  and only if any two elements of `N` other than `1` are conjugate under the stabilizer of `a`.
* For `k ≥ 1`, the group `G` is `(k + 1)`-preprimitive on `Ω` if and only if the image of the
  stabilizer is `k`-preprimitive on the elements of `N` other than `1`.
* The blocks of `G` containing `a` correspond to the subgroups of `N` closed under conjugation by
  the elements of the stabilizer of `a`: a subgroup `M` goes to the set of points `m • a` with
  `m ∈ M`. So `G` is preprimitive if and only if `⊥` and `⊤` are the only such subgroups.

## Main definitions

* `Subgroup.regularEquivOfStabilizer`: the bijection from the elements of `N` other than `1` to
  the points other than `a`.
* `Subgroup.ofStabilizerRegularMap`: its inverse, as an equivariant map along the surjection from
  the stabilizer of `a` onto its image in `MulAut N`.
* `Subgroup.invariantSubgroupOrderIsoBlockMem`: the order isomorphism from the subgroups of `N`
  closed under conjugation by the elements of the stabilizer of `a` to the blocks containing `a`.

## Main results

* `MonoidHom.subgroupMap_smul`: the image `f.subgroupMap H h` of an element of a subgroup acts as
  `f h`.
* `Subgroup.regularEquivOfStabilizer_smul`, `Subgroup.regularEquivOfStabilizer_symm_smul`: the
  bijection and its inverse carry conjugation by an element of the stabilizer of `a` to its action
  on the points other than `a`.
* `Subgroup.isMultiplyPretransitive_succ_iff_of_regular_normal`,
  `Subgroup.isMultiplyPretransitive_two_iff_of_regular_normal`,
  `Subgroup.isMultiplyPreprimitive_succ_iff_of_regular_normal`: the criteria for multiple
  pretransitivity and multiple preprimitivity.
* `Subgroup.mem_invariantSubgroupOrderIsoBlockMem_symm_apply`,
  `Subgroup.coe_invariantSubgroupOrderIsoBlockMem_apply`: the subgroup of a block `B` consists of
  the `n` with `n • a ∈ B`, and the block of a subgroup `M` is the image of `M` under the
  base-point bijection.
* `Subgroup.isPreprimitive_iff_of_regular_normal`: the criterion for preprimitivity.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for regular normal subgroups and the conjugation action of a point
  stabilizer.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and the opening of §7.2.
-/

public section

open MulAction
open scoped Pointwise

/-- The image `f.subgroupMap H h` in `H.map f` of an element `h` of a subgroup `H` acts as
`f h`. -/
@[simp]
theorem MonoidHom.subgroupMap_smul {G G' X : Type*} [Group G] [Group G'] [SMul G' X]
    (f : G →* G') (H : Subgroup G) (h : H) (x : X) : f.subgroupMap H h • x = f (h : G) • x :=
  (rfl)

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G) [N.Normal]
  [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω)

/-- For a normal subgroup `N` of `G` acting regularly on `Ω` and a point `a`, the base-point
bijection `n ↦ n • a` restricted to the elements of `N` other than `1`, which it sends to the
points other than `a`. The elements of `N` other than `1` are taken with the action of the image
of the stabilizer of `a` in `MulAut N`, which acts on them by conjugation. -/
noncomputable def regularEquivOfStabilizer :
    SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one ≃ SubMulAction.ofStabilizer G a :=
  (regularEquiv N a).subtypeEquiv fun _ ↦ by
    rw [SubMulAction.mem_complFixedPoint, SubMulAction.mem_ofStabilizer_iff]
    exact ((regularEquiv N a).injective.ne_iff' (regularEquiv_one N a)).symm

/-- The bijection `regularEquivOfStabilizer N a` sends `n` to `n • a`. -/
@[simp]
theorem coe_regularEquivOfStabilizer_apply
    (n : SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one) :
    (regularEquivOfStabilizer N a n : Ω) = (n : N) • a :=
  regularEquiv_apply a (n : N)

/-- The inverse of `regularEquivOfStabilizer N a` sends a point `b` to its coordinate, the unique
`n : N` with `n • a = b`. -/
@[simp]
theorem coe_regularEquivOfStabilizer_symm_apply (b : SubMulAction.ofStabilizer G a) :
    ((regularEquivOfStabilizer N a).symm b : N) = (regularEquiv N a).symm b :=
  (rfl)

/-- The bijection `regularEquivOfStabilizer N a` carries conjugation by an element `g` of the
stabilizer of `a` to the action of `g` on the points other than `a`. -/
@[simp]
theorem regularEquivOfStabilizer_smul (g : stabilizer G a)
    (n : SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one) :
    regularEquivOfStabilizer N a
        (MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a) g • n) =
      g • regularEquivOfStabilizer N a n :=
  Subtype.ext <| by
    simpa [Subgroup.smul_def] using (smul_regularEquiv_of_mem_stabilizer g.property (n : N)).symm

/-- For a normal subgroup `N` of `G` acting regularly on `Ω` and a point `a`, the map sending a
point other than `a` to its coordinate in `N`, the inverse of `regularEquivOfStabilizer N a`, as
an equivariant map along the surjection from the stabilizer of `a` onto its image in
`MulAut N`. -/
noncomputable def ofStabilizerRegularMap :
    SubMulAction.ofStabilizer G a
      →ₑ[MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a)]
      SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
        smul_one where
  toFun := (regularEquivOfStabilizer N a).symm
  map_smul' g b := (Equiv.symm_apply_eq _).mpr <| by
    rw [regularEquivOfStabilizer_smul, Equiv.apply_symm_apply]

/-- The equivariant map `ofStabilizerRegularMap N a` is the inverse of
`regularEquivOfStabilizer N a`. -/
@[simp]
theorem ofStabilizerRegularMap_apply (b : SubMulAction.ofStabilizer G a) :
    ofStabilizerRegularMap N a b = (regularEquivOfStabilizer N a).symm b :=
  (rfl)

/-- The inverse of `regularEquivOfStabilizer N a` carries the action of an element `g` of the
stabilizer of `a` on the points other than `a` to conjugation by `g`. -/
@[simp]
theorem regularEquivOfStabilizer_symm_smul (g : stabilizer G a)
    (b : SubMulAction.ofStabilizer G a) :
    (regularEquivOfStabilizer N a).symm (g • b) =
      MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a) g •
        (regularEquivOfStabilizer N a).symm b := by
  simpa only [ofStabilizerRegularMap_apply] using map_smulₛₗ (ofStabilizerRegularMap N a) g b

/-- The equivariant map `ofStabilizerRegularMap N a` is bijective. -/
theorem ofStabilizerRegularMap_bijective : Function.Bijective (ofStabilizerRegularMap N a) :=
  (regularEquivOfStabilizer N a).symm.bijective

/-- Let `N` be a normal subgroup of `G` acting regularly on `Ω`, and `a : Ω`. Then `G` is
`(k + 1)`-pretransitive on `Ω` (Mathlib's `MulAction.IsMultiplyPretransitive`, which asks for no
minimum number of points) if and only if the image of the stabilizer of `a` in `MulAut N` is
`k`-pretransitive on the elements of `N` other than `1`. -/
theorem isMultiplyPretransitive_succ_iff_of_regular_normal (k : ℕ) :
    IsMultiplyPretransitive G Ω (k + 1) ↔
      IsMultiplyPretransitive ((stabilizer G a).map (MulAut.conjNormal (H := N)))
        (SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
          smul_one) k :=
  have : IsPretransitive G Ω := .of_isScalarTower N
  SubMulAction.ofStabilizer.isMultiplyPretransitive.trans
    (IsPretransitive.of_embedding_congr (MonoidHom.subgroupMap_surjective _ _)
      (ofStabilizerRegularMap_bijective N a))

/-- Let `N` be a normal subgroup of `G` acting regularly on `Ω`, and `a : Ω`. For `k ≥ 1`, the
group `G` is `(k + 1)`-preprimitive on `Ω` (Mathlib's `MulAction.IsMultiplyPreprimitive`, which
asks for no minimum number of points) if and only if the image of the stabilizer of `a` in
`MulAut N` is `k`-preprimitive on the elements of `N` other than `1`. -/
theorem isMultiplyPreprimitive_succ_iff_of_regular_normal {k : ℕ} (hk : 1 ≤ k) :
    IsMultiplyPreprimitive G Ω (k + 1) ↔
      IsMultiplyPreprimitive ((stabilizer G a).map (MulAut.conjNormal (H := N)))
        (SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
          smul_one) k :=
  have : IsPretransitive G Ω := .of_isScalarTower N
  (isMultiplyPreprimitive_succ_iff_ofStabilizer G Ω hk).trans
    (isMultiplyPreprimitive_congr (MonoidHom.subgroupMap_surjective _ _)
      (ofStabilizerRegularMap_bijective N a))

/-- Let `N` be a normal subgroup of `G` acting regularly on `Ω`, and `a : Ω`. Then `G` is
2-pretransitive on `Ω` (Mathlib's `MulAction.IsMultiplyPretransitive`, which asks for no minimum
number of points) if and only if any two elements of `N` other than `1` are conjugate under the
stabilizer of `a`. -/
theorem isMultiplyPretransitive_two_iff_of_regular_normal :
    IsMultiplyPretransitive G Ω 2 ↔ ∀ m n : N, m ≠ 1 → n ≠ 1 →
      ∃ g ∈ stabilizer G a, MulAut.conjNormal g m = n := by
  rw [isMultiplyPretransitive_succ_iff_of_regular_normal N a 1, is_one_pretransitive_iff]
  refine ⟨fun h m n hm hn ↦ ?_, fun h ↦ ⟨fun m n ↦ ?_⟩⟩
  · obtain ⟨σ, he⟩ := h.exists_smul_eq
      ⟨m, SubMulAction.mem_complFixedPoint.mpr hm⟩ ⟨n, SubMulAction.mem_complFixedPoint.mpr hn⟩
    obtain ⟨g, rfl⟩ := MonoidHom.subgroupMap_surjective MulAut.conjNormal (stabilizer G a) σ
    exact ⟨g, g.property, by simpa using Subtype.ext_iff.mp he⟩
  · obtain ⟨g, hg, hmn⟩ := h m n (SubMulAction.mem_complFixedPoint.mp m.property)
      (SubMulAction.mem_complFixedPoint.mp n.property)
    exact ⟨MonoidHom.subgroupMap MulAut.conjNormal (stabilizer G a) ⟨g, hg⟩,
      Subtype.ext (by simpa using hmn)⟩

/-- For a normal subgroup `N` of `G` acting regularly on `Ω` and a point `a`, the subgroups of `N`
closed under conjugation by the elements of the stabilizer of `a` correspond to the blocks of `G`
containing `a`: a subgroup `M` goes to the set of points `m • a` with `m ∈ M`, and a block `B` goes
back to the subgroup of the `n : N` with `n • a ∈ B`. -/
noncomputable def invariantSubgroupOrderIsoBlockMem :
    {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M} ≃o BlockMem G a :=
  haveI : IsPretransitive G Ω := .of_isScalarTower N
  (N.isComplement'_stabilizer_of_regular a).invariantSubgroupOrderIsoIci.trans
    (block_stabilizerOrderIso G a).symm

variable {N a} in
/-- The subgroup of `N` corresponding to a block `B` containing `a` consists of the `n : N` with
`n • a ∈ B`. -/
@[simp]
theorem mem_invariantSubgroupOrderIsoBlockMem_symm_apply {B : BlockMem G a} {n : N} :
    n ∈ ((invariantSubgroupOrderIsoBlockMem N a).symm B).val ↔ n • a ∈ B.val := by
  -- Mathlib's `block_stabilizerOrderIso` has no `simps` lemmas: by definition it sends a block
  -- `B` containing `a` to the stabilizer of the set `B`.
  have hB : ((invariantSubgroupOrderIsoBlockMem N a).symm B).val =
      (stabilizer G B.val).subgroupOf N :=
    (N.isComplement'_stabilizer_of_regular a).coe_invariantSubgroupOrderIsoIci_symm_apply _
  rw [hB, mem_subgroupOf, Subgroup.smul_def]
  exact ⟨fun hn ↦ mem_stabilizer_iff.mp hn ▸ Set.smul_mem_smul_set B.property.1,
    fun hn ↦ B.property.2.smul_eq_of_mem B.property.1 hn⟩

/-- The block corresponding to a subgroup `M` of `N` closed under conjugation by the elements of
the stabilizer of `a` is the image of `M` under the base-point bijection, the set of points
`m • a` with `m ∈ M`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoBlockMem_apply
    (M : {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
    (invariantSubgroupOrderIsoBlockMem N a M : Set Ω) = regularEquiv N a '' (M : Set N) := by
  ext b
  have h := mem_invariantSubgroupOrderIsoBlockMem_symm_apply
    (B := invariantSubgroupOrderIsoBlockMem N a M) (n := (regularEquiv N a).symm b)
  rw [OrderIso.symm_apply_apply, regularEquiv_symm_smul] at h
  exact h.symm.trans Set.mem_image_equiv.symm

/-- Let `N` be a normal subgroup of `G` acting regularly on `Ω`, and `a : Ω`. Then `G` is
preprimitive on `Ω` (Mathlib's `MulAction.IsPreprimitive`, which holds for an action on at most
one point) if and only if `⊥` and `⊤` are the only subgroups of `N` closed under conjugation by
the elements of the stabilizer of `a`. -/
theorem isPreprimitive_iff_of_regular_normal :
    IsPreprimitive G Ω ↔ ∀ M : Subgroup N,
      (∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have : IsPretransitive G Ω := .of_isScalarTower N
  have htriv (M : {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
      IsTrivialBlock (invariantSubgroupOrderIsoBlockMem N a M : Set Ω) ↔
        M.val = ⊥ ∨ M.val = ⊤ := by
    have hbot : (regularEquiv N a '' (M.val : Set N)).Subsingleton ↔ M.val = ⊥ :=
      (regularEquiv N a).injective.subsingleton_image_iff.trans
        ⟨fun h ↦ have : Subsingleton M.val := h.coe_sort
          M.val.eq_bot_of_subsingleton,
          fun h ↦ h ▸ Set.subsingleton_singleton⟩
    have htop : regularEquiv N a '' (M.val : Set N) = Set.univ ↔ M.val = ⊤ := by
      rw [← coe_eq_univ, ← (regularEquiv N a).image_eq_iff_eq (s := (M.val : Set N)),
        Set.image_univ, Equiv.range_eq_univ]
    rw [coe_invariantSubgroupOrderIsoBlockMem_apply, IsTrivialBlock, hbot, htop]
  refine ⟨fun h M hM ↦ (htriv ⟨M, hM⟩).mp (h.isTrivialBlock_of_isBlock
      (invariantSubgroupOrderIsoBlockMem N a ⟨M, hM⟩).property.2),
    fun h ↦ IsPreprimitive.of_isTrivialBlock_base a fun hb hB ↦ ?_⟩
  have ht := (htriv ((invariantSubgroupOrderIsoBlockMem N a).symm ⟨_, hb, hB⟩)).mpr (h _
    ((invariantSubgroupOrderIsoBlockMem N a).symm ⟨_, hb, hB⟩).property)
  rwa [OrderIso.apply_symm_apply] at ht

end Subgroup
