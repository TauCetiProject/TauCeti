/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Torsion.Basic
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Manifold.GroupAction.GermKernel
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Geometry.Lie.Subgroup.Torus.Torsion
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Effective

/-!
# Effective actions of compact commutative Lie groups are generically locally free

Let a compact commutative Lie group `G`, such as a torus, act smoothly and effectively on a
connected Hausdorff manifold `M` without boundary. This file proves that the action is locally
free on a dense open set of points: there is a dense open `U ⊆ M` such that the isotropy algebra
`𝔤_x = {ξ | ξ_M(x) = 0}` is trivial, equivalently the stabilizer `G_x` is discrete, at every
`x ∈ U` (`TauCeti.Lie.exists_isOpen_dense_forall_isotropy_eq_bot`). In particular a nonempty such
`M` has a point at which the action is locally free.

The proof uses the elements of order two. In a compact commutative Lie group the elements `g` with
`g ^ n = 1`, for `n ≠ 0`, form a closed subgroup whose Lie algebra is trivial, since
`exp (t ξ / n) ^ n = exp (t ξ)`; so it is discrete and compact, hence finite
(`TauCeti.Lie.finite_setOf_pow_eq_one`). If `ξ ∈ 𝔤_x` is nonzero, the closed
one-parameter subgroup `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`; it is a torus of
positive dimension, a product of at least one circle, so it contains an element `g ≠ 1` with
`g ^ 2 = 1` (`TauCeti.Lie.IsTorus.exists_sq_eq_one_ne_one`,
`TauCeti.Lie.exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot`). So every point
that is not locally free lies in the fixed set of one of the finitely many involutions of `G`. By
the identity principle for elements of finite order (`TauCeti.isClopen_interior_fixedBy`), the
fixed set of an involution has clopen interior, which on the connected manifold `M` is empty
unless the involution acts trivially, that is, unless it is `1`, by effectiveness. The fixed sets
are closed, so their finite union is a closed nowhere dense set, and its complement is the dense
open set `U`.

Commutativity cannot be dropped: `SO(3)` acts effectively on the sphere `S²`, and every
stabilizer is a circle.

## Main results

* `TauCeti.Lie.exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot`: for a smooth action of a
  compact Lie group, a point with nontrivial isotropy algebra is fixed by an element `g ≠ 1` with
  `g ^ 2 = 1`.
* `TauCeti.Lie.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`: for a smooth action of a
  compact Lie group, each nontrivial stabilizer contains a nonidentity element of finite order.
* `TauCeti.Lie.exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy`: for a smooth action
  of a compact Lie group, a point whose isotropy algebra contains an element `ξ` with `ξ_M ≠ 0` is
  fixed by an element of finite order that moves some point of `M`.
* `TauCeti.Lie.exists_isOpen_dense_forall_isotropy_eq_bot`: an effective smooth action of a
  compact commutative Lie group on a connected manifold is locally free on a dense open set.
* `TauCeti.Lie.dense_setOf_isotropy_eq_bot`, `TauCeti.Lie.exists_isotropy_eq_bot`: the locally
  free points are dense, and there is one when `M` is nonempty.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  § 3 (principal orbits), whose principal orbit theorem implies this statement.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 27 (effective torus actions and the bound `dim T ≤ ½ dim M`).
-/

public section

noncomputable section

open MulAction Set
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E]

section Action

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- **A point with nontrivial isotropy is fixed by an involution.** For a smooth action of a
compact Lie group, if `ξ_M(x) = 0` for some `ξ ≠ 0`, then the closed one-parameter subgroup
`T_ξ` fixes `x`. It is a torus of positive dimension, so it contains an element `g ≠ 1` with
`g ^ 2 = 1`, and this element fixes `x`. -/
theorem exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot [CompactSpace G] {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥) :
    ∃ g : G, g ^ 2 = 1 ∧ g ≠ 1 ∧ g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ξ ≠ 0 := by
    by_contra! h
    exact hx ((LieSubalgebra.eq_bot_iff _).2 h)
  have hle : closedOneParameterSubgroup ξ ≤ stabilizer G x :=
    (mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le (I' := I')).1 hξ
  -- `T_ξ` is a nontrivial torus, since `exp (t ξ) ≠ 1` for some `t`.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, mulInvariantExp (I := I) (t • ξ) ≠ 1 := by
    by_contra! h
    exact hξ0 (forall_mulInvariantExp_smul_eq_one_iff.1 h)
  have hne : closedOneParameterSubgroup ξ ≠ ⊥ := fun h ↦ ht (Subgroup.mem_bot.1
    (h ▸ mulInvariantExp_smul_mem_closedOneParameterSubgroup ξ t))
  obtain ⟨g, hg, hg2, hg1⟩ := (isTorus_closedOneParameterSubgroup ξ).exists_sq_eq_one_ne_one I hne
  exact ⟨g, hg2, hg1, hle hg⟩

omit [FiniteDimensional ℝ E] in
include I I' in
variable (I) in
/-- **Nontrivial stabilizers contain nontrivial elements of finite order.** For a smooth action of
a compact Lie group on a possibly non-Hausdorff Banach manifold, a point with nontrivial
stabilizer is fixed by an element `g ≠ 1` of finite order. If the isotropy algebra is trivial, the
stabilizer is compact and discrete, hence finite. Otherwise an involution fixes the point. -/
theorem exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot [CompactSpace G]
    {x : M} (hx : stabilizer G x ≠ ⊥) :
    ∃ g : G, IsOfFinOrder g ∧ g ≠ 1 ∧ g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold G I
  by_cases hiso : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥
  · have : T1Space M := I'.t1Space M
    have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp
      (isClosed_stabilizer
        (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).continuous).isCompact
    have : DiscreteTopology (stabilizer G x) :=
      discreteTopology_stabilizer_iff_isotropy_eq_bot.2 hiso
    have : Finite (stabilizer G x) := finite_of_compact_of_discrete
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hx
    exact ⟨g, (stabilizer G x).subtype.isOfFinOrder (isOfFinOrder_of_finite g),
      fun h ↦ hg (Subtype.ext h), g.property⟩
  · obtain ⟨g, hg2, hg1, hgx⟩ := exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot hiso
    exact ⟨g, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hg2⟩, hg1, hgx⟩

omit [FiniteDimensional ℝ E] in
variable [CompleteSpace E] in
/-- **A point with isotropy beyond the kernel is fixed by a nontrivially acting element of finite
order.** For a smooth action of a compact Lie group, if `ξ_M(x) = 0` for some `ξ` whose vector
field `ξ_M` does not vanish identically, then some element `g` of finite order fixes `x` and moves
some point of `M`. -/
theorem exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy [CompactSpace G]
    {x : M} {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (hξ0 : InfinitesimalAction.fundamental I G I' M ξ ≠ 0) :
    ∃ g : G, IsOfFinOrder g ∧ g • x = x ∧ ∃ y : M, g • y ≠ y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hle : closedOneParameterSubgroup ξ ≤ stabilizer G x :=
    (mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le (I' := I')).1 hξ
  by_contra! h
  -- The kernel is the intersection of closed stabilizers. It contains the points of finite
  -- order of the torus `T_ξ`, hence all of `T_ξ`.
  have : T1Space M := I'.t1Space M
  have hclosed := isClosed_ker_toPermHom G M fun y ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) y).continuous
  have hsub : closedOneParameterSubgroup ξ ≤ (toPermHom G M).ker :=
    ((isTorus_closedOneParameterSubgroup ξ).subset_closure_setOf_isOfFinOrder I).trans
      (closure_minimal (fun g hg ↦ mem_ker_toPermHom_iff.2 (h g hg.2 (hle hg.1))) hclosed)
  refine hξ0 ?_
  exact (InfinitesimalAction.mem_ker_toLinearMap_iff _).1
    (InfinitesimalAction.mem_ker_toLinearMap_fundamental_iff.2 fun t ↦
      mem_ker_toPermHom_iff.1 (hsub (mulInvariantExp_smul_mem_closedOneParameterSubgroup ξ t)))

variable [I'.Boundaryless] [T2Space M]

/-- **Effective actions of compact commutative Lie groups are generically locally free.** For an
effective smooth action of a compact commutative Lie group, such as a torus, on a connected
Hausdorff manifold without boundary, the isotropy algebra `𝔤_x` is trivial on a dense open set of
points `x`. The complement of the union of the fixed sets of the finitely many involutions `g ≠ 1`
is such a set. -/
theorem exists_isOpen_dense_forall_isotropy_eq_bot [CompactSpace G] [IsMulCommutative G]
    [FaithfulSMul G M] [PreconnectedSpace M] :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  let S := {g : G | g ^ 2 = 1 ∧ g ≠ 1}
  have : Finite S :=
    ((finite_setOf_pow_eq_one I two_ne_zero).subset fun g (hg : g ∈ S) ↦ hg.1).to_subtype
  have hsmooth (g : G) : ContMDiff I' I' 1 fun x : M ↦ g • x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞) g).of_le ENat.LEInfty.out
  have hclosed (g : S) : IsClosed (fixedBy M (g : G)) :=
    isClosed_fixedPoints (hsmooth g).continuous
  -- The fixed set of an involution `g ≠ 1` has empty interior, by the identity principle.
  have hnd (g : S) : IsNowhereDense (fixedBy M (g : G)) := by
    rw [(hclosed g).isNowhereDense_iff]
    refine interior_fixedBy_eq_empty (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, g.property.1⟩)
      ?_ (hsmooth g)
    simpa [Set.eq_univ_iff_forall] using mt fixedBy_eq_univ_iff_eq_one.1 g.property.2
  refine ⟨(⋃ g : S, fixedBy M (g : G))ᶜ, (isClosed_iUnion_of_finite hclosed).isOpen_compl, ?_,
    fun x hx ↦ ?_⟩
  · rw [← interior_eq_empty_iff_dense_compl]
    exact (isClosed_iUnion_of_finite hclosed).isNowhereDense_iff.1 (IsNowhereDense.iUnion hnd)
  · by_contra h
    obtain ⟨g, hg2, hg1, hgx⟩ := exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot h
    exact hx (mem_iUnion.2 ⟨⟨g, hg2, hg1⟩, hgx⟩)

/-- **The locally free points of an effective action of a compact commutative Lie group are
dense.** -/
theorem dense_setOf_isotropy_eq_bot [CompactSpace G] [IsMulCommutative G] [FaithfulSMul G M]
    [PreconnectedSpace M] :
    Dense {x : M | (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥} := by
  obtain ⟨U, -, hU, hUx⟩ := exists_isOpen_dense_forall_isotropy_eq_bot (I := I) (I' := I')
    (G := G) (M := M)
  exact hU.mono hUx

/-- **An effective action of a compact commutative Lie group has a locally free point.** -/
theorem exists_isotropy_eq_bot [CompactSpace G] [IsMulCommutative G] [FaithfulSMul G M]
    [PreconnectedSpace M] [Nonempty M] :
    ∃ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
  (dense_setOf_isotropy_eq_bot (I := I)).nonempty

end Action

end TauCeti.Lie
