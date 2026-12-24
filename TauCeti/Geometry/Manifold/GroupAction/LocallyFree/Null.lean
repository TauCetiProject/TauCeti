/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Null
import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Generic isotropy algebras of compact commutative Lie group actions

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a connected Hausdorff
σ-compact manifold `M` without boundary, and let `𝔨 = {ξ | ξ_M = 0}` be the kernel of the
infinitesimal action, the Lie algebra of the kernel `⋂ₓ G_x` of the action. Every isotropy algebra
`𝔤_x = {ξ | ξ_M(x) = 0}` contains `𝔨` (`TauCeti.InfinitesimalAction.ker_toLinearMap_le_isotropy`).
This file proves that `𝔤_x = 𝔨` outside a null set (`TauCeti.Lie.isNullSet_setOf_isotropy_ne_ker`):
almost every point has isotropy algebra `𝔨`, for Lebesgue measure in the charts and so for every
measure with densities, such as a Liouville measure.

A point `x` with `𝔤_x ≠ 𝔨` is fixed by an element `g` of finite order of `G` which moves some
point of `M` (`TauCeti.Lie.exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy`). There
are countably many elements of finite order in `G` (`TauCeti.Lie.countable_setOf_isOfFinOrder`).
The fixed set of each such `g` has clopen interior, which on the connected manifold `M` is empty
since `g` acts nontrivially (`TauCeti.interior_fixedBy_eq_empty`), so it is a null set
(`TauCeti.isNullSet_fixedBy_iff_of_compactSpace`). Hence the points with `𝔤_x ≠ 𝔨` lie in a
countable union of null sets, which is null
(`TauCeti.Lie.isNullSet_biUnion_fixedBy_of_isOfFinOrder`).

For an effective action `𝔨 = 0`, so the action is locally free outside a null set
(`TauCeti.Lie.isNullSet_setOf_isotropy_ne_bot`). This strengthens the density of the locally free
points (`TauCeti.Lie.exists_isOpen_dense_forall_isotropy_eq_bot`). An effective action is even
free outside a null set (`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot`): every nontrivial
stabilizer contains an element of finite order other than `1`
(`TauCeti.Lie.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`), which moves some point
because the action is effective. At a locally free point the stabilizer is discrete, hence finite;
at any other point an element of finite order fixes it and moves another point.

## Main results

* `TauCeti.Lie.isNullSet_biUnion_fixedBy_of_isOfFinOrder`: the fixed sets of elements of finite
  order with empty interior have null union.
* `TauCeti.Lie.isNullSet_setOf_isotropy_ne_ker`: the points whose isotropy algebra is not the
  kernel of the infinitesimal action form a null set.
* `TauCeti.Lie.isNullSet_setOf_isotropy_ne_bot`: for an effective action, the points with
  nontrivial isotropy algebra form a null set.
* `TauCeti.Lie.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`: for an effective action,
  a nontrivial stabilizer contains an element of finite order other than `1`.
* `TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot`: for an effective action, the points with
  nontrivial stabilizer form a null set.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  § 3 (principal orbits).
-/

public section

open MulAction Set
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

include I in
variable (I) in
/-- **Fixed sets of elements of finite order with empty interior have null union.** For a smooth
action of a compact commutative Lie group on a Hausdorff σ-compact manifold without boundary, let
`S` be a set of elements of finite order whose fixed sets have empty interior. Then the union of
these fixed sets is null: there are countably many elements of finite order, and each of the fixed
sets is null. -/
theorem isNullSet_biUnion_fixedBy_of_isOfFinOrder [CompactSpace G] [IsMulCommutative G]
    {S : Set G} (hS : ∀ g ∈ S, IsOfFinOrder g) (h : ∀ g ∈ S, interior (fixedBy M g) = ∅) :
    IsNullSet I' (⋃ g ∈ S, fixedBy M g) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  refine IsNullSet.biUnion (s := fun g : G ↦ fixedBy M g)
    ((countable_setOf_isOfFinOrder I).mono fun g hg ↦ hS g hg) fun g hg ↦ ?_
  rw [isNullSet_fixedBy_iff_of_compactSpace I g]
  exact h g hg

include I in
variable (I) in
/-- The fixed sets of the elements of finite order of a compact commutative Lie group that act
nontrivially on a connected manifold have null union, since each fixed set has empty interior. -/
private theorem isNullSet_iUnion_fixedBy_isOfFinOrder [CompactSpace G] [IsMulCommutative G]
    [PreconnectedSpace M] :
    IsNullSet I' (⋃ g ∈ {g : G | IsOfFinOrder g ∧ ∃ y : M, g • y ≠ y}, fixedBy M g) :=
  isNullSet_biUnion_fixedBy_of_isOfFinOrder I (fun _ hg ↦ hg.1) fun g hg ↦
    interior_fixedBy_eq_empty hg.1 hg.2
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞) g).of_le ENat.LEInfty.out)

/-- **The generic isotropy algebra is the kernel of the infinitesimal action.** For a smooth
action of a compact commutative Lie group, such as a torus, on a connected Hausdorff σ-compact
manifold without boundary, the points whose isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}` differs
from the kernel `𝔨 = {ξ | ξ_M = 0}` of the infinitesimal action form a null set. -/
theorem isNullSet_setOf_isotropy_ne_ker [CompactSpace G] [IsMulCommutative G]
    [PreconnectedSpace M] :
    IsNullSet I' {x : M | ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
      LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine (isNullSet_iUnion_fixedBy_isOfFinOrder I (G := G) (M := M)).mono fun x hx ↦ ?_
  -- A point whose isotropy algebra exceeds the kernel is fixed by an element of finite order
  -- acting nontrivially.
  obtain ⟨ξ, hξ, hξk⟩ := not_le_iff_exists_mem_notMem.1 fun hle ↦
    hx (le_antisymm hle (InfinitesimalAction.ker_toLinearMap_le_isotropy _ x))
  obtain ⟨g, hg, hgx, hgy⟩ := exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy hξ
    (mt (InfinitesimalAction.mem_ker_toLinearMap_iff _).2 hξk)
  exact mem_iUnion₂.2 ⟨g, ⟨hg, hgy⟩, hgx⟩

/-- **Effective actions of compact commutative Lie groups are locally free almost everywhere.**
For an effective smooth action of a compact commutative Lie group, such as a torus, on a connected
Hausdorff σ-compact manifold without boundary, the points with nontrivial isotropy algebra form a
null set. -/
theorem isNullSet_setOf_isotropy_ne_bot [CompactSpace G] [IsMulCommutative G] [FaithfulSMul G M]
    [PreconnectedSpace M] :
    IsNullSet I' {x : M | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  refine (isNullSet_setOf_isotropy_ne_ker (I := I) (G := G)).mono fun x hx ↦ ?_
  rwa [mem_ofPred_eq, InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, Ne,
    LieSubalgebra.toSubmodule_eq_bot]

omit [MeasurableSpace E'] [BorelSpace E'] [SigmaCompactSpace M] in
include I I' in
variable (I) in
/-- **Nontrivial stabilizers of effective actions contain nontrivial elements of finite order.**
For an effective smooth action of a compact Lie group on a Hausdorff manifold without boundary, a
point with nontrivial stabilizer is fixed by an element `g ≠ 1` of finite order. If the isotropy
algebra of the point is trivial, its stabilizer is finite; otherwise some element of finite order
fixes the point and moves another one. -/
theorem exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot [CompactSpace G]
    [FaithfulSMul G M] {x : M} (hx : stabilizer G x ≠ ⊥) :
    ∃ g : G, IsOfFinOrder g ∧ g ≠ 1 ∧ g • x = x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  by_cases hiso : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥
  · have := properSMul_of_compactSpace G M
    have : Finite (stabilizer G x) :=
      (ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hiso).to_subtype
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hx
    exact ⟨g, (stabilizer G x).subtype.isOfFinOrder (isOfFinOrder_of_finite g),
      fun h ↦ hg (Subtype.ext h), g.property⟩
  · obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1
      (mt (LieSubalgebra.toSubmodule_eq_bot _).1 hiso)
    obtain ⟨g, hg, hgx, y, hgy⟩ :=
      exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy (M := M) hξ fun h ↦ hξ0 <| by
        rwa [← InfinitesimalAction.mem_ker_toLinearMap_iff,
          InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, Submodule.mem_bot] at h
    exact ⟨g, hg, fun h ↦ hgy (by rw [h, one_smul]), hgx⟩

include I in
variable (I) in
/-- **Effective actions of compact commutative Lie groups are free almost everywhere.** For an
effective smooth action of a compact commutative Lie group, such as a torus, on a connected
Hausdorff σ-compact manifold without boundary, the points with nontrivial stabilizer form a null
set. -/
theorem isNullSet_setOf_stabilizer_ne_bot [CompactSpace G] [IsMulCommutative G] [FaithfulSMul G M]
    [PreconnectedSpace M] :
    IsNullSet I' {x : M | stabilizer G x ≠ ⊥} := by
  refine (isNullSet_iUnion_fixedBy_isOfFinOrder I (G := G) (M := M)).mono fun x hx ↦ ?_
  -- A nontrivial stabilizer contains an element of finite order other than `1`, which moves some
  -- point since the action is effective.
  obtain ⟨g, hg, hg1, hgx⟩ :=
    exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot I (I' := I') hx
  refine mem_iUnion₂.2 ⟨g, ⟨hg, ?_⟩, hgx⟩
  simpa [Set.eq_univ_iff_forall] using mt fixedBy_eq_univ_iff_eq_one.1 hg1

end TauCeti.Lie
