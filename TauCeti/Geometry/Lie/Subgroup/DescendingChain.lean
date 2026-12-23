/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The descending chain condition for compact subgroups of a Lie group

In a finite-dimensional real Lie group `G`, every strictly decreasing sequence of compact subgroups
is finite: the compact subgroups, ordered by inclusion, are well-founded
(`ModelWithCorners.wellFoundedLT_isCompact`). This is what makes induction on compact subgroups
possible, for instance over the stabilizers of a compact group action, which are compact and
shrink near a point.

**Proof.** Along a decreasing sequence `K₀ ≥ K₁ ≥ ⋯` the dimensions of the Lie algebras
`Lie(Kₙ)` decrease, so from some index `N` on they are all equal, and then `Lie(Kₘ) = Lie(K_N)` for
`m ≥ N`. A closed subgroup whose Lie algebra contains that of `K_N` is open in `K_N`
(`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`), so it contains the identity
component of `K_N` (`Subgroup.connectedComponentOfOne_le_of_isOpen`). The compact group `K_N` is
locally connected, so its identity component is open and has finite index. The indices of the
`Kₘ` in `K_N` are therefore bounded by that index, and they strictly increase along a strictly
decreasing sequence (`Subgroup.index_strictAnti`), which is impossible.

Compactness is needed: in the additive group `ℝ`, the closed subgroups `2ⁿ ℤ` decrease strictly.

## Main results

* `ModelWithCorners.wellFoundedLT_isCompact`: the compact subgroups of a finite-dimensional real
  Lie group satisfy the descending chain condition.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II,
  Corollary 5.6 (no infinite strictly decreasing sequence of compact subgroups of a Lie group).
-/

public section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

include I in
/-- **The descending chain condition for compact subgroups.** The compact subgroups of a
finite-dimensional real Lie group, ordered by inclusion, are well-founded: there is no infinite
strictly decreasing sequence of them. -/
theorem _root_.ModelWithCorners.wellFoundedLT_isCompact :
    WellFoundedLT {K : Subgroup G // IsCompact (K : Set G)} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f ↦ ?_⟩
  have hf : StrictAnti fun n ↦ (f n).val := fun _ _ hmn ↦ f.map_rel_iff.2 hmn
  -- From the index `N` minimizing the dimension of the Lie algebra on, the Lie algebras agree.
  let d := fun n ↦ Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) (f n).val).toSubmodule
  set N := Function.argmin d
  have hlie (m : ℕ) (hm : N ≤ m) :
      lieSubalgebraOfSubgroup (I := I) (f N).val ≤ lieSubalgebraOfSubgroup (I := I) (f m).val := by
    have hle := lieSubalgebraOfSubgroup_mono (I := I) (hf.antitone hm)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((Function.argmin_le d m).antisymm' (Submodule.finrank_mono hle))).ge
  -- So each later `f m` contains the identity component `C` of the compact group `f N`.
  have : CompactSpace (f N).val := isCompact_iff_compactSpace.mp (f N).property
  have : LocallyPathConnectedSpace (f N).val :=
    Subgroup.locallyPathConnectedSpace_of_isClosed I (f N).property.isClosed
  set C := Subgroup.connectedComponentOfOne (f N).val
  have : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hC (m : ℕ) (hm : N ≤ m) : C ≤ (f m).val.subgroupOf (f N).val :=
    Subgroup.connectedComponentOfOne_le_of_isOpen
      (isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le (I := I) (f m).property.isClosed
        (f N).property.isClosed (hlie m hm))
  -- Their indices in `f N` strictly increase, but are bounded by the index of `C`.
  have hidx : StrictMono fun k ↦ ((f (N + k)).val.subgroupOf (f N).val).index := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have : ((f (N + (k + 1))).val.subgroupOf (f N).val).FiniteIndex :=
      Subgroup.finiteIndex_of_le (hC _ (Nat.le_add_right _ _))
    -- `f (N + k + 1) < f (N + k) ≤ f N`, and `subgroupOf (f N)` is injective below `f N`.
    have hlt := hf (Nat.lt_succ_self (N + k))
    have hle (n : ℕ) (hn : N ≤ n) : (f n).val ≤ (f N).val := hf.antitone hn
    refine Subgroup.index_strictAnti (lt_of_le_of_ne (Subgroup.subgroupOf_mono _ hlt.le) ?_)
    rw [Ne, Subgroup.subgroupOf_inj, inf_of_le_left (hle _ (Nat.le_add_right _ _)),
      inf_of_le_left (hle _ (Nat.le_add_right _ _))]
    exact hlt.ne
  exact (hidx.le_apply (x := C.index + 1)).not_gt (Nat.lt_succ_of_le
    (Subgroup.index_antitone (hC _ (Nat.le_add_right _ _))))

end TauCeti.Lie
