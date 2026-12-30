/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Group.Separation

/-!
# Disjoint and overlapping translates

In an infinite Hausdorff group, finitely many distinct elements translate a suitable neighbourhood
of the identity to pairwise disjoint sets
(`Function.Injective.exists_isOpen_one_mem_pairwise_disjoint_preimage_mul_right`). A locally finite
measure that is positive on nonempty open sets, such as Haar measure on a locally compact group,
gives a smaller neighbourhood finite nonzero measure. So there are, for every `n`, an open set of
finite nonzero measure and `n` pairwise disjoint translates of it
(`MeasureTheory.Measure.exists_isOpen_pairwise_disjoint_preimage_mul_right`).

In the other direction, in a locally compact group a closed compact set of positive measure for a
left-invariant measure overlaps its translates by the elements near the identity in sets of positive
measure (`IsCompact.eventually_not_aedisjoint_smul`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.Measure

/-- In an infinite Hausdorff group with separately continuous multiplication, a locally finite
measure that is positive on nonempty open sets has, for every `n`, an open set `U` of finite
nonzero measure with `n` pairwise disjoint translates `{x | x * t i ∈ U}`. The measure need not be
invariant. -/
@[to_additive /-- In an infinite Hausdorff additive group with separately continuous addition, a
locally finite measure that is positive on nonempty open sets has, for every `n`, an open set `U`
of finite nonzero measure with `n` pairwise disjoint translates `{x | x + t i ∈ U}`. The measure
need not be invariant. -/]
theorem exists_isOpen_pairwise_disjoint_preimage_mul_right {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [T2Space G] [Infinite G] [MeasurableSpace G]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (n : ℕ) :
    ∃ (U : Set G) (t : Fin n → G), IsOpen U ∧ μ U ≠ 0 ∧ μ U ≠ ∞ ∧
      Pairwise (Function.onFun Disjoint fun i ↦ (· * t i) ⁻¹' U) := by
  have ht : Function.Injective fun i : Fin n ↦ Infinite.natEmbedding G i :=
    (Infinite.natEmbedding G).injective.comp Fin.val_injective
  obtain ⟨V, hV, h1V, hd⟩ := ht.exists_isOpen_one_mem_pairwise_disjoint_preimage_mul_right
  obtain ⟨W, h1W, hW, hμW⟩ := μ.exists_isOpen_measure_lt_top 1
  exact ⟨V ∩ W, _, hV.inter hW, (hV.inter hW).measure_ne_zero μ ⟨1, h1V, h1W⟩,
    measure_ne_top_of_subset inter_subset_right hμW.ne,
    fun i j hij ↦ (hd hij).mono (preimage_mono inter_subset_left)
      (preimage_mono inter_subset_left)⟩

end MeasureTheory.Measure

open MeasureTheory.Measure in
/-- In a locally compact group, a closed compact set of positive measure for a left-invariant
measure overlaps its translates by the elements near `1` in sets of positive measure. -/
@[to_additive /-- In a locally compact additive group, a closed compact set of positive measure for
a left-invariant measure overlaps its translates by the elements near `0` in sets of positive
measure. -/]
theorem IsCompact.eventually_not_aedisjoint_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] {K : Set G} (hK : IsCompact K) (hKc : IsClosed K)
    (hμ : μ K ≠ 0) : ∀ᶠ g in 𝓝 (1 : G), ¬AEDisjoint μ (g • K) K := by
  have hlim := tendsto_measure_smul_sdiff_isCompact_isClosed (μ := μ) hK hKc
  filter_upwards [hlim.eventually_lt_const (pos_iff_ne_zero.2 hμ)] with g hg h
  rw [h.measure_sdiff_left, measure_smul] at hg
  exact hg.false
