/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Distances in finite `Lᵖ` products

The `Lᵖ` distance on a finite product `PiLp p β` is defined for factors carrying only a distance.
Its square for `p = 2` is the sum of the squared coordinate distances, and for constant fibres it
does not change when both families are reindexed along a bijection. So a group acting on the index
type acts on the `Lᵖ` product by isometries.

## Main results

* `PiLp.dist_sq_eq_sum_dist_sq`: `dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2` in the `L²` product.
* `PiLp.edist_toLp_comp_equiv`: invariance of the extended distance under reindexing.
* `PiLp.instIsIsometricSMulDomMulAct`: the action permuting the coordinates is isometric.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞}

/-- The squared `L²` distance is the sum of the squared distances of the coordinates. Unlike
Mathlib's `PiLp.dist_sq_eq_of_L2`, this needs no norms on the factors. -/
theorem dist_sq_eq_sum_dist_sq {β : ι → Type*} [∀ i, Dist (β i)] (x y : PiLp 2 β) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  simp_rw [dist_eq_sum (p := 2) (by norm_num), ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Reindexing two finite families along the same equivalence preserves their `Lᵖ` extended
distance, for every exponent. The proof follows `PiLp.norm_toLp_comp_equiv`. -/
theorem edist_toLp_comp_equiv {α κ : Type*} [EDist α] [Fintype κ] (e : κ ≃ ι) (x y : ι → α) :
    edist (WithLp.toLp p (x ∘ e)) (WithLp.toLp p (y ∘ e)) =
      edist (WithLp.toLp p x) (WithLp.toLp p y) := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [edist_eq_card, Set.toFinite_toFinset, Set.toFinset_card]
    exact congrArg Nat.cast (Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl))
  · simp only [edist_eq_iSup]
    exact e.iSup_congr fun _ ↦ rfl
  · simp only [edist_eq_sum hp]
    exact congrArg (· ^ _) (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

/-- A group acting on the finite index type acts on `Lᵖ` by isometries, permuting the
coordinates. -/
instance instIsIsometricSMulDomMulAct {G α : Type*} [Group G] [MulAction G ι]
    [PseudoEMetricSpace α] [Fact (1 ≤ p)] : IsIsometricSMul Gᵈᵐᵃ (PiLp p fun _ : ι ↦ α) where
  isometry_smul c x y :=
    -- By definition, `c • x` is `x` reindexed along the permutation `i ↦ mk.symm c • i`.
    edist_toLp_comp_equiv (MulAction.toPerm (DomMulAct.mk.symm c)) x.ofLp y.ofLp

end PiLp
