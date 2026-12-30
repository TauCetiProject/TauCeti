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

Coordinatewise comparison of extended distances also passes to the product. In real boxes
opposite corners therefore realize the diameter, even if some side lengths vanish.

## Main results

* `PiLp.diam_unitCube`: in dimension n the unit cube has diameter n for ℓ¹ and √n for ℓ².
* `PiLp.dist_sq_eq_sum_dist_sq`: `dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2` in the `L²` product.
* `Equiv.edist_toLp_comp`: invariance of the extended distance under reindexing.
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
theorem _root_.Equiv.edist_toLp_comp {α κ : Type*} [EDist α] [Fintype κ] (e : κ ≃ ι) (x y : ι → α) :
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
    (MulAction.toPerm (DomMulAct.mk.symm c)).edist_toLp_comp x.ofLp y.ofLp

open Set

/-- Coordinatewise comparison of extended distances implies comparison in the product,
including for the counting distance at exponent zero. -/
theorem edist_le_edist_of_forall_le {β : ι → Type*} [∀ i, EDist (β i)]
    {x y a b : PiLp p β} (h : ∀ i, edist (x i) (y i) ≤ edist (a i) (b i)) :
    edist x y ≤ edist a b := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [edist_eq_card, edist_eq_card]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    simp only [Set.Finite.toFinset_subset_toFinset]
    exact fun i hi ↦ ne_of_gt ((pos_iff_ne_zero.mpr hi).trans_le (h i))
  · exact iSup_mono h
  · rw [edist_eq_sum hp, edist_eq_sum hp]
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦
      ENNReal.rpow_le_rpow (h i) hp.le) (by positivity)

variable [Fact (1 ≤ p)]

/-- The diameter of a real box is the distance between opposite corners. The endpoints
may occur in either order independently in each coordinate. -/
theorem diam_box (a b : PiLp p fun _ : ι ↦ ℝ) :
    Metric.diam {x : PiLp p fun _ : ι ↦ ℝ | ∀ i, x i ∈ uIcc (a i) (b i)} = dist a b := by
  rw [Metric.diam, dist_edist]
  congr 1
  refine le_antisymm (Metric.ediam_le fun x hx y hy ↦ ?_)
    (Metric.edist_le_ediam_of_mem (fun i ↦ left_mem_uIcc) (fun i ↦ right_mem_uIcc))
  refine edist_le_edist_of_forall_le fun i ↦ ?_
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (Real.dist_le_of_mem_uIcc (hx i) (hy i))

/-- The unit cube has diameter the dimension raised to the reciprocal exponent
for finite ℓᵖ metrics, also in dimension zero. -/
theorem diam_unitCube (ι : Type*) [Fintype ι] (hp : p ≠ ∞) :
    Metric.diam {x : PiLp p fun _ : ι ↦ ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
  have h := diam_box (WithLp.toLp p fun _ : ι ↦ (0 : ℝ)) (WithLp.toLp p fun _ ↦ 1)
  rw [dist_eq_sum (p.toReal_pos_iff_ne_top.mpr hp)] at h
  simpa [uIcc_of_le zero_le_one, Real.dist_eq] using h

end PiLp
