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
type acts on the `Lᵖ` product by isometries. For normed factors and `p ≥ 1`, the inclusion of a
single coordinate is an isometry as well.

## Main results

* `PiLp.dist_sq_eq_sum_dist_sq`: `dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2` in the `L²` product.
* `PiLp.dist_sq_eq_castAdd_add_natAdd`: the squared `L²` distance over `Fin (m + n)` is the sum of
  those of the restrictions to the first `m` and the last `n` coordinates.
* `PiLp.isometry_single`: the inclusion of a coordinate is an isometry.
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

/-- The squared `L²` distance of two families over `Fin (m + n)` is the sum of the squared distances
of their restrictions to the first `m` and to the last `n` coordinates. -/
theorem dist_sq_eq_castAdd_add_natAdd {m n : ℕ} {β : Fin (m + n) → Type*} [∀ i, Dist (β i)]
    (x y : PiLp 2 β) :
    dist x y ^ 2 =
      dist (WithLp.toLp 2 fun i ↦ x (Fin.castAdd n i))
          (WithLp.toLp 2 fun i ↦ y (Fin.castAdd n i)) ^ 2 +
        dist (WithLp.toLp 2 fun i ↦ x (Fin.natAdd m i))
          (WithLp.toLp 2 fun i ↦ y (Fin.natAdd m i)) ^ 2 := by
  simp only [dist_sq_eq_sum_dist_sq, Fin.sum_univ_add]

variable (p) in
/-- The inclusion `PiLp.single p i` of the `i`-th coordinate into the `Lᵖ` product is an
isometry. -/
theorem isometry_single [Fact (1 ≤ p)] [DecidableEq ι] (β : ι → Type*)
    [∀ i, SeminormedAddCommGroup (β i)] (i : ι) : Isometry (single p i : β i → PiLp p β) :=
  Isometry.of_dist_eq (dist_single_same p β i)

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

end PiLp
