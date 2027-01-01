/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.TotalWeight

import TauCeti.Analysis.Analytic.ENNRealSeries

/-!
# The Janson–Stefánsson weights of a sequence of face weights

Let `q : ℕ → ℝ≥0∞` be face weights for bipartite planar maps, `q k` being the weight of a face of
degree `2k`. The bijections of Bouttier–Di Francesco–Guitter and Janson–Stefánsson code a rooted
pointed bipartite map with `n ≥ 1` edges by a plane tree with `n` edges and labels, together with a
sign for the direction of the root edge. A face of degree `2k` becomes a vertex with `k` children,
whose children can be labelled in `C(2k - 1, k - 1)` ways. So the total weight of the maps with
`n` edges is twice the total weight of the plane trees with `n` edges for the weights `w_0 = 1` and
`w_k = C(2k - 1, k - 1) q_k` for `k ≥ 1`; the factor `2` disappears when only one direction of the
root edge is allowed, as in Marckert–Miermont. This file is about these weights and the total weight
`Z` that they give to the plane trees. No map enters its statements.

The sequence `q` is *admissible* when `Z` is finite. Let `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. Then
`q` is admissible exactly when the equation `f(z) = 1 - 1 / z` has a finite solution, and `Z` is its
least solution. The equation is written as `f(z) + z⁻¹ = 1`, since subtraction in `ℝ≥0∞` is
truncated and `1 - z⁻¹` is `0` for every `z ≤ 1`.

## Main definitions

* `TauCeti.CombinatorialMap.jsWeight q`: the weights `w`.
* `TauCeti.CombinatorialMap.jsPartition q`: the total weight `Z` of all plane trees. It abbreviates
  `TauCeti.PlaneTree.totalWeight`, whose lemmas apply to it, in particular the fixed-point equation
  `TauCeti.PlaneTree.tsum_mul_totalWeight_pow`.
* `TauCeti.CombinatorialMap.IsAdmissible q`: `Z` is finite.

## Main results

* `TauCeti.CombinatorialMap.one_lt_jsPartition_iff`: `1 < Z` exactly when `q k ≠ 0` for some
  `k ≥ 1`.
* `TauCeti.CombinatorialMap.isAdmissible_iff_exists_tsum_add_inv_eq_one`: the criterion for
  admissibility.
* `TauCeti.CombinatorialMap.IsAdmissible.isLeast_jsPartition`: for admissible `q`, `Z` is the least
  solution.
* `TauCeti.CombinatorialMap.IsAdmissible.tsum_choose_mul_jsPartition_pow`: for admissible `q`,
  `f(Z) = 1 - Z⁻¹`.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, Section 1.2 and Proposition 1.
* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, (1.4) and Appendix, (A.5)–(A.7).
-/

public section

open scoped ENNReal

namespace TauCeti.CombinatorialMap

variable {q : ℕ → ℝ≥0∞}

/-- The Janson–Stefánsson weights of the face weights `q`: `w_0 = 1` and
`w_k = C(2k - 1, k - 1) q_k` for `k ≥ 1`. The value `q 0` is not used. -/
noncomputable def jsWeight (q : ℕ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 1 else ((2 * k - 1).choose (k - 1) : ℝ≥0∞) * q k

/-- The weight of a vertex without children is `1`. -/
@[simp]
theorem jsWeight_zero (q : ℕ → ℝ≥0∞) : jsWeight q 0 = 1 := by
  simp [jsWeight]

/-- The weight of a vertex with `k ≥ 1` children. -/
theorem jsWeight_of_ne_zero (q : ℕ → ℝ≥0∞) {k : ℕ} (hk : k ≠ 0) :
    jsWeight q k = ((2 * k - 1).choose (k - 1) : ℝ≥0∞) * q k := by
  simp [jsWeight, hk]

/-- The weight of a vertex with `k + 1` children. -/
@[simp]
theorem jsWeight_succ (q : ℕ → ℝ≥0∞) (k : ℕ) :
    jsWeight q (k + 1) = ((2 * k + 1).choose k : ℝ≥0∞) * q (k + 1) := by
  rw [jsWeight_of_ne_zero q (Nat.add_one_ne_zero k), show 2 * (k + 1) - 1 = 2 * k + 1 by lia,
    Nat.add_sub_cancel]

/-- The weight of a vertex with `k + 2` children, the coefficient of `z^(k+1)` in
`f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. -/
theorem jsWeight_add_two (q : ℕ → ℝ≥0∞) (k : ℕ) :
    jsWeight q (k + 2) = ((2 * k + 3).choose (k + 1) : ℝ≥0∞) * q (k + 2) := by
  rw [jsWeight_succ q (k + 1), show 2 * (k + 1) + 1 = 2 * k + 3 by ring]

/-- The weight of a vertex with `k` children vanishes exactly when `k ≥ 1` and `q k = 0`. -/
theorem jsWeight_eq_zero_iff {k : ℕ} : jsWeight q k = 0 ↔ k ≠ 0 ∧ q k = 0 := by
  cases k with
  | zero => simp
  | succ k => simp [Nat.choose_eq_zero_iff, show k ≤ 2 * k + 1 by lia]

/-- When only the faces of degree `2k` have nonzero weight, a vertex whose number of children
is neither `0` nor `k` has weight zero. -/
theorem jsWeight_single_of_ne {k j : ℕ} (hj : j ≠ 0) (hjk : j ≠ k) (a : ℝ≥0∞) :
    jsWeight (Pi.single k a) j = 0 := by
  simp [jsWeight_eq_zero_iff, hj, hjk]

/-- The total weight `Z` of all plane trees, of every size, for the weights `jsWeight q`. -/
noncomputable abbrev jsPartition (q : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  PlaneTree.totalWeight (jsWeight q)

/-- The total weight does not vanish, since the tree with one vertex has weight `1`. -/
theorem jsPartition_ne_zero (q : ℕ → ℝ≥0∞) : jsPartition q ≠ 0 := by
  simp

/-- The total weight is at least `1`, the weight of the tree with one vertex. -/
theorem one_le_jsPartition (q : ℕ → ℝ≥0∞) : 1 ≤ jsPartition q := by
  simpa using PlaneTree.weight_le_totalWeight (jsWeight q) (PlaneTree.leaf ())

/-- The total weight exceeds `1` exactly when some face degree `2k` with `k ≥ 1` has nonzero
weight. -/
theorem one_lt_jsPartition_iff : 1 < jsPartition q ↔ ∃ k ≠ 0, q k ≠ 0 := by
  rw [← jsWeight_zero q, PlaneTree.apply_zero_lt_totalWeight_iff (by simp) (by simp)]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  simp [jsWeight_eq_zero_iff, hk]

/-- The face weights `q` are *admissible* when the plane trees have finite total weight for the
weights `jsWeight q`. -/
def IsAdmissible (q : ℕ → ℝ≥0∞) : Prop :=
  jsPartition q ≠ ∞

/-- Face weights are admissible exactly when `jsPartition q` is finite. -/
theorem isAdmissible_iff : IsAdmissible q ↔ jsPartition q ≠ ∞ := .rfl

/-- Admissible face weights are finite. The value `q 0` is not used, and it may be infinite. -/
theorem IsAdmissible.apply_ne_top (hq : IsAdmissible q) {k : ℕ} (hk : k ≠ 0) : q k ≠ ∞ := by
  intro h
  refine ne_top_of_tsum_ne_top
    ((PlaneTree.tsum_mul_totalWeight_pow (jsWeight q)).trans_ne (isAdmissible_iff.1 hq)) k ?_
  rw [jsWeight_of_ne_zero q hk, h, ENNReal.mul_top, ENNReal.top_mul (pow_ne_zero k (by simp))]
  simp [Nat.choose_eq_zero_iff, show k - 1 ≤ 2 * k - 1 by lia]

/-- When only the faces of degree `2k`, for one `k ≥ 1`, have nonzero weight `a`, the generating
function of the weights `jsWeight q` is `z ↦ 1 + C(2k - 1, k - 1) a z^k`. -/
theorem tsum_jsWeight_single_mul_pow {k : ℕ} (hk : k ≠ 0) (a z : ℝ≥0∞) :
    ∑' j, jsWeight (Pi.single k a) j * z ^ j = 1 + (2 * k - 1).choose (k - 1) * a * z ^ k := by
  rw [tsum_eq_sum (s := {0, k}), Finset.sum_pair hk.symm]
  · simp [jsWeight_of_ne_zero _ hk]
  · intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [jsWeight_single_of_ne hj.1 hj.2, zero_mul]

/-- For finite `z`, the fixed-point equation of the weights `jsWeight q` is equivalent to
`f(z) + z⁻¹ = 1`, where `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. -/
theorem tsum_jsWeight_mul_pow_eq_self_iff {z : ℝ≥0∞} (hz : z ≠ ∞) :
    ∑' k, jsWeight q k * z ^ k = z ↔
      ∑' k, (2 * k + 1).choose k * q (k + 1) * z ^ k + z⁻¹ = 1 := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [ENNReal.tsum_mul_pow_eq_zero_add]
    simp
  · simpa using PlaneTree.tsum_mul_pow_eq_self_iff (w := jsWeight q) h0 hz

/-- **The criterion for admissibility.** Let `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. The face weights
`q` are admissible exactly when `f(z) + z⁻¹ = 1` for some finite `z` (Marckert–Miermont,
Proposition 1). -/
theorem isAdmissible_iff_exists_tsum_add_inv_eq_one :
    IsAdmissible q ↔ ∃ z ≠ ∞, ∑' k, (2 * k + 1).choose k * q (k + 1) * z ^ k + z⁻¹ = 1 := by
  rw [isAdmissible_iff]
  refine ⟨fun h ↦ ⟨_, h, ?_⟩, fun ⟨z, hz, h⟩ ↦ ?_⟩
  · exact (tsum_jsWeight_mul_pow_eq_self_iff h).1 (PlaneTree.tsum_mul_totalWeight_pow _)
  · exact PlaneTree.totalWeight_ne_top_iff.2
      ⟨z, hz, ((tsum_jsWeight_mul_pow_eq_self_iff hz).2 h).le⟩

/-- For admissible face weights, the total weight `Z` is the least solution in `[0, ∞]` of
`f(z) + z⁻¹ = 1`, where `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. -/
theorem IsAdmissible.isLeast_jsPartition (hq : IsAdmissible q) :
    IsLeast {z | ∑' k, (2 * k + 1).choose k * q (k + 1) * z ^ k + z⁻¹ = 1} (jsPartition q) := by
  refine ⟨(tsum_jsWeight_mul_pow_eq_self_iff (isAdmissible_iff.1 hq)).1
    (PlaneTree.tsum_mul_totalWeight_pow _),
    fun z hz ↦ ?_⟩
  rcases eq_or_ne z ∞ with rfl | hz'
  · exact le_top
  · exact PlaneTree.totalWeight_le_of_tsum_mul_pow_le
      ((tsum_jsWeight_mul_pow_eq_self_iff hz').2 hz).le

/-- For admissible face weights, `f(Z) = 1 - Z⁻¹`, where `Z` is the total weight and
`f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`. -/
theorem IsAdmissible.tsum_choose_mul_jsPartition_pow (hq : IsAdmissible q) :
    ∑' k, (2 * k + 1).choose k * q (k + 1) * jsPartition q ^ k = 1 - (jsPartition q)⁻¹ :=
  ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.2 (jsPartition_ne_zero q)) hq.isLeast_jsPartition.1

end TauCeti.CombinatorialMap
