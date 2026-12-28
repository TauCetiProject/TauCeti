/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Weight

import TauCeti.Analysis.Analytic.ENNRealSeries
import TauCeti.Combinatorics.Enumerative.WeightedWords

/-!
# The total weight of all plane trees

For a weight sequence `w : ℕ → ℝ≥0∞`, the total weight `Z` of the unlabelled plane trees is the sum
over all finite plane trees, of every size, of the product weights `∏ v, w (degree v)`. A tree is a
root together with the list of the subtrees at its children, so `Z` is a fixed point of the
generating function `Φ(z) = ∑ w_k z^k` of the weights, and it is the least one. In particular, `Z`
is finite exactly when `Φ` has a finite fixed point.

For `z ∉ {0, ∞}`, dividing by `z` turns the equation `Φ(z) = z` into `f(z) + w_0 / z = 1`, where
`f(z) = ∑ w_{k+1} z^k`. This is the form used for the weights of planar maps.

## Main definitions

* `TauCeti.PlaneTree.totalWeight w`: the total weight of all unlabelled plane trees.

## Main results

* `TauCeti.PlaneTree.tsum_partitionFunction`: it is the sum of the partition functions over all
  sizes.
* `TauCeti.PlaneTree.tsum_eq_tsum_node`: a sum over trees as a sum over the lists of the subtrees at
  the children of the root.
* `TauCeti.PlaneTree.tsum_mul_totalWeight_pow`: it is a fixed point of `Φ`.
* `TauCeti.PlaneTree.totalWeight_le_of_tsum_mul_pow_le`, `TauCeti.PlaneTree.isLeast_totalWeight`: it
  is at most every `z` with `Φ(z) ≤ z`, and so it is the least fixed point of `Φ`.
* `TauCeti.PlaneTree.totalWeight_ne_top_iff`: it is finite exactly when `Φ(z) ≤ z` for some finite
  `z`.
* `TauCeti.PlaneTree.totalWeight_eq_top_of_one_le_apply_one`: it is infinite when `w 0 ≠ 0` and
  `1 ≤ w 1`.
* `TauCeti.PlaneTree.apply_zero_lt_totalWeight_iff`: when `0 < w 0 < ∞`, it exceeds the weight `w 0`
  of the tree with one vertex exactly when `w` charges a positive integer.

## References

* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, Appendix, (A.5)–(A.7).
-/

public section

open scoped ENNReal

namespace TauCeti.PlaneTree

variable {w : ℕ → ℝ≥0∞} {z : ℝ≥0∞}

/-- The total weight `∑ t, ∏ v, w (degree v)` of all unlabelled plane trees `t`, of every size. -/
noncomputable def totalWeight (w : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PlaneTree Unit, t.weight w

/-- The total weight is the sum of the product weights over all unlabelled plane trees. -/
theorem totalWeight_def (w : ℕ → ℝ≥0∞) : totalWeight w = ∑' t : PlaneTree Unit, t.weight w := (rfl)

/-- The partition functions of all sizes add up to the total weight. -/
theorem tsum_partitionFunction (w : ℕ → ℝ≥0∞) : ∑' n, partitionFunction w n = totalWeight w := by
  simp only [partitionFunction_def, totalWeight_def]
  -- The subtype of the trees of size `n` is the fiber of `size` over `n`.
  exact tsum_fiberwise (weight w) size

/-- The product weight of a tree is at most the total weight. -/
theorem weight_le_totalWeight (w : ℕ → ℝ≥0∞) (t : PlaneTree Unit) : t.weight w ≤ totalWeight w :=
  (le_tsum _ t).trans_eq (totalWeight_def w).symm

/-- The partition function at a given size is at most the total weight. -/
theorem partitionFunction_le_totalWeight (w : ℕ → ℝ≥0∞) (n : ℕ) :
    partitionFunction w n ≤ totalWeight w :=
  (le_tsum _ n).trans_eq (tsum_partitionFunction w)

/-- A sum over unlabelled plane trees is a sum over the lists of the subtrees at the children of the
root. -/
theorem tsum_eq_tsum_node {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : PlaneTree Unit → M) : ∑' t, f t = ∑' ts : List (PlaneTree Unit), f (node () ts) := by
  rw [← ((Equiv.punitProd _).symm.trans (nodeEquiv Unit)).tsum_eq]
  simp

/-- **The fixed-point equation.** The total weight `Z` satisfies `∑ w_k Z^k = Z`, since the trees
whose root has `k` children have total weight `w_k Z^k`. -/
@[simp]
theorem tsum_mul_totalWeight_pow (w : ℕ → ℝ≥0∞) :
    ∑' k, w k * totalWeight w ^ k = totalWeight w := by
  rw [totalWeight_def, ← tsum_length_mul_prod_map, tsum_eq_tsum_node]
  simp only [weight_node]

/-- The total weight is at most every `z` with `∑ w_k z^k ≤ z`. -/
theorem totalWeight_le_of_tsum_mul_pow_le (hz : ∑' k, w k * z ^ k ≤ z) : totalWeight w ≤ z := by
  -- The subtrees at the children of the root are smaller than the tree, so by induction the total
  -- weight of the trees with at most `n` vertices is at most `z`.
  have key (n : ℕ) : ∑' t : PlaneTree Unit, {t | t.size ≤ n}.indicator (weight w) t ≤ z := by
    induction n with
    | zero => simp [Nat.ne_of_gt (size_pos _)]
    | succ n ih =>
      refine le_trans ?_ (((tsum_length_mul_prod_map w _).le.trans
        (ENNReal.monotone_tsum_mul_pow w ih)).trans hz)
      rw [tsum_eq_tsum_node]
      refine tsum_le_tsum fun ts ↦ ?_
      by_cases h : (node () ts).size ≤ n + 1
      · have hts : ∀ t ∈ ts, {t | t.size ≤ n}.indicator (weight w) t = t.weight w := fun t ht ↦
          Set.indicator_of_mem (Nat.le_of_lt_succ ((size_lt_size_of_mem ht).trans_le h)) _
        rw [Set.indicator_of_mem h, List.map_congr_left hts, weight_node]
      · rw [Set.indicator_of_notMem h]
        exact zero_le
  rw [totalWeight_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ le_trans (Finset.sum_le_sum fun t ht ↦ ?_)
    ((sum_le_tsum s).trans (key (s.sup size)))
  rw [Set.indicator_of_mem (Finset.le_sup (f := size) ht)]

/-- The total weight is the least fixed point in `[0, ∞]` of `z ↦ ∑ w_k z^k` (Janson–Stefánsson,
(A.5)–(A.6)). -/
theorem isLeast_totalWeight (w : ℕ → ℝ≥0∞) :
    IsLeast {z | ∑' k, w k * z ^ k = z} (totalWeight w) :=
  ⟨tsum_mul_totalWeight_pow w, fun _ hz ↦ totalWeight_le_of_tsum_mul_pow_le hz.le⟩

/-- The total weight is finite exactly when `∑ w_k z^k ≤ z` for some finite `z`. -/
theorem totalWeight_ne_top_iff : totalWeight w ≠ ∞ ↔ ∃ z ≠ ∞, ∑' k, w k * z ^ k ≤ z :=
  ⟨fun h ↦ ⟨_, h, (tsum_mul_totalWeight_pow w).le⟩,
    fun ⟨_, hz, h⟩ ↦ ne_top_of_le_ne_top hz (totalWeight_le_of_tsum_mul_pow_le h)⟩

/-- The total weight vanishes exactly when `w 0 = 0`, since every finite tree has a leaf. -/
@[simp]
theorem totalWeight_eq_zero_iff : totalWeight w = 0 ↔ w 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [totalWeight_def] using tsum_eq_zero_iff.1 h (leaf ())
  · simp [← tsum_partitionFunction, partitionFunction_eq_zero_of_apply_zero_eq_zero h]

/-- When `0 < w 0 < ∞`, the total weight exceeds the weight `w 0` of the tree with one vertex
exactly when `w` charges a positive integer. -/
theorem apply_zero_lt_totalWeight_iff (h0 : w 0 ≠ 0) (h0' : w 0 ≠ ∞) :
    w 0 < totalWeight w ↔ ∃ k ≠ 0, w k ≠ 0 := by
  have hZ0 : totalWeight w ≠ 0 := mt totalWeight_eq_zero_iff.1 h0
  have hZ := ENNReal.tsum_mul_pow_eq_zero_add w (totalWeight w)
  rw [tsum_mul_totalWeight_pow] at hZ
  constructor
  · intro h
    by_contra! hw
    exact h.ne' (by simpa [fun k ↦ hw (k + 1) k.succ_ne_zero] using hZ)
  · rintro ⟨k, hk, hwk⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hZ]
    exact ENNReal.lt_add_right h0' (mul_ne_zero hZ0
      (ENNReal.tsum_mul_pow_ne_zero (a := fun k ↦ w (k + 1)) hwk hZ0))

/-- When `w 0 ≠ 0` and `1 ≤ w 1`, the total weight is infinite. The paths alone, whose weights are
`w 0 * w 1 ^ n`, already have infinite total weight. -/
theorem totalWeight_eq_top_of_one_le_apply_one (h0 : w 0 ≠ 0) (h1 : 1 ≤ w 1) :
    totalWeight w = ∞ := by
  by_contra h
  refine (ENNReal.lt_add_right h h0).not_ge ?_
  calc totalWeight w + w 0 ≤ w 1 * totalWeight w + w 0 := by
        gcongr
        exact le_mul_of_one_le_left' h1
    _ = ∑ k ∈ {1, 0}, w k * totalWeight w ^ k := by simp
    _ ≤ ∑' k, w k * totalWeight w ^ k := sum_le_tsum _
    _ = totalWeight w := tsum_mul_totalWeight_pow w

/-- For `z ∉ {0, ∞}`, the fixed-point equation `∑ w_k z^k = z` is equivalent to
`∑ w_{k+1} z^k + w_0 / z = 1`. -/
theorem tsum_mul_pow_eq_self_iff (hz : z ≠ 0) (hz' : z ≠ ∞) :
    ∑' k, w k * z ^ k = z ↔ ∑' k, w (k + 1) * z ^ k + w 0 / z = 1 := by
  have h : (∑' k, w k * z ^ k) / z = ∑' k, w (k + 1) * z ^ k + w 0 / z := by
    rw [ENNReal.tsum_mul_pow_eq_zero_add, ENNReal.add_div, ENNReal.mul_div_right_comm,
      ENNReal.div_self hz hz', one_mul, add_comm]
  rw [← ENNReal.div_eq_one_iff hz hz', h]

end TauCeti.PlaneTree
