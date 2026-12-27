/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.MaxFlowMinCut
public import TauCeti.Data.List.CommonPrefix
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The second moment of a flow over a generation

Let `θ` be a flow of strength `s` on a locally finite plane tree `T`, and `n ≥ 1`. Weighting pairs
of vertices `y, y'` of depth `n` by a function `f` of the depth `|y ∧ y'|` of their last common
ancestor (the length of their longest common prefix), the weighted pair sum of `θ` regroups along
the common ancestors:
`∑_{y, y'} θ(y) θ(y') f(|y ∧ y'|) = f(0) s² + ∑_{j < n} (f(j + 1) - f(j)) ∑_{|z| = j + 1} θ(z)²`.
The regrouping rests on the fact that a flow sends through the vertices of depth `n` below a
non-root vertex `z` exactly its value `θ(z)`
(`TauCeti.LocallyFiniteTree.IsFlow.sum_filter_prefix_eq`).

For `f(k) = q ^ k` with `q ≥ 0`, and a flow with `θ(x) ≤ t⁻¹ ^ |x|`, this bounds the pair sum by
`s² + s ∑_{j < n} (q / t) ^ (j + 1)`, hence by `s² + s q / (t - q)` uniformly in `n` when
`q < t`. With `q = p⁻¹`, the pair sum is the second moment of the number of vertices of depth `n`
joined to the root in Bernoulli(`p`) percolation, weighted by `θ / pⁿ`: two vertices of depth `n`
whose last common ancestor has depth `k` are both joined to the root with probability
`p ^ (2 n - k)`. A uniform bound on this second moment is what the second-moment method needs to
show that the root percolates with positive probability once `t p > 1`.

## Main statements

* `TauCeti.LocallyFiniteTree.IsFlow.sum_sum_commonPrefixLength_eq`: the regrouping of a weighted
  pair sum along the common ancestors.
* `TauCeti.LocallyFiniteTree.IsFlow.sum_sum_pow_commonPrefixLength_le` and
  `TauCeti.LocallyFiniteTree.IsFlow.sum_sum_pow_commonPrefixLength_le_of_lt`: the bounds on the
  pair sum weighted by `q ^ |y ∧ y'|`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.11 and (5.11).
-/

public section

open Finset
open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {θ : List ℕ → ℝ≥0}

/-- The pairs of vertices of depth `n` with a common prefix of length `m ≥ 1`, weighted by `θ`,
add up to the sum of the squares of `θ` over the generation `m`. -/
private theorem IsFlow.sum_sum_ite_take_eq (hθ : T.IsFlow θ) {m n : ℕ} (hm : m ≠ 0)
    (hmn : m ≤ n) :
    ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (if y.take m = y'.take m then θ y * θ y' else 0) =
      ∑ z ∈ (T.finite_setOf_isVertex_length m).toFinset, θ z ^ 2 := by
  have hmaps : ∀ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
      y.take m ∈ (T.finite_setOf_isVertex_length m).toFinset := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨hy, rfl⟩ := hy
    exact (Set.Finite.mem_toFinset _).2
      ⟨hy.of_prefix (List.take_prefix _ _), by simp [hmn]⟩
  -- the vertices of depth `n` below a vertex `z` of depth `m` carry the flow `θ z`
  have hfib : ∀ z ∈ (T.finite_setOf_isVertex_length m).toFinset,
      ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset with y.take m = z, θ y = θ z := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨hz, rfl⟩ := hz
    rw [← hθ.sum_filter_prefix_eq hz (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hm)) hmn]
    refine sum_congr (filter_congr fun y _ ↦ ?_) fun _ _ ↦ rfl
    rw [List.prefix_iff_eq_take, eq_comm]
  calc ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (if y.take m = y'.take m then θ y * θ y' else 0)
      = ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset, θ y * θ (y.take m) := by
        refine sum_congr rfl fun y hy ↦ ?_
        simp_rw [← mul_ite_zero, ← mul_sum, ← sum_filter, eq_comm (a := y.take m)]
        rw [hfib _ (hmaps y hy)]
    _ = ∑ z ∈ (T.finite_setOf_isVertex_length m).toFinset, θ z ^ 2 := by
        rw [← sum_fiberwise_of_maps_to hmaps]
        refine sum_congr rfl fun z hz ↦ ?_
        rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.1 hy).2], ← sum_mul, hfib z hz, sq]

/-- **Regrouping a pair sum along the common ancestors.** For a flow `θ` and `n ≥ 1`, the sum of
`θ y * θ y' * f (commonPrefixLength y y')` over the pairs of vertices of depth `n` is
`f 0 * (strength θ) ^ 2 + ∑_{j < n} (f (j + 1) - f j) * ∑_{|z| = j + 1} θ z ^ 2`. -/
theorem IsFlow.sum_sum_commonPrefixLength_eq (hθ : T.IsFlow θ) (f : ℕ → ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (θ y : ℝ) * θ y' * f (y.commonPrefixLength y') =
      f 0 * (T.strength θ : ℝ) ^ 2 + ∑ j ∈ range n,
        (f (j + 1) - f j) * ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset,
          (θ z : ℝ) ^ 2 := by
  -- telescope `f` along the depths `j + 1 ≤ commonPrefixLength y y'` of the common ancestors
  have htel : ∀ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
      ∀ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
        f (y.commonPrefixLength y') = f 0 + ∑ j ∈ range n,
          (f (j + 1) - f j) * if y.take (j + 1) = y'.take (j + 1) then 1 else 0 := by
    intro y hy y' hy'
    rw [Set.Finite.mem_toFinset] at hy hy'
    have hfilter : (range n).filter (fun j ↦ y.take (j + 1) = y'.take (j + 1)) =
        range (y.commonPrefixLength y') := by
      ext j
      have hle := y.commonPrefixLength_le_length_left y'
      have hyn : y.length = n := hy.2
      have hy'n : y'.length = n := hy'.2
      simp only [mem_filter, mem_range]
      refine ⟨fun h ↦ List.le_commonPrefixLength_iff.2 ⟨?_, ?_, h.2⟩, fun h ↦
        ⟨by omega, (List.le_commonPrefixLength_iff.1 h).2.2⟩⟩ <;> omega
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hfilter, sum_range_sub, add_sub_cancel]
  have hsq : ∀ j ∈ range n,
      ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (θ y : ℝ) * θ y' * (if y.take (j + 1) = y'.take (j + 1) then 1 else 0) =
        ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset, (θ z : ℝ) ^ 2 := by
    intro j hj
    have h := congrArg ((↑) : ℝ≥0 → ℝ)
      (hθ.sum_sum_ite_take_eq j.succ_ne_zero (mem_range.1 hj))
    push_cast [apply_ite ((↑) : ℝ≥0 → ℝ)] at h
    simpa only [mul_ite, mul_one, mul_zero] using h
  calc _ = ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          ((θ y : ℝ) * θ y' * f 0 + ∑ j ∈ range n, (f (j + 1) - f j) *
            ((θ y : ℝ) * θ y' * if y.take (j + 1) = y'.take (j + 1) then 1 else 0)) := by
        refine sum_congr rfl fun y hy ↦ sum_congr rfl fun y' hy' ↦ ?_
        rw [htel y hy y' hy', mul_add, mul_sum]
        refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
        ring
    _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        · simp only [← sum_mul]
          rw [← sum_mul_sum, ← NNReal.coe_sum, hθ.sum_setOf_isVertex_length_eq_strength hn, sq,
            mul_comm]
        · rw [sum_congr rfl fun y _ ↦ sum_comm, sum_comm]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [← hsq j hj, mul_sum]
          exact sum_congr rfl fun y _ ↦ by rw [mul_sum]

/-- **The pair sum weighted by `q ^ |y ∧ y'|`.** Let `θ` be a flow with `θ x ≤ t⁻¹ ^ |x|` at every
non-root vertex `x`, let `q ≥ 0` and `n ≥ 1`. Then the sum of
`θ y * θ y' * q ^ commonPrefixLength y y'` over the pairs of vertices of depth `n` is at most
`(strength θ) ^ 2 + strength θ * ∑_{j < n} (q / t) ^ (j + 1)`. -/
theorem IsFlow.sum_sum_pow_commonPrefixLength_le (hθ : T.IsFlow θ) {q t : ℝ} (hq : 0 ≤ q)
    (hcap : ∀ x, T.IsVertex x → x ≠ [] → (θ x : ℝ) ≤ (t ^ x.length)⁻¹) {n : ℕ} (hn : n ≠ 0) :
    ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (θ y : ℝ) * θ y' * q ^ y.commonPrefixLength y' ≤
      (T.strength θ : ℝ) ^ 2 + T.strength θ * ∑ j ∈ range n, (q / t) ^ (j + 1) := by
  rw [hθ.sum_sum_commonPrefixLength_eq (q ^ ·) hn, pow_zero, one_mul, mul_sum]
  refine add_le_add_right (sum_le_sum fun j _ ↦ ?_) _
  -- the squares over the generation `j + 1` add up to at most `t⁻¹ ^ (j + 1)` times the strength
  have hlevel : ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset, (θ z : ℝ) ^ 2 ≤
      (t ^ (j + 1))⁻¹ * T.strength θ := by
    rw [← hθ.sum_setOf_isVertex_length_eq_strength j.succ_ne_zero, NNReal.coe_sum, mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [Set.Finite.mem_toFinset] at hz
    have hz0 : z ≠ [] := List.ne_nil_of_length_pos (by rw [hz.2]; exact j.succ_pos)
    rw [sq, mul_comm, ← hz.2]
    exact mul_le_mul_of_nonneg_right (hcap z hz.1 hz0) (θ z).val_nonneg
  have hsq : 0 ≤ ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset, (θ z : ℝ) ^ 2 :=
    sum_nonneg fun z _ ↦ sq_nonneg _
  calc (q ^ (j + 1) - q ^ j) *
        ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset, (θ z : ℝ) ^ 2
      ≤ q ^ (j + 1) * ∑ z ∈ (T.finite_setOf_isVertex_length (j + 1)).toFinset, (θ z : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hq j)) hsq
    _ ≤ q ^ (j + 1) * ((t ^ (j + 1))⁻¹ * T.strength θ) :=
        mul_le_mul_of_nonneg_left hlevel (pow_nonneg hq _)
    _ = T.strength θ * (q / t) ^ (j + 1) := by
        rw [div_pow, div_eq_mul_inv]
        ring

/-- **A uniform bound on the pair sum weighted by `q ^ |y ∧ y'|`.** Let `θ` be a flow with
`θ x ≤ t⁻¹ ^ |x|` at every non-root vertex `x`, and `0 ≤ q < t`. Then for every `n ≥ 1` the sum
of `θ y * θ y' * q ^ commonPrefixLength y y'` over the pairs of vertices of depth `n` is at most
`(strength θ) ^ 2 + strength θ * q / (t - q)`. -/
theorem IsFlow.sum_sum_pow_commonPrefixLength_le_of_lt (hθ : T.IsFlow θ) {q t : ℝ} (hq : 0 ≤ q)
    (hqt : q < t) (hcap : ∀ x, T.IsVertex x → x ≠ [] → (θ x : ℝ) ≤ (t ^ x.length)⁻¹) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (θ y : ℝ) * θ y' * q ^ y.commonPrefixLength y' ≤
      (T.strength θ : ℝ) ^ 2 + T.strength θ * (q / (t - q)) := by
  refine (hθ.sum_sum_pow_commonPrefixLength_le hq hcap hn).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (T.strength θ).val_nonneg) _)
  have ht : 0 < t := hq.trans_lt hqt
  have hr : q / t < 1 := (div_lt_one ht).2 hqt
  calc ∑ j ∈ range n, (q / t) ^ (j + 1) = q / t * ∑ j ∈ Ico 0 n, (q / t) ^ j := by
        rw [← range_eq_Ico, mul_sum]
        exact sum_congr rfl fun j _ ↦ pow_succ' _ _
    _ ≤ q / t * ((q / t) ^ 0 / (1 - q / t)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (div_nonneg hq ht.le) hr)
          (div_nonneg hq ht.le)
    _ = q / (t - q) := by
        field_simp

end TauCeti.LocallyFiniteTree
