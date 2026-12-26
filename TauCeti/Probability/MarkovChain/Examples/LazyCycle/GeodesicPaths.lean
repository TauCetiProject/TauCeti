/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Comparison
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Geodesic paths on the lazy walk on the cycle

The method of canonical paths bounds the spectral gap of a chain from below by routing every
pair of states, weighted by the product of their stationary masses, along paths of the chain and
bounding the load this puts on each edge
(`ProbabilityTheory.Kernel.inv_le_spectralGap_of_edgeLoad_le`). This file carries it out for the
lazy walk `cycleWalk n p` on the cycle `ZMod n` under its uniform stationary law, with the
shortest paths.

The flow `cycleGeodesicFlow n` routes the pair `(x, y)`, at clockwise distance `k = (y - x).val`,
along the clockwise arc `x, x + 1, …, x + k` when `2 k < n`, along the counterclockwise arc
`x, x - 1, …, x - (n - k)` when `2 k > n`, and along each of the two arcs with weight `1/2` when
`2 k = n`. Every passage through an edge is counted, with the length of the path as weight. By
translation invariance, the load of the edge from `z` to `z + 1`, and of the edge from `z` to
`z - 1`, is `n⁻² ∑_k c_k k²`, with `c_k` the weight of the clockwise arc. This is
`(n² - 1) / (24 n)` for odd `n` and `(n² + 2) / (24 n)` for even `n ≥ 4`. For `p = 1/2` every edge
has weight `1 / (4 n)` once `n ≥ 3`, so the congestion is `(n² - 1) / 6` for odd `n ≥ 3` and
`(n² + 2) / 6` for even `n ≥ 4`.

## Main declarations

* `TauCeti.Probability.cycleGeodesicFlow`: the flow along shortest arcs.
* `TauCeti.Probability.isPathFlow_cycleGeodesicFlow`: for `0 < p < 1` it is a flow of paths of
  the lazy walk, for the chain that redraws from the uniform law.
* `TauCeti.Probability.edgeLoad_cycleGeodesicFlow_of_odd`,
  `TauCeti.Probability.edgeLoad_cycleGeodesicFlow_of_even`: the load of each edge of the cycle.
* `TauCeti.Probability.edgeLoad_cycleGeodesicFlow_of_ne`: there is no load on other pairs.
* `TauCeti.Probability.div_le_spectralGap_cycleWalk`: for `n ≥ 2`, the spectral gap of the lazy
  walk is at least `12 min(p, 1 - p) / (n² + 2)`.
* `TauCeti.Probability.div_le_spectralGap_cycleWalk_of_odd`: for odd `n`, it is at least
  `12 min(p, 1 - p) / (n² - 1)`.

For `p = 1/2` these read `γ ≥ 6 / (n² - 1)` for odd `n` and `γ ≥ 6 / (n² + 2)` for even `n`, to be
compared with the exact value `(1 - cos (2π / n)) / 2`, which is of the order `π² / n²`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Corollary 13.21 (canonical paths) and
  Section 12.3.1 (the eigenvalues of the walk on the cycle).
* P. Diaconis and D. Stroock, *Geometric bounds for eigenvalues of Markov chains*,
  Annals of Applied Probability 1 (1991), 36–61.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel unitInterval Finset

namespace TauCeti.Probability

variable {n : ℕ}

variable (n) in
/-- The flow of shortest paths on the cycle `ZMod n`. The pair `(x, y)`, at clockwise distance
`k = (y - x).val`, is routed along the clockwise arc `x, x + 1, …, x + k` with weight `1` when
`2 k < n`, along the counterclockwise arc `x, x - 1, …, x - (n - k)` with weight `1` when
`n < 2 k`, and along each of the two arcs with weight `1/2` when `2 k = n`. -/
def cycleGeodesicFlow (x y : ZMod n) : List (ZMod n) →₀ ℝ :=
  Finsupp.single ((List.range ((y - x).val + 1)).map fun i : ℕ ↦ x + (i : ZMod n))
      (if 2 * (y - x).val < n then 1 else if 2 * (y - x).val = n then 2⁻¹ else 0) +
    Finsupp.single ((List.range (n - (y - x).val + 1)).map fun i : ℕ ↦ x - (i : ZMod n))
      (1 - if 2 * (y - x).val < n then 1 else if 2 * (y - x).val = n then 2⁻¹ else 0)

variable (n) in
/-- The defining formula of the flow of shortest paths on the cycle. -/
theorem cycleGeodesicFlow_def (x y : ZMod n) :
    cycleGeodesicFlow n x y =
      Finsupp.single ((List.range ((y - x).val + 1)).map fun i : ℕ ↦ x + (i : ZMod n))
          (if 2 * (y - x).val < n then 1 else if 2 * (y - x).val = n then 2⁻¹ else 0) +
        Finsupp.single ((List.range (n - (y - x).val + 1)).map fun i : ℕ ↦ x - (i : ZMod n))
          (1 - if 2 * (y - x).val < n then 1 else if 2 * (y - x).val = n then 2⁻¹ else 0) :=
  (rfl)

/-! ### Arcs -/

/-- The arc of `k` steps of `d` from `x`: the list `x, x + d, …, x + k • d`. -/
private def arc (x d : ZMod n) (k : ℕ) : List (ZMod n) :=
  (List.range (k + 1)).map fun i ↦ x + i • d

private theorem arc_zero (x d : ZMod n) : arc x d 0 = [x] := by
  simp [arc]

private theorem arc_succ (x d : ZMod n) (k : ℕ) : arc x d (k + 1) = x :: arc (x + d) d k := by
  rw [arc, List.range_succ_eq_map, List.map_cons, List.map_map, arc]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [succ_nsmul', ← add_assoc]

private theorem arc_one (x : ZMod n) (k : ℕ) :
    ((List.range (k + 1)).map fun i : ℕ ↦ x + (i : ZMod n)) = arc x 1 k := by
  refine List.map_congr_left fun i _ ↦ ?_
  simp

private theorem arc_neg_one (x : ZMod n) (k : ℕ) :
    ((List.range (k + 1)).map fun i : ℕ ↦ x - (i : ZMod n)) = arc x (-1) k := by
  refine List.map_congr_left fun i _ ↦ ?_
  simp [sub_eq_add_neg]

private theorem consecutivePairs_arc_succ (x d : ZMod n) (k : ℕ) :
    (arc x d (k + 1)).consecutivePairs = (x, x + d) :: (arc (x + d) d k).consecutivePairs := by
  cases k with
  | zero => simp [arc_succ, arc_zero, List.consecutivePairs_cons_cons]
  | succ k => rw [arc_succ, arc_succ, List.consecutivePairs_cons_cons]

private theorem length_consecutivePairs_arc (x d : ZMod n) (k : ℕ) :
    (arc x d k).consecutivePairs.length = k := by
  simp [arc]

/-- An arc whose steps all have positive conductance is a chain path. -/
private theorem isChainPath_arc {κ : Kernel (ZMod n) (ZMod n)} {π : Measure (ZMod n)} {d : ZMod n}
    (hd : ∀ u, 0 < π.real {u} * (κ u).real {u + d}) (x : ZMod n) (k : ℕ) :
    IsChainPath κ π x (x + k • d) (arc x d k) := by
  induction k generalizing x with
  | zero => simp [arc_zero]
  | succ k ih =>
    rw [arc_succ, succ_nsmul', ← add_assoc]
    exact IsChainPath.cons (hd x) (ih (x + d))

/-! ### The flow -/

/-- The weight of the clockwise arc for a pair at clockwise distance `k`. -/
private def geodesicWeight (n k : ℕ) : ℝ :=
  if 2 * k < n then 1 else if 2 * k = n then 2⁻¹ else 0

private theorem geodesicWeight_of_lt {k : ℕ} (h : 2 * k < n) : geodesicWeight n k = 1 :=
  ite_eq_left h

private theorem geodesicWeight_of_eq {k : ℕ} (h : 2 * k = n) : geodesicWeight n k = 2⁻¹ := by
  rw [geodesicWeight, ite_eq_right (by omega), ite_eq_left h]

private theorem geodesicWeight_of_gt {k : ℕ} (h : n < 2 * k) : geodesicWeight n k = 0 := by
  rw [geodesicWeight, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem cycleGeodesicFlow_eq_arc (x y : ZMod n) :
    cycleGeodesicFlow n x y =
      Finsupp.single (arc x 1 (y - x).val) (geodesicWeight n (y - x).val) +
        Finsupp.single (arc x (-1) (n - (y - x).val)) (1 - geodesicWeight n (y - x).val) := by
  rw [cycleGeodesicFlow_def, arc_one, arc_neg_one, geodesicWeight]

private theorem geodesicWeight_nonneg (k : ℕ) : 0 ≤ geodesicWeight n k := by
  unfold geodesicWeight; split_ifs <;> norm_num

private theorem geodesicWeight_le_one (k : ℕ) : geodesicWeight n k ≤ 1 := by
  unfold geodesicWeight; split_ifs <;> norm_num

variable [NeZero n]

/-- Summed over all starting points, an arc of `k` steps of `d` passes `k` times through each
edge from `z` to `z + d`, and never through another pair. -/
private theorem sum_count_consecutivePairs_arc (d z w : ZMod n) (k : ℕ) :
    ∑ x, (arc x d k).consecutivePairs.count (z, w) = if w = z + d then k else 0 := by
  induction k with
  | zero => simp [arc_zero, List.consecutivePairs]
  | succ k ih =>
    simp only [consecutivePairs_arc_succ, List.count_cons, sum_add_distrib]
    have hshift : ∑ x, (arc (x + d) d k).consecutivePairs.count (z, w) =
        ∑ x, (arc x d k).consecutivePairs.count (z, w) :=
      Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ ↦ rfl
    rw [hshift, ih]
    simp only [beq_iff_eq, Prod.mk.injEq]
    rw [sum_ite, sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    split_ifs with h
    · subst h
      rw [show filter (fun x ↦ x = z ∧ x + d = z + d) univ = {z} by ext; simp]
      simp
    · rw [show filter (fun x ↦ x = z ∧ x + d = w) univ = ∅ by
        ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        rintro rfl; exact Ne.symm h]
      simp

/-- A step of the lazy walk from `u` to `u + 1` has positive conductance when `0 < p`. -/
private theorem conductance_add_one_pos {p : I} (hp : 0 < (p : ℝ)) (u : ZMod n) :
    0 < (uniformOn (Set.univ : Set (ZMod n))).real {u} * (cycleWalk n p u).real {u + 1} := by
  refine mul_pos (by simp [NeZero.pos n]) ?_
  simp only [cycleWalk_real_singleton, ↓reduceIte]
  split_ifs <;> linarith [le_one p]

/-- A step of the lazy walk from `u` to `u - 1` has positive conductance when `p < 1`. -/
private theorem conductance_sub_one_pos {p : I} (hp : (p : ℝ) < 1) (u : ZMod n) :
    0 < (uniformOn (Set.univ : Set (ZMod n))).real {u} * (cycleWalk n p u).real {u + -1} := by
  refine mul_pos (by simp [NeZero.pos n]) ?_
  simp only [← sub_eq_add_neg, cycleWalk_real_singleton, ↓reduceIte]
  split_ifs <;> linarith [nonneg p]

/-- **The shortest paths form a flow.** For `0 < p < 1`, the flow `cycleGeodesicFlow n` is a flow
of paths of the lazy walk on the cycle, under the uniform law, for the chain that redraws from the
uniform law. -/
theorem isPathFlow_cycleGeodesicFlow {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsPathFlow (cycleWalk n p) (uniformOn Set.univ) (Kernel.const (ZMod n) (uniformOn Set.univ))
      (uniformOn Set.univ) (cycleGeodesicFlow n) := by
  classical
  refine isPathFlow_iff.2 fun x y _ ↦ ?_
  have hk := (ZMod.val_lt (y - x)).le
  rw [cycleGeodesicFlow_eq_arc]
  refine ⟨fun l hl ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain rfl | rfl : l = arc x 1 (y - x).val ∨ l = arc x (-1) (n - (y - x).val) := by
      have := Finsupp.support_add hl
      simp only [mem_union] at this
      rcases this with h | h
      · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
      · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    · convert isChainPath_arc (conductance_add_one_pos hp₀) x (y - x).val using 1
      rw [nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]
    · convert isChainPath_arc (conductance_sub_one_pos hp₁) x (n - (y - x).val) using 1
      rw [smul_neg, nsmul_one, Nat.cast_sub hk, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
  · simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    have := geodesicWeight_nonneg (n := n) (y - x).val
    have := geodesicWeight_le_one (n := n) (y - x).val
    split_ifs <;> linarith
  · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring

/-! ### Edge loads -/

/-- The weight of the counterclockwise arc at distance `k` is that of the clockwise arc at
distance `n - k`. -/
private theorem geodesicWeight_sub {k : ℕ} (hk : k ≤ n) :
    geodesicWeight n (n - k) = 1 - geodesicWeight n k := by
  have := NeZero.pos n
  unfold geodesicWeight
  split_ifs <;> first | omega | norm_num

/-- The sum `∑_u c_u (u.val)²` over the clockwise distances `u.val`, with `c_u` the weight of
the clockwise arc. -/
private def geodesicSum (n : ℕ) [NeZero n] : ℝ :=
  ∑ u : ZMod n, geodesicWeight n u.val * (u.val : ℝ) ^ 2

/-- The counterclockwise arcs contribute the same sum as the clockwise ones. -/
private theorem sum_one_sub_geodesicWeight_mul_sq :
    ∑ u : ZMod n, (1 - geodesicWeight n u.val) * ((n - u.val : ℕ) : ℝ) ^ 2 = geodesicSum n := by
  rw [geodesicSum, ← Fintype.sum_equiv (Equiv.neg (ZMod n))
    (fun u ↦ geodesicWeight n (-u).val * ((-u).val : ℝ) ^ 2)
    (fun u ↦ geodesicWeight n u.val * (u.val : ℝ) ^ 2) fun _ ↦ rfl]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [ZMod.neg_val]
  split_ifs with hu
  · simp [hu, geodesicWeight, NeZero.pos n]
  · rw [geodesicWeight_sub (ZMod.val_lt u).le]

/-- **The load of the shortest paths.** Under the uniform law, the load that the flow of shortest
paths puts on the pair `(z, w)` is `n⁻² ∑_u c_u (u.val)²` for each of the relations `w = z + 1`
and `w = z - 1` that holds. -/
private theorem edgeLoad_cycleGeodesicFlow_eq (z w : ZMod n) :
    edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow n) z w =
      geodesicSum n / n ^ 2 * ((if z + 1 = w then 1 else 0) + (if z - 1 = w then 1 else 0)) := by
  classical
  -- The contribution of the pair `(x, x + u)`, before weighting by the target conductance.
  have hpair (x u : ZMod n) : (cycleGeodesicFlow n x (x + u)).sum (fun l r ↦
      r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)) =
      geodesicWeight n u.val * ((arc x 1 u.val).consecutivePairs.count (z, w) : ℝ) * u.val +
        (1 - geodesicWeight n u.val) *
          ((arc x (-1) (n - u.val)).consecutivePairs.count (z, w) : ℝ) * (n - u.val : ℕ) := by
    rw [cycleGeodesicFlow_eq_arc, add_sub_cancel_left,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      length_consecutivePairs_arc, length_consecutivePairs_arc]
  -- Summing over the starting points `x` counts each step of the arcs once.
  have hstart (u : ZMod n) : ∑ x : ZMod n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
      (cycleGeodesicFlow n x (x + u)).sum (fun l r ↦
        r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)) =
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (geodesicWeight n u.val * (u.val : ℝ) ^ 2 *
        (if z + 1 = w then 1 else 0) + (1 - geodesicWeight n u.val) * ((n - u.val : ℕ) : ℝ) ^ 2 *
          (if z - 1 = w then 1 else 0)) := by
    simp only [hpair, ← mul_sum, sum_add_distrib, ← sum_mul, ← Nat.cast_sum,
      sum_count_consecutivePairs_arc, eq_comm (a := w), ← sub_eq_add_neg]
    split_ifs <;> push_cast <;> ring
  rw [edgeLoad_def]
  simp only [Kernel.const_apply, uniformOn_univ_real_singleton, ZMod.card]
  calc _ = ∑ x : ZMod n, ∑ u : ZMod n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
        (cycleGeodesicFlow n x (x + u)).sum (fun l r ↦
          r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)) :=
        sum_congr rfl fun x _ ↦ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hstart, ← mul_sum, sum_add_distrib, ← sum_mul,
        sum_one_sub_geodesicWeight_mul_sq]
      rw [← geodesicSum]
      ring

/-! ### The value of the load -/

private theorem geodesicSum_eq_sum_range :
    geodesicSum n = ∑ k ∈ range n, geodesicWeight n k * (k : ℝ) ^ 2 :=
  sum_nbij' (fun u ↦ u.val) (fun k ↦ (k : ZMod n)) (fun u _ ↦ mem_range.2 (ZMod.val_lt u))
    (fun _ _ ↦ mem_univ _) (fun u _ ↦ ZMod.natCast_zmod_val u)
    (fun _ hk ↦ ZMod.val_cast_of_lt (mem_range.1 hk)) fun _ _ ↦ rfl

private theorem sum_range_succ_sq_mul_six (m : ℕ) :
    (∑ k ∈ range (m + 1), (k : ℝ) ^ 2) * 6 = (m + 1) * m * (2 * m + 1) := by
  have h := sum_range_id_sq_mul_six (m + 1)
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
  exact_mod_cast h

/-- For odd `n = 2 m + 1` the pairs at clockwise distance at most `m` go clockwise. -/
private theorem twentyFour_mul_geodesicSum_of_odd (hn : Odd n) :
    24 * geodesicSum n = n * (n ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ := hn
  rw [geodesicSum_eq_sum_range, show 2 * m + 1 = (m + 1) + m by ring, sum_range_add]
  have h₁ : ∑ k ∈ range (m + 1), geodesicWeight (m + 1 + m) k * (k : ℝ) ^ 2 =
      ∑ k ∈ range (m + 1), (k : ℝ) ^ 2 :=
    sum_congr rfl fun k hk ↦ by rw [geodesicWeight_of_lt (by grind), one_mul]
  have h₂ : ∑ k ∈ range m, geodesicWeight (m + 1 + m) (m + 1 + k) *
      ((m + 1 + k : ℕ) : ℝ) ^ 2 = 0 :=
    sum_eq_zero fun k _ ↦ by rw [geodesicWeight_of_gt (by omega), zero_mul]
  rw [h₁, h₂, add_zero]
  have := sum_range_succ_sq_mul_six m
  push_cast
  linear_combination 4 * this

/-- For even `n = 2 m` the pairs at clockwise distance less than `m` go clockwise, and those at
distance `m` take each arc with weight `1/2`. -/
private theorem twentyFour_mul_geodesicSum_of_even (hn : Even n) :
    24 * geodesicSum n = n * (n ^ 2 + 2) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.pos (m + m); omega⟩
  rw [geodesicSum_eq_sum_range, sum_range_add, sum_range_succ' (fun k ↦
    geodesicWeight (m + 1 + (m + 1)) (m + 1 + k) * ((m + 1 + k : ℕ) : ℝ) ^ 2) m]
  have h₁ : ∑ k ∈ range (m + 1), geodesicWeight (m + 1 + (m + 1)) k * (k : ℝ) ^ 2 =
      ∑ k ∈ range (m + 1), (k : ℝ) ^ 2 :=
    sum_congr rfl fun k hk ↦ by rw [geodesicWeight_of_lt (by grind), one_mul]
  have h₂ : ∑ k ∈ range m, geodesicWeight (m + 1 + (m + 1)) (m + 1 + (k + 1)) *
      ((m + 1 + (k + 1) : ℕ) : ℝ) ^ 2 = 0 :=
    sum_eq_zero fun k _ ↦ by rw [geodesicWeight_of_gt (by omega), zero_mul]
  rw [h₁, h₂, geodesicWeight_of_eq (by omega), zero_add]
  have := sum_range_succ_sq_mul_six m
  push_cast
  linear_combination 4 * this

private theorem twentyFour_mul_geodesicSum_le : 24 * geodesicSum n ≤ n * (n ^ 2 + 2) := by
  rcases Nat.even_or_odd n with hn | hn
  · exact (twentyFour_mul_geodesicSum_of_even hn).le
  · rw [twentyFour_mul_geodesicSum_of_odd hn]
    gcongr
    linarith

omit [NeZero n] in
/-- On a cycle of at least three states, the two neighbours of a state are distinct. -/
private theorem add_one_ne_sub_one (hn : 2 < n) (z : ZMod n) : z + 1 ≠ z - 1 := fun h ↦ by
  have h2 : (2 : ZMod n) = 0 := by linear_combination h
  simpa [h2] using ZMod.val_cast_of_lt (n := n) (a := 2) hn

/-- The load of an edge of the cycle, from the value of the sum `∑_u c_u (u.val)²`. -/
private theorem edgeLoad_cycleGeodesicFlow_of_twentyFour_mul_geodesicSum_eq (hn : 2 < n)
    {C : ℝ} (hC : 24 * geodesicSum n = n * C) {z w : ZMod n} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
      (cycleGeodesicFlow n) z w = C / (24 * n) := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hne := add_one_ne_sub_one hn z
  rw [edgeLoad_cycleGeodesicFlow_eq]
  rcases hw with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right hne.symm]
    field_simp
    linear_combination hC
  · rw [ite_eq_right hne, ite_eq_left rfl]
    field_simp
    linear_combination hC

/-- **The load of the shortest paths, odd cycles.** For odd `n`, the flow of shortest paths puts
the load `(n² - 1) / (24 n)` on each edge from `z` to `z + 1` or to `z - 1`. -/
theorem edgeLoad_cycleGeodesicFlow_of_odd (hn : Odd n) {z w : ZMod n}
    (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
      (cycleGeodesicFlow n) z w = (n ^ 2 - 1) / (24 * n) := by
  rcases (show n = 1 ∨ 2 < n by obtain ⟨m, rfl⟩ := hn; omega) with rfl | hn'
  · have h := twentyFour_mul_geodesicSum_of_odd hn
    norm_num at h
    rw [edgeLoad_cycleGeodesicFlow_eq, h]
    norm_num
  · exact edgeLoad_cycleGeodesicFlow_of_twentyFour_mul_geodesicSum_eq hn'
      (twentyFour_mul_geodesicSum_of_odd hn) hw

/-- **The load of the shortest paths, even cycles.** For even `n ≥ 4`, the flow of shortest paths
puts the load `(n² + 2) / (24 n)` on each edge from `z` to `z + 1` or to `z - 1`. On two states
the two edges coincide and the load is twice as large. -/
theorem edgeLoad_cycleGeodesicFlow_of_even (hn : 2 < n) (he : Even n) {z w : ZMod n}
    (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
      (cycleGeodesicFlow n) z w = (n ^ 2 + 2) / (24 * n) :=
  edgeLoad_cycleGeodesicFlow_of_twentyFour_mul_geodesicSum_eq hn
    (twentyFour_mul_geodesicSum_of_even he) hw

/-- The flow of shortest paths puts no load on a pair that is not an edge of the cycle. -/
theorem edgeLoad_cycleGeodesicFlow_of_ne {z w : ZMod n} (h₁ : w ≠ z + 1) (h₂ : w ≠ z - 1) :
    edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
      (cycleGeodesicFlow n) z w = 0 := by
  rw [edgeLoad_cycleGeodesicFlow_eq, ite_eq_right (Ne.symm h₁), ite_eq_right (Ne.symm h₂)]
  simp

/-! ### The spectral gap -/

/-- The canonical-path bound for the lazy walk on the cycle, from a bound on the sum
`∑_u c_u (u.val)²`. -/
private theorem div_le_spectralGap_cycleWalk_of_twentyFour_mul_geodesicSum_le (hn : 2 ≤ n)
    {C : ℝ} (hC : 24 * geodesicSum n ≤ n * C) (p : I) :
    12 * min (p : ℝ) (1 - p) / C ≤ (cycleWalk n p).spectralGap (uniformOn Set.univ) := by
  set m := min (p : ℝ) (1 - p)
  have hm₀ : 0 ≤ m := le_min (nonneg p) (by linarith [le_one p])
  rcases hm₀.eq_or_lt with hm | hm
  · rw [← hm, mul_zero, zero_div]
    exact spectralGap_nonneg
  rcases le_or_gt C 0 with hC₀ | hC₀
  · exact (div_nonpos_of_nonneg_of_nonpos (by positivity) hC₀).trans spectralGap_nonneg
  have hp₀ : 0 < (p : ℝ) := hm.trans_le (min_le_left _ _)
  have hp₁ : (p : ℝ) < 1 := by linarith [hm.trans_le (min_le_right _ _)]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h01 : (0 : ZMod n) ≠ 1 := fun h ↦ by
    simpa [← h] using ZMod.val_cast_of_lt (n := n) (a := 1) hn
  rw [show 12 * m / C = (C / (12 * m))⁻¹ by rw [inv_div]]
  refine inv_le_spectralGap_of_edgeLoad_le _ _ ⟨0, 1, h01, ?_, ?_⟩
    (isPathFlow_cycleGeodesicFlow hp₀ hp₁) fun z w hzw _ ↦ ?_
  · exact pos_iff_ne_zero.2 (uniformOn_univ_singleton_ne_zero 0)
  · exact pos_iff_ne_zero.2 (uniformOn_univ_singleton_ne_zero 1)
  -- The conductance of an edge is at least `n⁻¹ (m / 2)`, and its load at most `C / (24 n)`.
  set e : ℝ := (if z + 1 = w then 1 else 0) + (if z - 1 = w then 1 else 0) with he
  have he₀ : 0 ≤ e := by positivity
  have hQ : (n : ℝ)⁻¹ * (m / 2) * e ≤
      (uniformOn (Set.univ : Set (ZMod n))).real {z} * (cycleWalk n p z).real {w} := by
    rw [uniformOn_univ_real_singleton, ZMod.card, cycleWalk_real_singleton, ite_eq_right hzw, he,
      zero_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn₀.le)
    have := min_le_left (p : ℝ) (1 - p)
    have := min_le_right (p : ℝ) (1 - p)
    split_ifs <;> linarith
  calc edgeLoad (Kernel.const (ZMod n) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow n) z w = geodesicSum n / n ^ 2 * e := edgeLoad_cycleGeodesicFlow_eq z w
    _ ≤ C / (24 * n) * e := by
        refine mul_le_mul_of_nonneg_right ?_ he₀
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = C / (12 * m) * ((n : ℝ)⁻¹ * (m / 2) * e) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)

/-- **Canonical paths on the cycle.** For `n ≥ 2`, the spectral gap of the lazy walk on the cycle
`ZMod n` under its uniform law is at least `12 min(p, 1 - p) / (n² + 2)`, which is
`6 / (n² + 2)` for `p = 1/2`. -/
theorem div_le_spectralGap_cycleWalk (hn : 2 ≤ n) (p : I) :
    12 * min (p : ℝ) (1 - p) / (n ^ 2 + 2) ≤
      (cycleWalk n p).spectralGap (uniformOn Set.univ) :=
  div_le_spectralGap_cycleWalk_of_twentyFour_mul_geodesicSum_le hn
    twentyFour_mul_geodesicSum_le p

/-- **Canonical paths on odd cycles.** For odd `n`, the spectral gap of the lazy walk on the cycle
`ZMod n` under its uniform law is at least `12 min(p, 1 - p) / (n² - 1)`, which is
`6 / (n² - 1)` for `p = 1/2`. For `n = 1` the bound is the junk value `0`. -/
theorem div_le_spectralGap_cycleWalk_of_odd (hn : Odd n) (p : I) :
    12 * min (p : ℝ) (1 - p) / (n ^ 2 - 1) ≤
      (cycleWalk n p).spectralGap (uniformOn Set.univ) := by
  rcases (show n = 1 ∨ 2 ≤ n by obtain ⟨m, rfl⟩ := hn; omega) with rfl | hn'
  · rw [show ((1 : ℕ) : ℝ) ^ 2 - 1 = 0 by norm_num, div_zero]
    exact spectralGap_nonneg
  · exact div_le_spectralGap_cycleWalk_of_twentyFour_mul_geodesicSum_le hn'
      (twentyFour_mul_geodesicSum_of_odd hn).le p

end TauCeti.Probability
