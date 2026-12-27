/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import TauCeti.Probability.Percolation.Dimension
import TauCeti.Probability.Percolation.UpperBound
import TauCeti.Probability.Percolation.SelfAvoidingWalk
import TauCeti.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Small contours and numerical bounds for bond percolation

For lengths four, six and eight we count square-lattice cycles with a prescribed first step
and surrounding cycles as sets of undirected edges. The enumeration considers all `4^(n-1)`
continuations of the first step. Already at length ten this means 262144 walks before
filtering, so we stop the exhaustive checks at eight.

At these three lengths the set `TauCeti.surroundingCyclesAt k n` from Peierls's estimate contains
exactly one cycle in the last possible column `k = (n - 4) / 2`. We use
`SimpleGraph.Walk.IsCycle.exists_isCycle_snd_eq_edges_perm` to start at a ray crossing.
Taking sets of undirected edges ensures that rooting a cycle at several crossings counts it
only once.

We evaluate Peierls's bound at `4/5` and `7/10`, show that the inner contour series diverges
at `2/3`, and combine the upper and lower bounds for the critical probability. In particular,
`TauCeti.Examples.Percolation.le_percolationProb_two_four_fifths` gives `θ₂(4/5) ≥ 151/160`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018,
  Theorems 3.2 and 3.12, for the contour argument. We use the contour series and its
  explicit bound for `p > 2/3` from `TauCeti.Probability.Percolation.Peierls`.
-/

open SimpleGraph SimpleGraph.Walk unitInterval

namespace TauCeti.Examples.Percolation

private abbrev Point := Fin 2 → ℤ

-- Enumerate supports instead of reducing casts in endpoint-indexed walks. The endpoint
-- is translated to zero, so the same enumeration works for every column of the ray.
private def walksToZero : ℕ → Point → Multiset (List Point)
  | 0, x => if x = 0 then {[x]} else 0
  | n + 1, x => ((latticeGraph 2).neighborFinset x).val.bind fun z =>
      (walksToZero n z).map (x :: ·)

private theorem mem_walksToZero (n : ℕ) (x y : Point) (l : List Point) :
    l ∈ walksToZero n (x - y) ↔
      ∃ p : (latticeGraph 2).Walk x y, p.length = n ∧ p.support.map (· - y) = l := by
  suffices l ∈ walksToZero n (x - y) ↔
      l ∈ (fun p : (latticeGraph 2).Walk x y => p.support.map (· - y)) '' {p | p.length = n} by
    simpa only [Set.mem_image, Set.mem_ofPred_eq] using this
  induction n generalizing x l with
  | zero =>
    by_cases h : x = y
    · subst x
      rw [setOfPred_length_eq_zero]
      simp [walksToZero]
    · rw [setOfPred_length_eq_zero_of_ne _ h]
      simp [walksToZero, sub_eq_zero, h]
  | succ n ih =>
    -- Index the first step by its untranslated endpoint.
    rw [walksToZero, Multiset.mem_bind, (Equiv.subRight y).surjective.exists,
      setOfPred_length_eq_add_one]
    simp only [Equiv.subRight_apply, Finset.mem_val, SimpleGraph.mem_neighborFinset,
      latticeGraph_adj, Pi.sub_apply, sub_sub_sub_cancel_right, Multiset.mem_map, ih,
      Set.image_iUnion, Set.image_image, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
      support_cons, List.map_cons, exists_prop]
    grind

-- With the prescribed first step, a cycle consists of that step followed by a path
-- back to the start. The tail must have no repeated vertices, including the endpoint.
private def rooted (n : ℕ) : Finset (List Point) :=
  if 3 ≤ n then
    (((walksToZero (n - 1) ![0, -1]).filter (·.Nodup)).map (0 :: ·)).toFinset
  else ∅

private abbrev top (k : ℕ) : Point := ![(k : ℤ), 0]
private abbrev bottom (k : ℕ) : Point := ![(k : ℤ), -1]

private def relativeSupport (k : ℕ) (c : (latticeGraph 2).Walk (top k) (top k)) :
    List Point := c.support.map (· - top k)

private theorem relativeSupport_cons (k : ℕ) {z : Point}
    (h : (latticeGraph 2).Adj (top k) z) (p : (latticeGraph 2).Walk z (top k)) :
    relativeSupport k (p.cons h) = 0 :: p.support.map (· - top k) := by
  simp only [relativeSupport, support_cons, List.map_cons, sub_self]

private def rootedCycles (n k : ℕ) : Set ((latticeGraph 2).Walk (top k) (top k)) :=
  {c | c.IsCycle ∧ c.length = n ∧ c.snd = bottom k}

private theorem mem_rooted (n k : ℕ) (l : List Point) :
    l ∈ rooted n ↔ l ∈ relativeSupport k '' rootedCycles n k := by
  simp only [Set.mem_image, rootedCycles, Set.mem_ofPred_eq, and_assoc]
  have hdiff : bottom k - top k = ![0, -1] := by
    ext i
    fin_cases i <;> simp [bottom, top]
  have ha : (latticeGraph 2).Adj (top k) (bottom k) := by
    rw [← SimpleGraph.mem_edgeSet, Sym2.eq_swap]
    exact rayEdges_subset_edgeSet (mem_rayEdges.mpr ⟨k, rfl⟩)
  rw [rooted, ← hdiff]
  split
  · simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter, mem_walksToZero]
    constructor
    · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hd⟩, rfl⟩
      have hlen : (p.cons ha).length = n := by rw [length_cons, hp]; omega
      refine ⟨p.cons ha, isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩,
        hlen, snd_cons _ _, relativeSupport_cons _ _ _⟩
      rw [isPath_def, support_tail_of_not_nil _ not_nil_cons, support_cons, List.tail_cons]
      exact (List.nodup_map_iff sub_left_injective).mp hd
    · rintro ⟨c, hc, hlen, hs, rfl⟩
      rw [← hs]
      refine ⟨_, ⟨⟨c.tail, by rw [length_tail, hlen], rfl⟩, ?_⟩, ?_⟩
      · exact hc.isPath_tail.support_nodup.map sub_left_injective
      · rw [← relativeSupport_cons k (c.adj_snd hc.not_nil), cons_tail_eq _ hc.not_nil]
  · simp only [Finset.notMem_empty, false_iff, not_exists]
    rintro c ⟨hc, rfl, -⟩
    exact ‹¬_› hc.three_le_length

private theorem relativeSupport_injective (k : ℕ) : Function.Injective (relativeSupport k) := by
  unfold relativeSupport
  exact (List.map_injective_iff.mpr sub_left_injective).comp support_injective

-- Undo the horizontal translation before testing the parity of the ray crossings.
private def edgeList (k : ℕ) (l : List Point) : List (Sym2 Point) :=
  let vertices := l.map (· + top k)
  vertices.zipWith (s(·, ·)) vertices.tail

private theorem edgeList_relativeSupport (k : ℕ) (c : (latticeGraph 2).Walk (top k) (top k)) :
    edgeList k (relativeSupport k c) = c.edges := by
  simp only [edgeList, relativeSupport, List.map_map, Function.comp_def, sub_add_cancel,
    List.map_id', edges_eq_zipWith_support]

private def surrounding (n k : ℕ) : Finset (List Point) :=
  (rooted n).filter fun l => (edgeList k l).countP (· ∈ rayEdges) % 2 = 1

private theorem mem_surrounding (n k : ℕ) (l : List Point) :
    l ∈ surrounding n k ↔ l ∈ relativeSupport k '' surroundingCyclesAt k n := by
  rw [surrounding, Finset.mem_filter, mem_rooted n k]
  simp only [Set.mem_image, rootedCycles, Set.mem_ofPred_eq, mem_surroundingCyclesAt,
    ← exists_and_right]
  refine exists_congr fun c => ?_
  rw [and_right_comm]
  refine and_congr_left fun h => ?_
  rw [← h, edgeList_relativeSupport, surrounds_iff, Nat.odd_iff, bottom]
  tauto

private theorem ncard_rootedCycles (n k : ℕ) :
    (rootedCycles n k).ncard = (rooted n).card ∧
      (surroundingCyclesAt k n).ncard = (surrounding n k).card := by
  constructor <;>
    rw [← Set.ncard_image_of_injective _ (relativeSupport_injective k), ← Set.ncard_coe_finset] <;>
    apply congrArg Set.ncard <;> ext l <;> rw [Finset.mem_coe]
  · exact (mem_rooted n k l).symm
  · exact (mem_surrounding n k l).symm

-- Distinct ray edges of a single contour can give different rooted walks.
-- Taking a union of finsets of edge sets removes all such duplicates.
private def contours (n : ℕ) : Finset (Finset (Sym2 Point)) :=
  (Finset.range ((n - 2) / 2)).biUnion fun k =>
    (surrounding n k).image fun l => (edgeList k l).toFinset

private def contourSets (n : ℕ) : Set (Finset (Sym2 Point)) :=
  {s | ∃ u, ∃ c : (latticeGraph 2).Walk u u,
    c.IsCycle ∧ c.Surrounds ∧ c.length = n ∧ c.edges.toFinset = s}

private theorem mem_contours (n : ℕ) (s : Finset (Sym2 Point)) :
    s ∈ contours n ↔ s ∈ contourSets n := by
  simp only [contours, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_surrounding,
    Set.mem_image, contourSets, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, -, _, ⟨c, hmem, rfl⟩, rfl⟩
    obtain ⟨hc, ho, hn, -⟩ := mem_surroundingCyclesAt.mp hmem
    exact ⟨_, c, hc, ho, hn, by rw [edgeList_relativeSupport]⟩
  · rintro ⟨u, c, hc, ho, rfl, rfl⟩
    obtain ⟨k, he⟩ := ho.exists_mem_edges
    rw [Sym2.eq_swap] at he
    obtain ⟨d, hd, hsnd, hp⟩ := hc.exists_isCycle_snd_eq_edges_perm he
    have hdmem : d ∈ surroundingCyclesAt k c.length := by
      refine mem_surroundingCyclesAt.mpr ⟨hd, (surrounds_iff_of_edges_perm hp).mpr ho, ?_, hsnd⟩
      simpa only [length_edges] using hp.length_eq
    have hlen := two_mul_add_four_le_of_mem_surroundingCyclesAt hdmem
    refine ⟨k, by omega, _, ⟨d, hdmem, rfl⟩, ?_⟩
    rw [edgeList_relativeSupport, List.toFinset_eq_of_perm _ _ hp]

private theorem ncard_contourSets (n : ℕ) : (contourSets n).ncard = (contours n).card := by
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext s
  rw [Finset.mem_coe, mem_contours]

-- The middle count is for the extremal column, where n = 2k + 4.
example (k : ℕ) :
    (rootedCycles 4 k).ncard = 2 ∧
      (surroundingCyclesAt 0 4).ncard = 1 ∧
      (contourSets 4).ncard = 1 := by
  rw [(ncard_rootedCycles _ k).1, (ncard_rootedCycles _ 0).2, ncard_contourSets]
  decide +kernel

example (k : ℕ) :
    (rootedCycles 6 k).ncard = 6 ∧
      (surroundingCyclesAt 1 6).ncard = 1 ∧
      (contourSets 6).ncard = 4 := by
  rw [(ncard_rootedCycles _ k).1, (ncard_rootedCycles _ 1).2, ncard_contourSets]
  decide +kernel

example (k : ℕ) :
    (rootedCycles 8 k).ncard = 28 ∧
      (surroundingCyclesAt 2 8).ncard = 1 ∧
      (contourSets 8).ncard = 22 := by
  rw [(ncard_rootedCycles _ k).1, (ncard_rootedCycles _ 2).2, ncard_contourSets]
  decide +kernel

-- Compare the tabulated counts, including the larger lengths, with the path bound.
example : ∀ p ∈ [(4, 2), (6, 6), (8, 28), (10, 140), (12, 744), (14, 4116)],
    p.2 ≤ 3 ^ (p.1 - 2) := by decide

/-! ## Peierls's bound at specific parameters -/

private noncomputable def contourBound (p : ℝ) (m : ℕ) : ℝ :=
  let q := 3 * (1 - p)
  q ^ (2 * m + 4) / (9 * (1 - q) * (1 - q ^ 2))

private theorem contourBound_four_fifths : contourBound (4 / 5) 0 = 9 / 160 := by
  norm_num [contourBound]

/-- At parameter `4/5` on the square lattice, the percolation probability is at least `151/160`. -/
public theorem le_percolationProb_two_four_fifths :
    151 / 160 ≤ percolationProb 2 ⟨4 / 5, by constructor <;> norm_num⟩ := by
  set p : I := ⟨4 / 5, _⟩
  have h : (bondPercolation 2 p).real (closedDualCycleEvent 0) ≤ 9 / 160 := by
    rw [← contourBound_four_fifths, contourBound]
    exact bondPercolation_real_closedDualCycleEvent_le (p := p) (by norm_num [p]) 0
  refine le_trans ?_ (pow_mul_one_sub_bondPercolation_real_closedDualCycleEvent_le_percolationProb
    p 0)
  rw [pow_zero, one_mul]
  linarith

example {m : ℕ} (hm : 7 ≤ m) : contourBound (7 / 10) m < 1 := by
  have h : (3 : ℝ) * (1 - 7 / 10) = 9 / 10 := by norm_num
  rw [contourBound, h]
  have hn : 18 ≤ 2 * m + 4 := by omega
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)) ?_
  norm_num

-- At the endpoint every summand of the inner series, starting at length four, is 1/9.
example : ¬Summable (fun j : ℕ => (3 : ℝ) ^ (j + 2) * (1 - 2 / 3) ^ (j + 4)) := by
  have h (j : ℕ) : (3 : ℝ) ^ (j + 2) * (1 - 2 / 3) ^ (j + 4) = 1 / 9 := by
    rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow]
    norm_num
  simp_rw [h]
  norm_num [summable_const_iff]

/-! ## Dependence on the dimension -/

example : criticalProb 0 = 1 ∧ 2 / 3 < criticalProb 0 := by norm_num
example : criticalProb 1 = 1 ∧ 2 / 3 < criticalProb 1 := by norm_num

example (d : ℕ) (p : I) : percolationProb 0 p ≤ percolationProb d p :=
  percolationProb_le_of_le (Nat.zero_le d) p

private theorem criticalProb_mem_Icc {d : ℕ} (hd : 2 ≤ d) :
    criticalProb d ∈ Set.Icc (1 / (2 * (d : ℝ) - 1)) (2 / 3) :=
  Set.mem_Icc.mpr ⟨one_div_le_criticalProb d, criticalProb_le_two_thirds hd⟩

example : criticalProb 2 ∈ Set.Icc (1 / 3) (2 / 3) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 - 1 = 3 by norm_num] using
    criticalProb_mem_Icc (d := 2) (by decide)

example : criticalProb 3 ∈ Set.Icc (1 / 5) (2 / 3) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * 3 - 1 = 5 by norm_num] using
    criticalProb_mem_Icc (d := 3) (by decide)

end TauCeti.Examples.Percolation
