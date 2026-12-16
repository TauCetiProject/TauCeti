/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Dual
import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Surrounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Peierls's contour bound on `ℤ²`

For a configuration `G` of bond percolation on `ℤ²`, the closed dual graph
`SimpleGraph.closedDualGraph G` has the dual edges whose crossed primal edge is closed. The event
`TauCeti.closedDualCycleEvent m` is the event that some cycle of the closed dual graph surrounds
the origin and uses a ray edge `TauCeti.rayEdges` with index `k ≥ m`, that is, crosses the
positive horizontal half-line at distance at least `m` from the origin.

Closing more edges adds dual edges, so the event is decreasing. Its probability is small when `p`
is close to `1`: with `q = 3 (1 - p)`,
`P(closedDualCycleEvent m) ≤ q ^ (2m + 4) / (9 (1 - q) (1 - q²))` for `p > 2/3`, which tends to
`0` as `m` grows. This is Peierls's union bound over contours:

* rotating and reversing, a cycle surrounding the origin that uses the ray edge with index `k`
  becomes a cycle of length `n` that starts at `(k, 0)` and steps first to `(k, -1)`; it is
  determined by its first `n` vertices, a path of length `n - 1` with a prescribed first step, so
  there are at most `3 ^ (n - 2)` of them;
* such a cycle has length `n ≥ 2k + 4`
  (`SimpleGraph.Walk.Surrounds.two_mul_add_four_le_length`);
* its `n` edges cross `n` distinct primal edges, which are all closed with probability
  `(1 - p) ^ n`.

Summing `3 ^ (n - 2) (1 - p) ^ n` over `k ≥ m` and `n ≥ 2k + 4` gives the bound. Together with the
enclosure of finite clusters by closed dual cycles and Harris's inequality, it shows that the
percolation probability on `ℤ²` is positive for `p > 2/3`.

## Main definitions

* `TauCeti.closedDualCycleEvent m`: some cycle of the closed dual graph surrounds the origin and
  uses a ray edge with index at least `m`.

## Main results

* `SimpleGraph.Walk.measurableSet_setOf_forall_mem_edgeSet_closedDualGraph`: the configurations
  whose closed dual graph contains a given closed dual walk form a measurable set;
* `SimpleGraph.Walk.IsCycle.bondPercolation_setOf_forall_mem_edgeSet_closedDualGraph`: a dual
  cycle of length `n` lies in the closed dual graph with probability `(1 - p) ^ n`;
* `TauCeti.isLowerSet_closedDualCycleEvent`: the event is decreasing in the configuration;
* `TauCeti.measurableSet_closedDualCycleEvent`: the event is measurable;
* `TauCeti.bondPercolation_real_closedDualCycleEvent_le`: for `p > 2/3` and `q = 3 (1 - p)`, its
  probability is at most `q ^ (2m + 4) / (9 (1 - q) (1 - q²))`;
* `TauCeti.exists_bondPercolation_real_closedDualCycleEvent_lt_one`: for `p > 2/3`, its
  probability is less than `1` for some `m`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, proof of
  Theorem 3.2, p. 42, and Theorem 3.12, p. 44.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Theorem 1.1, p. 3.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph SimpleGraph.Walk Filter Topology
open scoped ENNReal

namespace SimpleGraph.Walk

open TauCeti

/-- A walk of the dual lattice lies in the closed dual graph of `G` exactly when the primal edges
it crosses are all closed. -/
private theorem setOf_forall_mem_edges_eq {u : Fin 2 → ℤ} (c : (latticeGraph 2).Walk u u) :
    {G : SimpleGraph (Fin 2 → ℤ) | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet} =
      {G | Disjoint ((c.edges.map Sym2.latticeDualCrossedEdge).toFinset :
        Set (Sym2 (Fin 2 → ℤ))) G.edgeSet} := by
  ext G
  simp only [Set.mem_ofPred_eq, edgeSet_closedDualGraph, Set.mem_sdiff, Set.mem_preimage,
    Set.disjoint_left, List.coe_toFinset, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun e he => and_iff_right (c.edges_subset_edgeSet he)

/-- The configurations whose closed dual graph contains a given closed walk of the dual lattice
form a measurable set. -/
theorem measurableSet_setOf_forall_mem_edgeSet_closedDualGraph {u : Fin 2 → ℤ}
    (c : (latticeGraph 2).Walk u u) :
    MeasurableSet
      {G : SimpleGraph (Fin 2 → ℤ) | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet} := by
  rw [setOf_forall_mem_edges_eq]
  simp only [← Set.subset_compl_iff_disjoint_left]
  exact measurableSet_setOfPred.2 (measurable_edgeSet.subset measurable_const)

/-- A cycle of the dual lattice of length `n` lies in the closed dual graph with probability
`(1 - p) ^ n`: it crosses `n` distinct primal edges, which must all be closed. -/
theorem IsCycle.bondPercolation_setOf_forall_mem_edgeSet_closedDualGraph {u : Fin 2 → ℤ}
    {c : (latticeGraph 2).Walk u u} (hc : c.IsCycle) (p : I) :
    bondPercolation 2 p {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet} =
      (toNNReal (σ p) : ℝ≥0∞) ^ c.length := by
  rw [setOf_forall_mem_edges_eq, bondPercolation_setOf_disjoint_edgeSet p,
    List.toFinset_card_of_nodup,
    List.length_map, length_edges]
  · exact hc.edges_nodup.map_on fun e he e' he' h =>
      Sym2.bijOn_latticeDualCrossedEdge.injOn (c.edges_subset_edgeSet he)
        (c.edges_subset_edgeSet he') h
  · intro e he
    simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at he
    obtain ⟨e', he', rfl⟩ := he
    exact Sym2.bijOn_latticeDualCrossedEdge.mapsTo (c.edges_subset_edgeSet he')

end SimpleGraph.Walk

namespace TauCeti

/-- The event of Peierls's argument on `ℤ²`: some cycle of the closed dual graph of the
configuration surrounds the origin and uses a ray edge, from `(k, -1)` to `(k, 0)`, with index
`k ≥ m`. Such a cycle crosses only closed primal edges, and crosses the positive horizontal
half-line at distance at least `m` from the origin. -/
def closedDualCycleEvent (m : ℕ) : Set (SimpleGraph (Fin 2 → ℤ)) :=
  {G | ∃ (u : Fin 2 → ℤ) (c : (closedDualGraph G).Walk u u), c.IsCycle ∧ c.Surrounds ∧
    ∃ k : ℕ, m ≤ k ∧ s(![(k : ℤ), -1], ![(k : ℤ), 0]) ∈ c.edges}

theorem mem_closedDualCycleEvent {m : ℕ} {G : SimpleGraph (Fin 2 → ℤ)} :
    G ∈ closedDualCycleEvent m ↔
      ∃ (u : Fin 2 → ℤ) (c : (closedDualGraph G).Walk u u), c.IsCycle ∧ c.Surrounds ∧
        ∃ k : ℕ, m ≤ k ∧ s(![(k : ℤ), -1], ![(k : ℤ), 0]) ∈ c.edges :=
  Iff.rfl

/-- A cycle using a ray edge with index at least `m + 1` uses one with index at least `m`. -/
theorem closedDualCycleEvent_anti : Antitone closedDualCycleEvent := by
  rintro m m' hm G ⟨u, c, hc, hs, k, hk, he⟩
  exact ⟨u, c, hc, hs, k, hm.trans hk, he⟩

/-- The event `closedDualCycleEvent m` is decreasing: closing more edges adds dual edges. -/
theorem isLowerSet_closedDualCycleEvent (m : ℕ) : IsLowerSet (closedDualCycleEvent m) := by
  rintro G H hHG ⟨u, c, hc, hs, k, hk, he⟩
  have hle := closedDualGraph_anti hHG
  exact ⟨u, c.mapLe hle, hc.mapLe hle, (surrounds_mapLe hle).2 hs, k, hk,
    by rwa [edges_mapLe_eq_edges]⟩

/-- The cycles of the lattice of length `n` that surround the origin, start at `(k, 0)` and step
first to `(k, -1)`. -/
private def cyclesAt (k n : ℕ) : Set ((latticeGraph 2).Walk ![(k : ℤ), 0] ![(k : ℤ), 0]) :=
  {c | c.IsCycle ∧ c.Surrounds ∧ c.length = n ∧ c.snd = ![(k : ℤ), -1]}

/-- A cycle starting at `(k, 0)` is determined by its first `n` vertices, a path of length `n - 1`
with a prescribed first step to `(k, -1)`; there are at most `3 ^ (n - 2)` of them. -/
private theorem encard_cyclesAt_le (k n : ℕ) : (cyclesAt k n).encard ≤ (3 ^ (n - 2) : ℕ) := by
  have h := latticeGraph_encard_setOfPred_isPath_length_getVert_one_le ![(k : ℤ), 0]
    ![(k : ℤ), -1] (n - 1)
  norm_num [Nat.sub_sub] at h
  refine le_trans (Set.encard_le_encard_of_injOn
    (f := fun c => (⟨c.penultimate, c.dropLast⟩ : Σ z, (latticeGraph 2).Walk ![(k : ℤ), 0] z))
    ?_ ?_) h
  · rintro c ⟨hc, -, rfl, hsnd⟩
    refine ⟨hc.isPath_dropLast, length_dropLast c, ?_⟩
    rw [← hsnd]
    exact snd_dropLast_eq_snd (by have := hc.three_le_length; omega)
  · rintro c₁ ⟨hc₁, -⟩ c₂ ⟨hc₂, -⟩ h
    have h' := congrArg (fun q : Σ z, (latticeGraph 2).Walk ![(k : ℤ), 0] z => q.2.support) h
    simp only at h'
    exact support_injective <| by
      rw [← support_dropLast_concat hc₁.not_nil, ← support_dropLast_concat hc₂.not_nil, h']

/-- A cycle that starts at `(k, 0)` and surrounds the origin has length at least `2k + 4`. -/
private theorem two_mul_add_four_le_of_mem_cyclesAt {k n : ℕ}
    {c : (latticeGraph 2).Walk ![(k : ℤ), 0] ![(k : ℤ), 0]} (hc : c ∈ cyclesAt k n) :
    2 * k + 4 ≤ n := by
  have h := hc.2.1.two_mul_add_four_le_length c.start_mem_support
  rw [hc.2.2.1] at h
  simp only [Matrix.cons_val_zero] at h
  exact_mod_cast h

/-- A cycle of the closed dual graph of `G` that surrounds the origin and uses the ray edge with
index `k` gives, after rotating it to start at `(k, 0)` and reversing it if needed, a cycle of
`cyclesAt k n` for some `n` that lies in the closed dual graph. -/
private theorem exists_mem_cyclesAt {G : SimpleGraph (Fin 2 → ℤ)} {u : Fin 2 → ℤ}
    {c : (closedDualGraph G).Walk u u} (hc : c.IsCycle) (hs : c.Surrounds) {k : ℕ}
    (he : s(![(k : ℤ), -1], ![(k : ℤ), 0]) ∈ c.edges) :
    ∃ d : (latticeGraph 2).Walk ![(k : ℤ), 0] ![(k : ℤ), 0], d ∈ cyclesAt k d.length ∧
      ∀ e ∈ d.edges, e ∈ (closedDualGraph G).edgeSet := by
  have hle := closedDualGraph_le_latticeGraph G
  -- As a walk of the lattice, the cycle passes through `(k, 0)`; rotate it to start there.
  rw [← edges_mapLe_eq_edges hle] at he
  have hx := (c.mapLe hle).snd_mem_support_of_mem_edges he
  have hr := (hc.mapLe hle).rotate hx
  have hrs := (surrounds_rotate hx).2 ((surrounds_mapLe hle).2 hs)
  have hre : ∀ e ∈ ((c.mapLe hle).rotate _ hx).edges, e ∈ (closedDualGraph G).edgeSet :=
    fun e he => by
      rw [((c.mapLe hle).rotate_edges _ hx).mem_iff, edges_mapLe_eq_edges] at he
      exact c.edges_subset_edgeSet he
  have hry : s(![(k : ℤ), 0], ![(k : ℤ), -1]) ∈ ((c.mapLe hle).rotate _ hx).edges := by
    rw [((c.mapLe hle).rotate_edges _ hx).mem_iff, Sym2.eq_swap]
    exact he
  -- The rotated cycle steps first or last to `(k, -1)`; reversing it if needed, it steps first.
  rcases hr.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hry with h | h
  · exact ⟨_, ⟨hr, hrs, rfl, h.symm⟩, hre⟩
  · refine ⟨_, ⟨hr.reverse, surrounds_reverse.2 hrs, rfl, by rw [snd_reverse, h]⟩, fun e he => ?_⟩
    rw [edges_reverse, List.mem_reverse] at he
    exact hre e he

/-- The event `closedDualCycleEvent m` is the union, over `k ≥ m` and `n ≥ 2k + 4`, of the events
that a cycle of `cyclesAt k n` lies in the closed dual graph. -/
private theorem closedDualCycleEvent_eq (m : ℕ) :
    closedDualCycleEvent m = ⋃ (i : ℕ) (j : ℕ), ⋃ c ∈ cyclesAt (m + i) (2 * (m + i) + 4 + j),
      {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet} := by
  ext G
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨u, c, hc, hs, k, hk, he⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨d, hd, hde⟩ := exists_mem_cyclesAt hc hs he
    have hn := two_mul_add_four_le_of_mem_cyclesAt hd
    exact ⟨i, d.length - (2 * (m + i) + 4), d, ⟨hd.1, hd.2.1, by omega, hd.2.2.2⟩, hde⟩
  · rintro ⟨i, j, c, ⟨hc, hs, -, hsnd⟩, hG⟩
    refine ⟨_, c.transfer _ hG, hc.transfer hG, (surrounds_transfer hG).2 hs, m + i,
      Nat.le_add_right m i, ?_⟩
    rw [edges_transfer, Sym2.eq_swap, ← hsnd]
    exact mk_start_snd_mem_edges hc.not_nil

/-- The event `closedDualCycleEvent m` is measurable. -/
theorem measurableSet_closedDualCycleEvent (m : ℕ) : MeasurableSet (closedDualCycleEvent m) := by
  rw [closedDualCycleEvent_eq]
  refine .iUnion fun i => .iUnion fun j => ?_
  have hfin := Set.finite_of_encard_le_coe (encard_cyclesAt_le (m + i) (2 * (m + i) + 4 + j))
  exact hfin.measurableSet_biUnion fun c _ =>
    c.measurableSet_setOf_forall_mem_edgeSet_closedDualGraph

/-- The probability that some cycle of `cyclesAt k n` lies in the closed dual graph is at most
`3 ^ (n - 2) (1 - p) ^ n`. -/
private theorem bondPercolation_biUnion_cyclesAt_le (p : I) (k n : ℕ) :
    bondPercolation 2 p (⋃ c ∈ cyclesAt k n,
        {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet}) ≤
      3 ^ (n - 2) * (toNNReal (σ p) : ℝ≥0∞) ^ n := by
  have hA := encard_cyclesAt_le k n
  have hfin := Set.finite_of_encard_le_coe hA
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hA
  calc _ = bondPercolation 2 p (⋃ c ∈ hfin.toFinset,
          {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet}) := by simp
    _ ≤ ∑ c ∈ hfin.toFinset,
          bondPercolation 2 p {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet} :=
        measure_biUnion_finset_le _ _
    _ = ∑ _c ∈ hfin.toFinset, (toNNReal (σ p) : ℝ≥0∞) ^ n := Finset.sum_congr rfl fun c hc => by
        obtain ⟨hcyc, -, hlen, -⟩ := hfin.mem_toFinset.1 hc
        rw [hcyc.bondPercolation_setOf_forall_mem_edgeSet_closedDualGraph, hlen]
    _ ≤ 3 ^ (n - 2) * (toNNReal (σ p) : ℝ≥0∞) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hA

/-- Peierls's contour bound in `ℝ≥0∞`: with `a = 1 - p`, the probability of
`closedDualCycleEvent m` is at most the double geometric series
`∑_{i, j} a² (3a) ^ (2m + 2 + 2i + j) = a² (3a) ^ (2m + 2) / ((1 - (3a)²) (1 - 3a))`. -/
private theorem bondPercolation_closedDualCycleEvent_le (p : I) (m : ℕ) :
    bondPercolation 2 p (closedDualCycleEvent m) ≤
      (toNNReal (σ p) : ℝ≥0∞) ^ 2 * (3 * (toNNReal (σ p) : ℝ≥0∞)) ^ (2 * m + 2) *
        (1 - (3 * (toNNReal (σ p) : ℝ≥0∞)) ^ 2)⁻¹ * (1 - 3 * (toNNReal (σ p) : ℝ≥0∞))⁻¹ := by
  set a : ℝ≥0∞ := (toNNReal (σ p) : ℝ≥0∞) with ha
  calc bondPercolation 2 p (closedDualCycleEvent m)
      ≤ ∑' (i : ℕ) (j : ℕ), bondPercolation 2 p (⋃ c ∈ cyclesAt (m + i) (2 * (m + i) + 4 + j),
          {G | ∀ e ∈ c.edges, e ∈ (closedDualGraph G).edgeSet}) := by
        rw [closedDualCycleEvent_eq]
        exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => measure_iUnion_le _)
    _ ≤ ∑' (i : ℕ) (j : ℕ), a ^ 2 * (3 * a) ^ (2 * m + 2) * (3 * a) ^ (2 * i) * (3 * a) ^ j :=
        tsum_le_tsum fun i => tsum_le_tsum fun j =>
          (bondPercolation_biUnion_cyclesAt_le p _ _).trans_eq <| by
            have hexp : 2 * (m + i) + 4 + j - 2 = 2 * m + 2 + 2 * i + j := by omega
            rw [← ha, hexp]
            ring
    _ = _ := by
        simp_rw [pow_mul (3 * a) 2, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Peierls's contour bound.** For `p > 2/3` and `q = 3 (1 - p)`, the probability that some
cycle of the closed dual graph surrounds the origin and uses a ray edge with index at least `m` is
at most `q ^ (2m + 4) / (9 (1 - q) (1 - q²))`. -/
theorem bondPercolation_real_closedDualCycleEvent_le {p : I} (hp : 2 / 3 < (p : ℝ)) (m : ℕ) :
    (bondPercolation 2 p).real (closedDualCycleEvent m) ≤
      (3 * (1 - p)) ^ (2 * m + 4) / (9 * (1 - 3 * (1 - p)) * (1 - (3 * (1 - p)) ^ 2)) := by
  have hmeas := bondPercolation_closedDualCycleEvent_le p m
  set a : ℝ≥0∞ := (toNNReal (σ p) : ℝ≥0∞) with ha
  have ha' : a.toReal = 1 - p := by simp [ha]
  have h3 : a ≠ ∞ := by simp [ha]
  have hr : 3 * a < 1 := by
    rw [← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h3)
      ENNReal.one_ne_top, ENNReal.toReal_mul, ha']
    norm_num
    linarith
  have hr2 : (3 * a) ^ 2 < 1 := pow_lt_one₀ zero_le hr two_ne_zero
  have hfin : a ^ 2 * (3 * a) ^ (2 * m + 2) * (1 - (3 * a) ^ 2)⁻¹ * (1 - 3 * a)⁻¹ ≠ ∞ := by
    have h1 : (1 - (3 * a) ^ 2)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr2).ne'
    have h2 : (1 - 3 * a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top h3)
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h3))) h1) h2
  rw [measureReal_def]
  refine (ENNReal.toReal_mono hfin hmeas).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_sub_of_le hr2.le ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hr.le ENNReal.one_ne_top, ha']
  field_simp
  ring

/-- For `p > 2/3`, the probability that some cycle of the closed dual graph surrounds the origin
and uses a ray edge with index at least `m` is less than `1` for some `m`. -/
theorem exists_bondPercolation_real_closedDualCycleEvent_lt_one {p : I}
    (hp : 2 / 3 < (p : ℝ)) : ∃ m, (bondPercolation 2 p).real (closedDualCycleEvent m) < 1 := by
  set q : ℝ := 3 * (1 - p)
  have hq0 : 0 ≤ q := by linarith [p.property.2]
  have hq : q < 1 := by linarith
  have hlim : Tendsto (fun m : ℕ => q ^ 4 / (9 * (1 - q) * (1 - q ^ 2)) * (q ^ 2) ^ m) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0 2)
      (pow_lt_one₀ hq0 hq two_ne_zero)).const_mul (q ^ 4 / (9 * (1 - q) * (1 - q ^ 2)))
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [← pow_mul] at hm
  refine ⟨m, (bondPercolation_real_closedDualCycleEvent_le hp m).trans_lt (lt_of_eq_of_lt ?_ hm)⟩
  simp only [q]
  ring

end TauCeti
