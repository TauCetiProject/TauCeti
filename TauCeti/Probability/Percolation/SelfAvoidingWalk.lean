/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Walk.PathCount
public import TauCeti.Probability.Percolation.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.MooreBound

/-!
# Self-avoiding walks and the lower bound on the critical probability

A self-avoiding walk is a walk that visits no vertex twice, Mathlib's `SimpleGraph.Walk.IsPath`.
Every point of `ℤ^d` has `2d` neighbours, so at most `2d (2d - 1) ^ (n - 1)` self-avoiding walks
of length `n ≥ 1` start at a point `x` of `ℤ^d`, and at most `(2d - 1) ^ (n - 1)` of them have a
prescribed second vertex. The subtraction `2d - 1` in these counts is the truncated subtraction of
`ℕ`, which matters only for `d = 0`.

If the open cluster of the origin is infinite, then some self-avoiding walk of length `n + 1` from
the origin has all its `n + 1` distinct edges open. These edges are all open with probability
`p ^ (n + 1)`, so `θ(p) ≤ 2d (2d - 1) ^ n p ^ (n + 1)` for every `n`. When `(2d - 1) p < 1` the
bound tends to `0`, so `θ(p) = 0`, and therefore `1 / (2d - 1) ≤ p_c(d)`, the difference `2d - 1`
being taken in `ℝ`. For `d = 0` the left side is `-1`.

## Main results

* `TauCeti.latticeGraph_encard_setOf_isPath_length_le`: for `n ≠ 0` at most
  `2d (2d - 1) ^ (n - 1)` self-avoiding walks of length `n` start at `x`;
* `TauCeti.latticeGraph_encard_setOf_isPath_length_getVert_one_le`: at most `(2d - 1) ^ (n - 1)`
  of the self-avoiding walks of length `n` from `x` have second vertex `y`;
* `TauCeti.percolationProb_le_mul_pow`: `θ(p) ≤ 2d (2d - 1) ^ n p ^ (n + 1)` for every `n`;
* `TauCeti.percolationProb_eq_zero_of_mul_lt_one`: `θ(p) = 0` when `(2d - 1) p < 1`;
* `TauCeti.one_div_le_criticalProb`: `1 / (2d - 1) ≤ p_c(d)`;
* `TauCeti.criticalProb_one`: `p_c(1) = 1`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, inequality
  (3.5), p. 41, the proof of Theorem 3.2, p. 41, and Theorem 3.12, p. 44.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Theorem 1.1, p. 2.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph Filter Topology
open scoped Finset

namespace TauCeti

variable {d : ℕ}

/-- For `n ≠ 0`, at most `2d (2d - 1) ^ (n - 1)` self-avoiding walks of length `n` in `ℤ^d`
start at `x`. In particular there are finitely many. -/
theorem latticeGraph_encard_setOf_isPath_length_le (x : Fin d → ℤ) {n : ℕ} (hn : n ≠ 0) :
    {q : Σ y, (latticeGraph d).Walk x y | q.2.IsPath ∧ q.2.length = n}.encard ≤
      (2 * d * (2 * d - 1) ^ (n - 1) : ℕ) :=
  encard_setOf_isPath_length_le (fun _ => by simp) x hn

/-- At most `(2d - 1) ^ (n - 1)` self-avoiding walks of length `n` in `ℤ^d` start at `x` and have
second vertex `y`. -/
theorem latticeGraph_encard_setOf_isPath_length_getVert_one_le (x y : Fin d → ℤ) (n : ℕ) :
    {q : Σ z, (latticeGraph d).Walk x z | q.2.IsPath ∧ q.2.length = n ∧ q.2.getVert 1 = y}.encard ≤
      ((2 * d - 1) ^ (n - 1) : ℕ) :=
  encard_setOf_isPath_length_getVert_one_le (fun _ => by simp) x y n

/-- In a subgraph of `ℤ^d`, every ball of finite radius is finite. -/
private theorem finite_ball_of_le_latticeGraph {G : SimpleGraph (Fin d → ℤ)}
    (hle : G ≤ latticeGraph d) (x : Fin d → ℤ) (n : ℕ) : (G.ball x n).Finite :=
  (Set.finite_of_encard_le_coe
    (encard_ball_le_mooreBound (k := 2 * d) (fun _ => by simp) x n)).subset
    fun _ hv => ((edist_anti hle).trans_lt hv).trans_le le_self_add

/-- If the open cluster of the origin is infinite, then some self-avoiding walk of length `n` from
the origin in `ℤ^d` has all its edges open. -/
private theorem setOf_infinite_inter_subset (n : ℕ) :
    {G : SimpleGraph (Fin d → ℤ) | (G.connectedComponentMk 0).supp.Infinite} ∩
        {G | G ≤ latticeGraph d} ⊆
      ⋃ q ∈ {q : Σ y, (latticeGraph d).Walk 0 y | q.2.IsPath ∧ q.2.length = n},
        {G : SimpleGraph (Fin d → ℤ) | {e | e ∈ q.2.edges} ⊆ G.edgeSet} := by
  rintro G ⟨hG, hle⟩
  obtain ⟨⟨y, q⟩, hq, hlen⟩ :=
    exists_isPath_length_eq_of_infinite_supp (finite_ball_of_le_latticeGraph hle 0 n) hG
  refine Set.mem_biUnion (x := ⟨y, q.mapLe hle⟩) ⟨hq.mapLe hle, by simpa using hlen⟩ ?_
  intro e he
  rw [Set.mem_ofPred_eq, Walk.edges_mapLe_eq_edges] at he
  exact q.edges_subset_edgeSet he

/-- The percolation probability is at most `2d (2d - 1) ^ n p ^ (n + 1)` for every `n`, with the
truncated subtraction of `ℕ` in `2d - 1`: an infinite open cluster of the origin contains a
self-avoiding walk of length `n + 1` with all its edges open. -/
theorem percolationProb_le_mul_pow (d n : ℕ) (p : I) :
    percolationProb d p ≤ (2 * d * (2 * d - 1) ^ n : ℕ) * (p : ℝ) ^ (n + 1) := by
  have hA : _ ≤ ((2 * d * (2 * d - 1) ^ n : ℕ) : ℕ∞) :=
    latticeGraph_encard_setOf_isPath_length_le (d := d) (n := n + 1) 0 n.succ_ne_zero
  have hfin := Set.finite_of_encard_le_coe hA
  have hnull : bondPercolation d p {G | G ≤ latticeGraph d}ᶜ = 0 := by
    simpa [Set.compl_ofPred] using ae_iff.1 (bondPercolation_ae_le (d := d) p)
  calc percolationProb d p
      = (bondPercolation d p).real ({G | (G.connectedComponentMk 0).supp.Infinite} ∩
          {G | G ≤ latticeGraph d}) := by
        rw [percolationProb_def, measureReal_def, measureReal_def, measure_inter_conull hnull]
    _ ≤ (bondPercolation d p).real (⋃ q ∈ hfin.toFinset,
          {G : SimpleGraph (Fin d → ℤ) | (q.2.edges.toFinset : Set _) ⊆ G.edgeSet}) :=
        measureReal_mono ((setOf_infinite_inter_subset (n + 1)).trans <| by simp)
          (measure_ne_top _ _)
    _ ≤ ∑ q ∈ hfin.toFinset, (bondPercolation d p).real
          {G : SimpleGraph (Fin d → ℤ) | (q.2.edges.toFinset : Set _) ⊆ G.edgeSet} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _q ∈ hfin.toFinset, (p : ℝ) ^ (n + 1) := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hq, hlen⟩ := hfin.mem_toFinset.1 hq
        rw [bondPercolation_real_setOf_subset_edgeSet p fun e he =>
            q.2.edges_subset_edgeSet (by simpa using he),
          List.card_toFinset, hq.edges_nodup.dedup, Walk.length_edges, hlen]
    _ ≤ (2 * d * (2 * d - 1) ^ n : ℕ) * (p : ℝ) ^ (n + 1) := by
        rw [hfin.encard_eq_coe_toFinset_card] at hA
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (pow_nonneg p.property.1 _)

/-- For `d ≥ 1`, the real number `2d - 1` is at least `1`. -/
private theorem one_le_two_mul_sub_one (hd : 0 < d) : (1 : ℝ) ≤ 2 * d - 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- **No percolation for small `p`.** If `(2d - 1) p < 1`, then `θ(p) = 0`. -/
theorem percolationProb_eq_zero_of_mul_lt_one {p : I} (h : (2 * (d : ℝ) - 1) * p < 1) :
    percolationProb d p = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact percolationProb_zero_left p
  have hd' := one_le_two_mul_sub_one hd
  have hlim : Tendsto (fun n : ℕ => (2 * d * p : ℝ) * ((2 * d - 1 : ℝ) * p) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (by linarith) p.property.1) h).const_mul (2 * d * p : ℝ)
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (percolationProb_nonneg d p)
  refine (percolationProb_le_mul_pow d n p).trans_eq ?_
  push_cast [Nat.cast_sub (show 1 ≤ 2 * d by omega)]
  rw [mul_pow]
  ring

/-- **The lower bound on the critical probability.** `1 / (2d - 1) ≤ p_c(d)`, the difference
being taken in `ℝ`; for `d = 0` the left side is `-1`. -/
theorem one_div_le_criticalProb (d : ℕ) : 1 / (2 * (d : ℝ) - 1) ≤ criticalProb d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  have hd' := one_le_two_mul_sub_one hd
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.le.trans (criticalProb_nonneg d)
  have hc1 : c ≤ 1 := hc.le.trans (div_le_one_of_le₀ hd' (by linarith))
  refine le_criticalProb (p := ⟨c, hc0, hc1⟩) (percolationProb_eq_zero_of_mul_lt_one ?_)
  rw [mul_comm]
  exact (lt_div_iff₀ (by linarith)).1 hc

/-- On `ℤ`, the critical probability is `1`. -/
@[simp]
theorem criticalProb_one : criticalProb 1 = 1 := by
  have h := one_div_le_criticalProb 1
  norm_num at h
  exact (criticalProb_le_one 1).antisymm h

end TauCeti
