/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Combinatorics.SimpleGraph.Spectrum.SpectralMeasure
public import TauCeti.Probability.Distributions.KestenMcKay
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Combinatorics.SimpleGraph.MooreBound

/-!
# McKay's theorem on the eigenvalues of large regular graphs

Let `d ≥ 2`, and let `G_j` be `d`-regular graphs on nonempty finite vertex types with few short
cycles: for every `k`, the proportion of the vertices of `G_j` that lie on a cycle of length `k`
tends to `0`. Then the empirical spectral measures of the adjacency matrices of the `G_j` converge
weakly to the Kesten–McKay law `TauCeti.Probability.kestenMcKay d`, the measure whose moments count
the closed walks at the root of the `d`-regular tree. In particular this holds if the girth of `G_j`
tends to infinity.

The proof is by the method of moments. The `n`-th moment of the spectral measure of `G_j` is
`tr (A ^ n) / |V_j|`, the average over the vertices of the number of closed walks of length `n`. At
a vertex `v` such that the vertices within distance `n / 2` of `v` induce an acyclic graph, this
number is the one for the regular tree, and at every other vertex it is at most `d ^ n`. A vertex of
the second kind is within distance `n / 2` of a cycle of length at most `2 (n / 2) + 1`, so the
proportion of these vertices tends to `0`.

## Main results

* `TauCeti.tendsto_ncard_setOf_not_isAcyclic_induce_ball_div_card`: in graphs of bounded degree
  with few short cycles, for every `r`, the proportion of vertices `v` such that the vertices within
  distance `r` of `v` do not induce an acyclic graph tends to `0`.
* `TauCeti.tendsto_spectralMeasure_kestenMcKay`: McKay's theorem.
* `TauCeti.tendsto_integral_adjSpectralMeasure_kestenMcKay`: McKay's theorem for the integrals
  of a bounded continuous function against `SimpleGraph.adjSpectralMeasure`.
* `TauCeti.tendsto_spectralMeasure_kestenMcKay_of_tendsto_egirth`: the case of graphs whose
  girth tends to infinity.

## References

* B. D. McKay, *The expected eigenvalue distribution of a large regular graph*, Linear Algebra
  and its Applications 40 (1981), 203–216, Theorem 1.1.
* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43 (2006),
  439–561, Theorem 7.2.
-/

public section

open Filter Finset MeasureTheory SimpleGraph TauCeti.Probability
open scoped BoundedContinuousFunction Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ j, Fintype (V j)]
  {G : ∀ j, SimpleGraph (V j)} {d : ℕ}

/-- **Graphs with few short cycles are locally trees.** Let `G j` be finite graphs whose vertices
have at most `d` neighbours. If for every `k` the proportion of vertices on a cycle of length `k`
tends to `0`, then for every `r` the proportion of vertices `v` such that the vertices within
distance `r` of `v` do not induce an acyclic graph tends to `0`. -/
theorem tendsto_ncard_setOf_not_isAcyclic_induce_ball_div_card
    (hdeg : ∀ j v, ((G j).neighborSet v).encard ≤ d)
    (hcyc : ∀ k : ℕ, Tendsto (fun j ↦
      ({v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length = k}.ncard : ℝ) / Fintype.card (V j))
        l (𝓝 0)) (r : ℕ) :
    Tendsto (fun j ↦
      ({v | ¬((G j).induce ((G j).ball v (r + 1))).IsAcyclic}.ncard : ℝ) / Fintype.card (V j))
        l (𝓝 0) := by
  have hsum := (tendsto_finsetSum (range (2 * r + 2)) fun k _ ↦ hcyc k).mul_const
    (mooreBound d r : ℝ)
  rw [sum_const_zero, zero_mul] at hsum
  refine squeeze_zero (fun j ↦ by positivity) (fun j ↦ ?_) hsum
  rw [← sum_div, div_mul_eq_mul_div]
  gcongr
  have h := (G j).encard_setOf_not_isAcyclic_induce_ball_le (hdeg j) r
  simp only [← Set.Finite.cast_ncard_eq (Set.toFinite _)] at h
  -- Split the vertices on cycles of length at most `2r + 1` according to that length.
  have hsub : {v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length ≤ 2 * r + 1} ⊆
      ⋃ k ∈ range (2 * r + 2), {v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length = k} :=
    fun v ⟨c, hc, hlen⟩ ↦
      Set.mem_biUnion (mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le hlen))) ⟨c, hc, rfl⟩
  exact_mod_cast (Nat.cast_le.1 h).trans <| Nat.mul_le_mul_right _ <|
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (set_ncard_biUnion_le _ _)

variable [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableRel (G j).Adj]

/-- **McKay's theorem.** Let `d ≥ 2` and let `G j` be `d`-regular graphs on nonempty finite vertex
types such that, for every `k`, the proportion of vertices on a cycle of length `k` tends to `0`.
Then the empirical spectral measures of the adjacency matrices converge weakly to the Kesten–McKay
law of degree `d`. -/
theorem tendsto_spectralMeasure_kestenMcKay (hd : 2 ≤ d) (hreg : ∀ j, (G j).IsRegularOfDegree d)
    (hcyc : ∀ k : ℕ, Tendsto (fun j ↦
      ({v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length = k}.ncard : ℝ) / Fintype.card (V j))
        l (𝓝 0)) :
    Tendsto (fun j ↦ ((G j).adjMatrix ℝ).spectralMeasure ((G j).isHermitian_adjMatrix ℝ)) l
      (𝓝 ⟨kestenMcKay d, isProbabilityMeasure_kestenMcKay hd⟩) := by
  refine tendsto_spectralMeasure_of_tendsto_normalized_trace_pow isCompact_Icc
    (kestenMcKay_compl_Icc d) fun n ↦ ?_
  rw [ProbabilityMeasure.coe_mk, integral_pow_kestenMcKay hd, RCLike.ofReal_real_eq_id, id]
  have hbad := (tendsto_ncard_setOf_not_isAcyclic_induce_ball_div_card
    (fun j v ↦ by simpa using (hreg j v).le) hcyc (n / 2)).mul_const ((d : ℝ) ^ n)
  have hup := hbad.const_add (treeWalkCount d n 0 : ℝ)
  rw [zero_mul, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun j ↦ ?_) fun j ↦ ?_
  · rw [le_inv_mul_iff₀ (by positivity)]
    exact (G j).card_mul_treeWalkCount_le_trace_adjMatrix_pow (fun v ↦ (hreg j v).ge) n
  · rw [inv_mul_le_iff₀ (by positivity)]
    refine ((hreg j).trace_adjMatrix_pow_le n).trans_eq ?_
    field_simp

/-- **McKay's theorem**, for test functions. Let `d ≥ 2` and let `G j` be `d`-regular graphs on
nonempty finite vertex types such that, for every `k`, the proportion of vertices on a cycle of
length `k` tends to `0`. Then the average of a bounded continuous function over the adjacency
eigenvalues of `G j`, counted with multiplicity, tends to its integral against the Kesten–McKay law
of degree `d`. -/
theorem tendsto_integral_adjSpectralMeasure_kestenMcKay (hd : 2 ≤ d)
    (hreg : ∀ j, (G j).IsRegularOfDegree d)
    (hcyc : ∀ k : ℕ, Tendsto (fun j ↦
      ({v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length = k}.ncard : ℝ) / Fintype.card (V j))
        l (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun j ↦ ∫ x, f x ∂(G j).adjSpectralMeasure) l (𝓝 (∫ x, f x ∂kestenMcKay d)) := by
  simp only [adjSpectralMeasure_eq_spectralMeasure]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_spectralMeasure_kestenMcKay hd hreg hcyc) f

/-- Let `d ≥ 2` and let `G j` be `d`-regular graphs on nonempty finite vertex types whose girth
tends to infinity. Then the empirical spectral measures of the adjacency matrices converge weakly to
the Kesten–McKay law of degree `d`. -/
theorem tendsto_spectralMeasure_kestenMcKay_of_tendsto_egirth (hd : 2 ≤ d)
    (hreg : ∀ j, (G j).IsRegularOfDegree d) (hg : Tendsto (fun j ↦ (G j).egirth) l (𝓝 ⊤)) :
    Tendsto (fun j ↦ ((G j).adjMatrix ℝ).spectralMeasure ((G j).isHermitian_adjMatrix ℝ)) l
      (𝓝 ⟨kestenMcKay d, isProbabilityMeasure_kestenMcKay hd⟩) := by
  refine tendsto_spectralMeasure_kestenMcKay hd hreg fun k ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [hg.eventually (lt_mem_nhds (ENat.natCast_lt_top k))] with j hj
  have hempty : {v | ∃ c : (G j).Walk v v, c.IsCycle ∧ c.length = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v ⟨c, hc, hk⟩ ↦
      (hc.egirth_le_length.trans_lt (hk ▸ hj)).false
  rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]

end TauCeti
