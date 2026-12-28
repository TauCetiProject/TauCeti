/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.MaxFlowMinCut
public import TauCeti.Data.List.CommonPrefix
public import TauCeti.Probability.Percolation.Tree.Basic

import TauCeti.Combinatorics.Tree.SecondMoment
import TauCeti.Data.List.Prefix.Finset
import TauCeti.Probability.Moments.PaleyZygmund

/-!
# The weighted second moment for percolation on a tree

Let `T` be a locally finite plane tree and `θ` a flow of strength `s` on `T` with
`θ(x) ≤ t⁻¹ ^ |x|` at every non-root vertex. If `t p > 1`, then in Bernoulli(`p`) bond percolation
the open cluster of the root is infinite with probability at least
`s (t p - 1) / (s (t p - 1) + 1)`, which is positive as soon as `s` is.

The bound comes from the second moment of the number of vertices of depth `n` in the open cluster,
weighted by `θ`. Two vertices `x`, `y` have `|x| + |y| - |x ∧ y|` non-root prefixes together, where
`|x ∧ y|` is the length of their longest common prefix, so both lie in the open cluster with
probability `p ^ (|x| + |y| - |x ∧ y|)`. The flow condition bounds the resulting pair sum uniformly
in `n`, and the Paley–Zygmund inequality turns this into a lower bound for the probability of
reaching depth `n`.

## Main statements

* `TauCeti.LocallyFiniteTree.percolationLaw_real_setOf_mem_rootCluster_and_mem`: the probability
  that two given vertices both lie in the open cluster of the root.
* `TauCeti.LocallyFiniteTree.IsFlow.le_percolationLaw_real_reachLevel`: the lower bound for the
  probability of reaching depth `n`, uniform in `n`.
* `TauCeti.LocallyFiniteTree.IsFlow.le_percolationProb`: the lower bound for the percolation
  probability.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.11 and (5.11).
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {x y : List ℕ}

/-- Two vertices `x` and `y` are both joined to the root by open paths with probability
`p ^ (|x| + |y| - |x ∧ y|)`, where `|x ∧ y|` is the length of their longest common prefix. -/
theorem percolationLaw_setOf_mem_rootCluster_and_mem (p : I) (hx : T.IsVertex x)
    (hy : T.IsVertex y) :
    T.percolationLaw p {ω | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      (toNNReal p : ℝ≥0∞) ^ (x.length + y.length - x.commonPrefixLength y) := by
  set F := (Icc 1 x.length).image x.take ∪ (Icc 1 y.length).image y.take
  have hset : {ω : Set (List ℕ) | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      {ω | (F : Set (List ℕ)) ⊆ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_rootCluster, hx, hy, true_and, Set.subset_def, mem_coe, F,
      mem_union, List.mem_image_take_Icc_one_length, or_imp, forall_and, and_imp]
  have hsub : (F : Set (List ℕ)) ⊆ {z | T.IsVertex z ∧ z ≠ []} := fun z hz ↦ by
    rcases mem_union.1 (mem_coe.1 hz) with hz | hz <;>
      have hz := List.mem_image_take_Icc_one_length.1 hz
    · exact ⟨hx.of_prefix hz.1, hz.2⟩
    · exact ⟨hy.of_prefix hz.1, hz.2⟩
  rw [hset, percolationLaw_def, setBernoulli_setOf_subset p hsub, card_union,
    List.card_image_take_inter_image_take, List.card_image_take_Icc_one_length,
    List.card_image_take_Icc_one_length]

/-- Two vertices `x` and `y` are both joined to the root by open paths with probability
`p ^ (|x| + |y| - |x ∧ y|)`, where `|x ∧ y|` is the length of their longest common prefix. -/
theorem percolationLaw_real_setOf_mem_rootCluster_and_mem (p : I) (hx : T.IsVertex x)
    (hy : T.IsVertex y) :
    (T.percolationLaw p).real {ω | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      (p : ℝ) ^ (x.length + y.length - x.commonPrefixLength y) := by
  rw [measureReal_def, percolationLaw_setOf_mem_rootCluster_and_mem p hx hy]
  simp

variable {θ : List ℕ → ℝ≥0}

/-- The flow `θ` through the vertices of depth `n` in the open cluster of the root. -/
private noncomputable def clusterFlow (T : LocallyFiniteTree) (θ : List ℕ → ℝ≥0) (n : ℕ)
    (ω : Set (List ℕ)) : ℝ :=
  ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
    {ω | y ∈ T.rootCluster ω}.indicator (fun _ ↦ (θ y : ℝ)) ω

private theorem memLp_clusterFlow (p : I) (n : ℕ) :
    MemLp (T.clusterFlow θ n) 2 (T.percolationLaw p) :=
  memLp_finsetSum _ fun y _ ↦
    (memLp_const (θ y : ℝ)).indicator (measurableSet_setOf_mem_rootCluster y).nullMeasurableSet

/-- The mean flow through the open cluster at depth `n` is `p ^ n` times the strength. -/
private theorem IsFlow.integral_clusterFlow (hθ : T.IsFlow θ) (p : I) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, T.clusterFlow θ n ω ∂T.percolationLaw p = (p : ℝ) ^ n * T.strength θ := by
  simp only [clusterFlow]
  rw [integral_finsetSum _ fun y _ ↦
      (integrable_const _).indicator (measurableSet_setOf_mem_rootCluster y),
    ← hθ.sum_setOf_isVertex_length_eq_strength hn, NNReal.coe_sum, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hyT, rfl⟩ := (Set.Finite.mem_toFinset _).1 hy
  rw [integral_indicator_const _ (measurableSet_setOf_mem_rootCluster y), smul_eq_mul,
    percolationLaw_real_setOf_mem_rootCluster p hyT]

/-- The second moment of the flow through the open cluster at depth `n`, as a pair sum. -/
private theorem integral_clusterFlow_sq {p : I} (hp : (p : ℝ) ≠ 0) (n : ℕ) :
    ∫ ω, T.clusterFlow θ n ω ^ 2 ∂T.percolationLaw p =
      ((p : ℝ) ^ n) ^ 2 * ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          (θ y : ℝ) * θ y' * (p : ℝ)⁻¹ ^ y.commonPrefixLength y' := by
  have hm (y y' : List ℕ) :
      MeasurableSet {ω | y ∈ T.rootCluster ω ∧ y' ∈ T.rootCluster ω} :=
    (measurableSet_setOf_mem_rootCluster y).inter (measurableSet_setOf_mem_rootCluster y')
  have hprod (ω : Set (List ℕ)) : T.clusterFlow θ n ω ^ 2 =
      ∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
        ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
          {ω | y ∈ T.rootCluster ω ∧ y' ∈ T.rootCluster ω}.indicator
            (fun _ ↦ (θ y : ℝ) * θ y') ω := by
    rw [clusterFlow, sq, sum_mul_sum]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ ?_
    exact (Set.inter_indicator_mul _ _ ω).symm
  simp only [hprod]
  rw [integral_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun y' _ ↦
    (integrable_const _).indicator (hm y y'), mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [integral_finsetSum _ fun y' _ ↦ (integrable_const _).indicator (hm y y'), mul_sum]
  refine sum_congr rfl fun y' hy' ↦ ?_
  obtain ⟨hy, hyn⟩ := (Set.Finite.mem_toFinset _).1 hy
  obtain ⟨hy', hyn'⟩ := (Set.Finite.mem_toFinset _).1 hy'
  have hle : y.commonPrefixLength y' ≤ n + n :=
    (y.commonPrefixLength_le_length_left y').trans (by omega)
  rw [integral_indicator_const _ (hm y y'), smul_eq_mul,
    percolationLaw_real_setOf_mem_rootCluster_and_mem p hy hy', hyn, hyn', pow_sub₀ _ hp hle,
    inv_pow]
  ring

/-- **The weighted second moment at depth `n`** (Lyons–Peres, Proposition 5.11). Let `θ` be a flow
of strength `s` with `θ x ≤ (t ^ |x|)⁻¹` at every non-root vertex `x`, and let `t p > 1`. Then in
Bernoulli(`p`) percolation the open cluster of the root reaches depth `n` with probability at least
`s (t p - 1) / (s (t p - 1) + 1)`, whatever `n` is. -/
theorem IsFlow.le_percolationLaw_real_reachLevel (hθ : T.IsFlow θ) {p : I} {t : ℝ}
    (ht : 1 < t * p) (hcap : ∀ x, T.IsVertex x → x ≠ [] → (θ x : ℝ) ≤ (t ^ x.length)⁻¹) (n : ℕ) :
    (T.strength θ : ℝ) * (t * p - 1) / (T.strength θ * (t * p - 1) + 1) ≤
      (T.percolationLaw p).real (T.reachLevel n) := by
  set s := (T.strength θ : ℝ)
  have hs : 0 ≤ s := NNReal.coe_nonneg _
  have hr : 0 < t * p - 1 := sub_pos.2 ht
  have hden : 0 < s * (t * p - 1) + 1 := by positivity
  rw [div_le_iff₀ hden]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases hs.eq_or_lt with hs0 | hs0
  · rw [← hs0]
    simp [measureReal_nonneg]
  have hp0 : (p : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    exact absurd ht (by norm_num)
  have hp : 0 < (p : ℝ) := (unitInterval.nonneg p).lt_of_ne' hp0
  have hpt : (p : ℝ)⁻¹ < t := (inv_lt_iff_one_lt_mul₀ hp).2 ht
  -- positivity of the flow through the open cluster forces it to reach depth `n`
  have hsub : {ω | 0 < T.clusterFlow θ n ω} ⊆ T.reachLevel n := by
    intro ω hω
    obtain ⟨y, hy, hpos⟩ := exists_ne_zero_of_sum_ne_zero (Set.mem_ofPred_eq.mp hω).ne'
    have hyω : ω ∈ {ω | y ∈ T.rootCluster ω} := Set.mem_of_indicator_ne_zero hpos
    exact mem_reachLevel.2 ⟨y, hyω, ((Set.Finite.mem_toFinset _).1 hy).2⟩
  -- the Paley–Zygmund inequality at level `0`, with the moments of the flow put in
  have hmoment := one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt
    (μ := T.percolationLaw p) (Z := T.clusterFlow θ n) (θ := 0)
    (.of_forall fun ω ↦ sum_nonneg fun y _ ↦ Set.indicator_nonneg (fun _ _ ↦ (θ y).coe_nonneg) ω)
    (memLp_clusterFlow p n) prob_le_one le_rfl zero_le_one
  simp only [zero_mul, hθ.integral_clusterFlow p hn, integral_clusterFlow_sq hp0] at hmoment
  have hpz : s ^ 2 ≤ (∑ y ∈ (T.finite_setOf_isVertex_length n).toFinset,
      ∑ y' ∈ (T.finite_setOf_isVertex_length n).toFinset,
        (θ y : ℝ) * θ y' * (p : ℝ)⁻¹ ^ y.commonPrefixLength y') *
      (T.percolationLaw p).real {ω | 0 < T.clusterFlow θ n ω} := by
    refine le_of_mul_le_mul_left ?_ (show 0 < ((p : ℝ) ^ n) ^ 2 by positivity)
    linear_combination hmoment
  have hpair := hθ.sum_sum_pow_commonPrefixLength_le_of_lt (inv_nonneg.2 hp.le) hpt hcap hn
  have hq : (p : ℝ)⁻¹ / (t - (p : ℝ)⁻¹) = (t * p - 1)⁻¹ := by
    have := sub_ne_zero.2 hpt.ne'
    field_simp
  rw [hq] at hpair
  have hmain : s ^ 2 ≤ (s ^ 2 + s * (t * p - 1)⁻¹) * (T.percolationLaw p).real (T.reachLevel n) :=
    hpz.trans (mul_le_mul hpair (measureReal_mono hsub) measureReal_nonneg (by positivity))
  refine le_of_mul_le_mul_left ?_ (div_pos hs0 hr)
  calc s / (t * p - 1) * (s * (t * p - 1)) = s ^ 2 := by field_simp
    _ ≤ _ := hmain
    _ = _ := by field_simp

/-- **The weighted second moment** (Lyons–Peres, Proposition 5.11 and (5.11)). Let `θ` be a flow of
strength `s` with `θ x ≤ (t ^ |x|)⁻¹` at every non-root vertex `x`, and let `t p > 1`. Then
`θ_T(p) ≥ s (t p - 1) / (s (t p - 1) + 1)`. -/
theorem IsFlow.le_percolationProb (hθ : T.IsFlow θ) {p : I} {t : ℝ} (ht : 1 < t * p)
    (hcap : ∀ x, T.IsVertex x → x ≠ [] → (θ x : ℝ) ≤ (t ^ x.length)⁻¹) :
    (T.strength θ : ℝ) * (t * p - 1) / (T.strength θ * (t * p - 1) + 1) ≤
      T.percolationProb p :=
  ge_of_tendsto' (T.tendsto_percolationLaw_real_reachLevel p)
    (hθ.le_percolationLaw_real_reachLevel ht hcap)

end TauCeti.LocallyFiniteTree
