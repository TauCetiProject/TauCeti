/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.SimpleGraph.OrderProperty
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.PopulationSampling.Equipartition

/-!
# Splitting a good set into equal good blocks

Let `G` be a graph without the `k`-order property. A large `η`-good set `P` of vertices whose size
is divisible by `r` has an equipartition into `r` blocks, each `(η + γ)`-good, for every `γ > 0`.
How large `P` has to be depends only on `k`, `r` and `γ`.

A block `B` can fail to be `(η + γ)`-good only when, for some vertex `b`, it contains too many of
the fewer than `η #P` vertices of `P` that disagree with the vote of `b` on `P`. This exceptional
set depends only on the neighbourhood trace of `b` on `P` and on the vote chosen for that trace, so
there are at most as many exceptional sets as traces, hence at most `∑ i < k, (#P).choose i` by the
Sauer–Shelah lemma (`SimpleGraph.card_neighborTraces_le`). This number is polynomial in `#P`, while
a random block contains too many elements of a given exceptional set with exponentially small
probability.

Malliaris and Shelah's Claim 5.13(3) splits an `ε`-excellent set into `ε'`-excellent blocks for
every `ε' > ε`. This is false even for one block, since an `ε`-excellent set need not be
`ε'`-excellent.
The lemma here splits goodness instead, and reaches excellence through the bridge
`SimpleGraph.IsGood.isExcellent`: if `η < δ (1 - 2 δ)`, a large `η`-good set splits into
`δ`-excellent blocks.

## Main results

* `SimpleGraph.IsGood.exists_isEquipartition_isGood`: the splitting lemma with an explicit condition
  on the size of `P`.
* `SimpleGraph.exists_isEquipartition_isGood`: the splitting lemma for all sufficiently large `P`.
* `SimpleGraph.exists_isEquipartition_isExcellent_of_isGood`: splitting a good set into excellent
  blocks.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, Claim 5.13.
* C. Freer, `cameronfreer/regularity-lemmata`, whose theorem
  `RegularityLemmata.exists_equiv_forall_blocks_window` is a related statement: one partition into
  equal blocks that controls every set of a finite family.
-/

public section

open Filter Finset

namespace SimpleGraph

universe u

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The exceptional sets of a good set `P`: at most one for each neighbourhood trace on `P`, each
with fewer than `η #P` elements, and such that every vertex `b` has a vote whose disagreement set on
`P` is one of them. -/
private theorem IsGood.exists_disagree_mem {η : ℝ} {P : Finset V} (hP : G.IsGood η P) :
    ∃ 𝓔 : Finset (Finset V), #𝓔 ≤ #(G.neighborTraces P) ∧
      (∀ E ∈ 𝓔, E ⊆ P ∧ (#E : ℝ) < η * #P) ∧ ∀ b, ∃ v, G.disagree P b v ∈ 𝓔 := by
  classical
  -- the disagreement set of `b` depends only on the trace of `b`
  have hE (b : V) (v : Bool) : G.disagree P b v =
      P.filter fun a ↦ decide (a ∈ P.filter (G.Adj b ·)) ≠ v := by
    ext a
    by_cases ha : a ∈ P <;> simp [ha, G.adj_comm a b]
  have hvote : ∀ T ∈ G.neighborTraces P,
      ∃ v : Bool, (#(P.filter fun a ↦ decide (a ∈ T) ≠ v) : ℝ) < η * #P := by
    intro T hT
    obtain ⟨b, hb⟩ := mem_neighborTraces.1 hT
    obtain rfl : T = P.filter (G.Adj b ·) := by ext a; simp [hb]
    obtain ⟨v, hv⟩ := isGood_iff.1 hP b
    exact ⟨v, hE b v ▸ hv⟩
  choose! v hv using hvote
  refine ⟨(G.neighborTraces P).image fun T ↦ P.filter fun a ↦ decide (a ∈ T) ≠ v T, card_image_le,
    ?_, fun b ↦ ⟨v (P.filter (G.Adj b ·)), ?_⟩⟩
  · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun T hT ↦ ⟨filter_subset _ _, hv T hT⟩
  · rw [hE]
    exact mem_image_of_mem _ (filter_adj_mem_neighborTraces P b)

/-- **The splitting lemma, with an explicit condition.** Let `G` have no `k`-order property, let `P`
be an `η`-good set of `n` vertices, `r ∣ n` and `γ ≥ 0`. If
`r (∑ i < k, n.choose i) (n + 1) exp (-2 γ² n / r²) < 1`, then `P` has an equipartition into `r`
blocks of `n / r` vertices, each `(η + γ)`-good. -/
theorem IsGood.exists_isEquipartition_isGood [DecidableEq V] {k r : ℕ} {η γ : ℝ} {P : Finset V}
    (hP : G.IsGood η P) (hG : ¬ G.HasOrderProperty k) (hr : r ∣ #P) (hγ : 0 ≤ γ)
    (hlt : r * (∑ i ∈ range k, (#P).choose i : ℕ) *
      ((#P + 1) * Real.exp (-2 * γ ^ 2 * #P / r ^ 2)) < 1) :
    ∃ Q : Finpartition P, Q.IsEquipartition ∧ #Q.parts = r ∧
      ∀ B ∈ Q.parts, #B = #P / r ∧ G.IsGood (η + γ) B := by
  obtain ⟨𝓔, h𝓔card, h𝓔, hmem⟩ := hP.exists_disagree_mem
  obtain ⟨Q, hQ⟩ := TauCeti.exists_finpartition_forall_card_inter_lt (𝓔 := 𝓔) hr hγ
    (fun E hE ↦ by rw [inter_eq_right.2 (h𝓔 E hE).1]; exact (h𝓔 E hE).2.le)
    (hlt.trans_le' (by gcongr; exact h𝓔card.trans (card_neighborTraces_le hG P)))
  refine ⟨Q, Set.equitableOn_iff_exists_eq_eq_add_one.2 ⟨#P / r, fun B hB ↦ .inl (hQ B hB).1⟩, ?_,
    fun B hB ↦ ⟨(hQ B hB).1, isGood_iff.2 fun b ↦ ?_⟩⟩
  · rw [Finpartition.card_parts_eq_card_div fun B hB ↦ (hQ B hB).1]
    rcases eq_or_ne #P 0 with h0 | h0
    · -- the condition on the size excludes the empty set unless `r = 0`
      obtain rfl : P = ∅ := card_eq_zero.1 h0
      have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ hG (h ▸ hasOrderProperty_zero G)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hr1 : (r : ℝ) < 1 := by simpa [sum_range_succ'] using hlt
      have hr0 : r = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hr1)
      simp [hr0]
    · exact Nat.div_div_self hr h0
  · obtain ⟨v, hv⟩ := hmem b
    refine ⟨v, (hQ B hB).2 _ hv |>.trans_le' ?_⟩
    gcongr
    intro a ha
    exact mem_inter.2 ⟨disagree_subset B b v ha, disagree_mono (Q.le hB) b v ha⟩

/-- The size condition of the splitting lemma holds for all large `n`. -/
private theorem eventually_mul_sum_choose_mul_exp_lt_one (k r : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, r * (∑ i ∈ range k, n.choose i : ℕ) *
      ((n + 1) * Real.exp (-2 * γ ^ 2 * n / r ^ 2)) < 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  set x : ℝ := Real.exp (-2 * γ ^ 2 / r ^ 2)
  have hx : x < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hγ])
    (by positivity))
  have hexp (n : ℕ) : Real.exp (-2 * γ ^ 2 * n / r ^ 2) = x ^ n := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hlim : Tendsto (fun n : ℕ ↦ r * ∑ i ∈ range k, ((n : ℝ) ^ (i + 1) * x ^ n + n ^ i * x ^ n))
      atTop (nhds 0) := by
    have h (j : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one j (Real.exp_nonneg _) hx
    simpa only [add_zero, sum_const_zero, mul_zero] using
      (tendsto_finsetSum (range k) fun i _ ↦ (h (i + 1)).add (h i)).const_mul (r : ℝ)
  filter_upwards [hlim.eventually_lt_const one_pos] with n hn
  refine hn.trans_le' ?_
  rw [hexp, mul_assoc]
  gcongr
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  calc (n.choose i : ℝ) * ((n + 1) * x ^ n) ≤ (n : ℝ) ^ i * ((n + 1) * x ^ n) := by
        gcongr
        exact_mod_cast Nat.choose_le_pow n i
    _ = _ := by ring

/-- **The splitting lemma.** For all `k` and `r` and every `γ > 0`, there is `N` such that for every
`η`, in every graph without the `k`-order property, every `η`-good set `P` of at least `N` vertices
with `r ∣ #P` has an equipartition into `r` blocks of `#P / r` vertices, each `(η + γ)`-good.

This replaces Claim 5.13(3) of Malliaris and Shelah, which states the analogue for excellent sets
and is false. -/
theorem exists_isEquipartition_isGood (k r : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ {η : ℝ} (P : Finset V), G.IsGood η P → N ≤ #P → r ∣ #P →
        ∃ Q : Finpartition P, Q.IsEquipartition ∧ #Q.parts = r ∧
          ∀ B ∈ Q.parts, #B = #P / r ∧ G.IsGood (η + γ) B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mul_sum_choose_mul_exp_lt_one k r hγ)
  exact ⟨N, fun G _ hG _ P hP hNP hr ↦ hP.exists_isEquipartition_isGood hG hr hγ.le (hN _ hNP)⟩

/-- **Splitting a good set into excellent blocks.** For `η < δ (1 - 2 δ)` there is `N` such that in
every graph without the `k`-order property, every `η`-good set `P` of at least `N` vertices with
`r ∣ #P` has an equipartition into `r` blocks of `#P / r` vertices, each `δ`-excellent. -/
theorem exists_isEquipartition_isExcellent_of_isGood (k r : ℕ) {η δ : ℝ}
    (hη : η < δ * (1 - 2 * δ)) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ P : Finset V, G.IsGood η P → N ≤ #P → r ∣ #P →
        ∃ Q : Finpartition P, Q.IsEquipartition ∧ #Q.parts = r ∧
          ∀ B ∈ Q.parts, #B = #P / r ∧ G.IsExcellent δ B := by
  obtain ⟨N, hN⟩ := exists_isEquipartition_isGood k r (sub_pos.2 hη)
  refine ⟨N, fun G _ hG P hP hNP hr ↦ ?_⟩
  obtain ⟨Q, hQ, hQr, hB⟩ := hN G hG P hP hNP hr
  refine ⟨Q, hQ, hQr, fun B hBQ ↦ ⟨(hB B hBQ).1, ?_⟩⟩
  have : Nonempty _ := (Q.nonempty_of_mem_parts hBQ).to_type
  exact (hB B hBQ).2.isExcellent (add_sub_cancel _ _).le

end SimpleGraph
