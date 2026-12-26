/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Exploration.Component
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness
public import TauCeti.Probability.Distributions.Binomial.StochasticOrder
public import TauCeti.Probability.ProductMeasure

/-!
# The component of a vertex of a binomial random graph between two binomial walks

Explore the component of a vertex `v` of `G(V, p)` one vertex at a time: the current vertex
reveals its edges to the `n` vertices not yet seen, and the number of new vertices it discovers
has, given the past of the exploration, the binomial law `Bin(n, p)`. The component has at least
`k` vertices exactly when the exploration walk `1 + X₁ + ⋯ + X_s - s` of these numbers stays
positive for `s < k`. As `n ≤ m` whenever `|V| - 1 ≤ m`, the walk is dominated by the walk of
independent `Bin(m, p)` variables:

  `P(componentSize G v ≥ k) ≤ P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`,

with `x₀, x₁, …` independent of law `Bin(m, p)`, realised as the coordinates of the product
measure `Measure.infinitePi fun _ ↦ Bin(m, p)` on `ℕ → ℕ`. With `m = |V|` the right side is the
tail `P(T ≥ k)` of the total progeny of a Galton–Watson process with offspring law
`Bin(|V|, p)`, by the walk form of the progeny tail.

Conversely, as long as fewer than `k` vertices have been found, at least `|V| + 1 - k` vertices are
unseen, so for `m ≤ |V| + 1 - k` the numbers of discoveries dominate `Bin(m, p)` until the component
is known to have at least `k` vertices, and the inequality is reversed.

## Main results

* `SimpleGraph.hasLaw_card_discoveries_binomialRandom`: the number of vertices discovered by the
  current vertex has the law `Bin(n, p)`, where `n` is the number of unseen vertices.
* `SimpleGraph.binomialRandom_setOf_discoveries_eq_inter_setOf_forall_waiting_nonempty_eq_mul`:
  the discoveries of the current vertex are independent of the exploration from the next state.
* `SimpleGraph.binomialRandom_setOf_forall_waiting_nonempty_succ`: the first-step decomposition
  of the event that the exploration keeps a waiting vertex.
* `SimpleGraph.binomialRandom_le_componentSize_le_infinitePi_binomial`: the domination of the
  component of a vertex of `G(V, p)` by the walk of independent `Bin(m, p)` variables, for
  `|V| - 1 ≤ m`.
* `SimpleGraph.infinitePi_binomial_le_binomialRandom_le_componentSize`: the walk of independent
  `Bin(m, p)` variables is dominated by the component of a vertex of `G(V, p)`, for
  `m ≤ |V| + 1 - k`.

## Implementation notes

The proof is by induction on the horizon, over all states of the exploration of
`TauCeti.ExplorationState.step`, without coupling. From a state with a waiting vertex `w`, the
survival event splits according to the set `N` of vertices that `w` discovers. That set is read
off the pairs joining `w` to the unseen vertices, while the future of the exploration from the
next state only reads pairs of vertices that are not processed
(`TauCeti.ExplorationState.iterate_step_eq_of_adj_iff`), and `w` is processed there; the two
events are therefore independent. The number of discoveries has the law `Bin(n, p)`, where `n` is
the number of undiscovered vertices, and this law is dominated by `Bin(m, p)` as `n ≤ m`
(`TauCeti.Probability.stochasticLE_binomial_of_le_trials`); the survival probability of the walk
is increasing in its starting point. Splitting off the first coordinate of the product measure
(`MeasureTheory.Measure.infinitePi_setOf_forall_lt_add_sum_succ`) gives the same
recursion for the walk.

The lower bound is the same induction with the comparison reversed. It applies when the state has
at most as many waiting vertices as steps to go, and then at least `m` vertices are unseen. With
more waiting vertices the exploration keeps one until the horizon, as each step uses up only one
(`TauCeti.ExplorationState.card_waiting_le_card_waiting_iterate_step_add`).

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.1.1 and the proofs of Theorems 4.2 and 4.3.
-/

public section

open Finset MeasureTheory Measure ProbabilityTheory unitInterval TauCeti TauCeti.Probability
  TauCeti.ExplorationState
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **The number of discoveries is binomial.** The current vertex of the exploration of
`G(V, p)` discovers each unseen vertex independently with probability `p`: the number of
discoveries has the law `Bin(n, p)`, where `n` is the number of unseen vertices. -/
theorem hasLaw_card_discoveries_binomialRandom (p : I) (s : ExplorationState V) :
    HasLaw (fun G ↦ #(s.discoveries G)) Bin(#s.unseen, p) G(V, p) := by
  classical
  rcases s.candidates.eq_empty_or_nonempty with hc | hc
  · -- Without a candidate every vertex is processed, so nothing is unseen or discovered.
    have hw : s.waiting = ∅ :=
      not_nonempty_iff_eq_empty.1 fun h ↦ h.ne_empty (candidates_eq_waiting h ▸ hc)
    rw [candidates_eq_compl_processed hw, compl_eq_empty_iff] at hc
    have hu : s.unseen = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by simp [hc] at hx
    have hd (G : SimpleGraph V) : s.discoveries G = ∅ :=
      subset_empty.1 (hu ▸ discoveries_subset_unseen G)
    simp only [hd, hu, card_empty, binomial_zero]
    exact ⟨aemeasurable_const, by simp⟩
  set w := s.candidates.min' hc
  have hcur : s.current = {w} := current_eq_singleton_min' _
  -- The discoveries are the witnesses, among the unseen vertices, of adjacency to `w`.
  have h := hasLaw_witnessCount (p := p) (s := {w}) (t := ∅) (c := s.unseen)
    (disjoint_empty_right _) (by simp [hcur]) (disjoint_empty_right _)
  have hq : witnessProbability p #{w} #(∅ : Finset V) = p := by
    ext
    simp
  rw [hq] at h
  refine h.congr (ae_of_all _ fun G ↦ ?_)
  simp only [witnessCount_eq_card_filter]
  congr 1
  ext x
  simp only [mem_discoveries, hcur, mem_singleton, exists_eq_left, mem_filter,
    isExtensionWitness_def, notMem_empty, forall_eq, IsEmpty.forall_iff, implies_true, and_true,
    not_false_eq_true, true_and]
  exact and_congr_right fun _ ↦ G.adj_comm _ _

/-- **Independence at the first step.** From a state `s`, the event that the current vertex
discovers the set `N` is independent in `G(V, p)` of the event that the exploration from the
next state `⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩` keeps a waiting vertex for
`j` steps. -/
theorem binomialRandom_setOf_discoveries_eq_inter_setOf_forall_waiting_nonempty_eq_mul
    (p : I) {s : ExplorationState V} (hd : Disjoint s.processed s.waiting) (N : Finset V)
    (j : ℕ) :
    G(V, p) ({G | s.discoveries G = N} ∩ {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t]
          ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩).waiting.Nonempty}) =
      G(V, p) {G | s.discoveries G = N} * G(V, p) {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t]
          ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩).waiting.Nonempty} := by
  rcases Set.eq_empty_or_nonempty {G : SimpleGraph V | s.discoveries G = N} with hE | ⟨G₀, rfl⟩
  · simp [hE]
  rw [← step_def]
  -- The discoveries are read off the pairs joining the current vertex to the unseen vertices.
  set S₁ : Set (Sym2 V) := {e | ∃ u ∈ s.current, ∃ x ∈ s.unseen, e = s(u, x)}
  -- The exploration from the next state only reads pairs of unprocessed vertices.
  set S₂ : Set (Sym2 V) := {e | ∀ x ∈ e, x ∉ s.processed ∪ s.current}
  have hS : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, x, -, rfl⟩ h
    exact h u (Sym2.mem_mk_left u x) (mem_union_right _ hu)
  refine (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint
    (iIndepFun_mem_edgeSet_binomialRandom p) measurable_mem_edgeSet_apply hS) _ _
    (measurableSet_blockSigma_of_determined (Set.toFinite _) ?_)
    (measurableSet_blockSigma_of_determined (Set.toFinite _) ?_)
  · rintro G G' hGG' hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [← hG]
    ext x
    simp only [mem_discoveries]
    refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    simpa [← mem_edgeSet] using (hGG' _ ⟨u, hu, x, hx, rfl⟩).symm
  · intro G G' hGG' hG t ht
    rw [← iterate_step_eq_of_adj_iff (s := s.step G₀) (disjoint_step hd G₀) (G := G)
      (fun x hx y hy ↦ ?_) t]
    · exact hG t ht
    simp only [step_processed, mem_union, not_or] at hx hy
    simpa [← mem_edgeSet] using hGG' s(x, y) (by simpa [S₂] using ⟨hx, hy⟩)

/-- **Splitting the survival event at the first step.** From a state `s` with a waiting vertex,
the exploration of `G(V, p)` keeps a waiting vertex for `j + 1` steps with the probability
obtained by summing, over the sets `N` that the current vertex may discover, the probability of
discovering `N` times the probability of keeping a waiting vertex for `j` steps from the next
state `⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩`. -/
theorem binomialRandom_setOf_forall_waiting_nonempty_succ (p : I)
    {s : ExplorationState V} (hd : Disjoint s.processed s.waiting) (hne : s.waiting.Nonempty)
    (j : ℕ) :
    G(V, p) {G | ∀ t < j + 1, ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} =
      ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} *
        G(V, p) {G | ∀ t < j, ((fun s : ExplorationState V ↦ s.step G)^[t]
          ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩).waiting.Nonempty} := by
  have hunion : {G : SimpleGraph V | ∀ t < j + 1,
      ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} =
      ⋃ N, {G | s.discoveries G = N} ∩ {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t]
          ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩).waiting.Nonempty} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun h ↦ ⟨_, rfl, fun t ht ↦ ?_⟩, fun ⟨N, hN, h⟩ t ht ↦ ?_⟩
    · simpa only [Function.iterate_succ_apply, step_def] using h (t + 1) (by omega)
    · cases t with
      | zero => exact hne
      | succ t =>
        rw [Function.iterate_succ_apply, step_def, hN]
        exact h t (by omega)
  rw [hunion, measure_iUnion (fun N N' hNN' ↦ ?_) fun N ↦ (Set.toFinite _).measurableSet,
    tsum_fintype]
  · exact sum_congr rfl fun N _ ↦
      binomialRandom_setOf_discoveries_eq_inter_setOf_forall_waiting_nonempty_eq_mul p hd N j
  · exact Set.disjoint_left.2 fun G hG hG' ↦ hNN' (hG.1.symm.trans hG'.1)

/-- Summing a function of the number of discoveries against the law of the discovered set
integrates it against `Bin(n, p)`, where `n` is the number of unseen vertices. -/
private theorem sum_binomialRandom_setOf_discoveries_eq_mul (p : I) (s : ExplorationState V)
    (g : ℕ → ℝ≥0∞) :
    ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N =
      ∫⁻ r, g r ∂Bin(#s.unseen, p) := by
  rw [← (hasLaw_card_discoveries_binomialRandom p s).lintegral_comp
      Measurable.of_discrete.aemeasurable,
    ← lintegral_map (f := fun N : Finset V ↦ g #N) .of_discrete .of_discrete, lintegral_fintype]
  refine sum_congr rfl fun N _ ↦ ?_
  rw [map_apply .of_discrete (measurableSet_singleton N), mul_comm]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-- The probability that a walk with i.i.d. steps stays positive for `j` steps, averaged over a
binomial increase of its starting point, increases with the number of trials. -/
private theorem lintegral_infinitePi_setOf_forall_lt_add_sum_binomial_mono (p : I) {n m : ℕ}
    (h : n ≤ m) (ν : Measure ℕ) (a j : ℕ) :
    ∫⁻ r, infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j, t < a + r + ∑ i ∈ range t, x i} ∂Bin(n, p) ≤
      ∫⁻ r, infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j, t < a + r + ∑ i ∈ range t, x i} ∂Bin(m, p) :=
  (stochasticLE_binomial_of_le_trials h p).lintegral_le .of_discrete fun _ _ _ ↦
    measure_mono fun _ hx t ht ↦ (hx t ht).trans_le (by omega)

/-- **Domination of the exploration.** From a state whose undiscovered vertices number at most
`m`, the exploration of `G(V, p)` keeps a waiting vertex for `j` steps with at most the
probability that the walk of independent `Bin(m, p)` steps, started at the number of waiting
vertices, stays positive for `j` steps. -/
private theorem binomialRandom_setOf_forall_waiting_nonempty_le (p : I) {m : ℕ} (j : ℕ) :
    ∀ s : ExplorationState V, Disjoint s.processed s.waiting → #(s.processed ∪ s.waiting)ᶜ ≤ m →
      G(V, p) {G | ∀ t < j, ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} ≤
        infinitePi (fun _ : ℕ ↦ Bin(m, p)) {x | ∀ t < j, t < #s.waiting + ∑ i ∈ range t, x i} := by
  induction j with
  | zero =>
    intro s _ _
    simp
  | succ j ih =>
    intro s hd hc
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · have h : {G : SimpleGraph V | ∀ t < j + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG ↦ by simpa [he] using hG 0 j.succ_pos
      rw [h, measure_empty]
      exact zero_le
    set g : ℕ → ℝ≥0∞ := fun r ↦ infinitePi (fun _ : ℕ ↦ Bin(m, p))
      {x | ∀ t < j, t < #s.waiting - 1 + r + ∑ i ∈ range t, x i}
    rw [binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne,
      MeasureTheory.Measure.infinitePi_setOf_forall_lt_add_sum_succ _
        (card_ne_zero.2 hne)]
    calc _ ≤ ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N := by
          refine sum_le_sum fun N _ ↦ ?_
          rcases Set.eq_empty_or_nonempty {G : SimpleGraph V | s.discoveries G = N} with
            hE | ⟨G₀, rfl⟩
          · simp [hE]
          -- The next state is the step of the exploration of any graph with these discoveries.
          rw [← step_def]
          have hcard : #(s.step G₀).waiting = #s.waiting - 1 + #(s.discoveries G₀) := by
            rw [card_step_waiting, slots_eq_card_waiting_sub_one]
          have hcN : #((s.step G₀).processed ∪ (s.step G₀).waiting)ᶜ ≤
              #(s.processed ∪ s.waiting)ᶜ :=
            card_le_card (compl_subset_compl.2 (processed_union_waiting_subset_step G₀))
          grw [ih (s.step G₀) (disjoint_step hd G₀) (hcN.trans hc), hcard]
      _ = ∫⁻ r, g r ∂Bin(#s.unseen, p) := sum_binomialRandom_setOf_discoveries_eq_mul p s g
      _ ≤ ∫⁻ r, g r ∂Bin(m, p) := by
          have hu : #s.unseen ≤ m := (card_le_card fun x hx ↦ by
            simp only [mem_unseen] at hx
            simp [hx.1, hx.2.1]).trans hc
          exact lintegral_infinitePi_setOf_forall_lt_add_sum_binomial_mono p hu _ _ j

/-- **Domination by the exploration.** From a state with `r` processed vertices and for
`m ≤ |V| + 1 - r - j`, the exploration of `G(V, p)` keeps a waiting vertex for `j` steps with at
least the probability that the walk of independent `Bin(m, p)` steps, started at the number of
waiting vertices, stays positive for `j` steps. -/
private theorem le_binomialRandom_setOf_forall_waiting_nonempty (p : I) {m : ℕ} (j : ℕ) :
    ∀ s : ExplorationState V, Disjoint s.processed s.waiting →
      m ≤ Fintype.card V + 1 - #s.processed - j →
      infinitePi (fun _ : ℕ ↦ Bin(m, p)) {x | ∀ t < j, t < #s.waiting + ∑ i ∈ range t, x i} ≤
        G(V, p) {G | ∀ t < j,
          ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} := by
  induction j with
  | zero =>
    intro s _ _
    simp
  | succ j ih =>
    intro s hd hc
    -- With more than `j` waiting vertices, one is left at each of the times `0, …, j`.
    rcases lt_or_ge j #s.waiting with hj | hj
    · have h : {G : SimpleGraph V | ∀ t < j + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} = Set.univ :=
        Set.eq_univ_of_forall fun G t ht ↦ card_pos.1 (by
          have := card_waiting_le_card_waiting_iterate_step_add (s := s) G t
          omega)
      rw [h, measure_univ]
      exact prob_le_one
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · have h : {x : ℕ → ℕ | ∀ t < j + 1, t < #s.waiting + ∑ i ∈ range t, x i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ by simpa [he] using hx 0 j.succ_pos
      rw [h, measure_empty]
      exact zero_le
    have hcur : #s.current = 1 := by
      rw [current_eq_singleton_min' (candidates_eq_waiting hne ▸ hne), card_singleton]
    have hslots := slots_eq_card_waiting_sub_one (s := s)
    -- Otherwise at least `m` vertices are unseen.
    have hu : m ≤ #s.unseen := by
      have := card_unseen_add hd
      have := hne.card_pos
      omega
    set g : ℕ → ℝ≥0∞ := fun r ↦ infinitePi (fun _ : ℕ ↦ Bin(m, p))
      {x | ∀ t < j, t < #s.waiting - 1 + r + ∑ i ∈ range t, x i}
    rw [binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne,
      MeasureTheory.Measure.infinitePi_setOf_forall_lt_add_sum_succ _ (card_ne_zero.2 hne)]
    calc ∫⁻ r, g r ∂Bin(m, p) ≤ ∫⁻ r, g r ∂Bin(#s.unseen, p) :=
          lintegral_infinitePi_setOf_forall_lt_add_sum_binomial_mono p hu _ _ j
      _ = ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N :=
          (sum_binomialRandom_setOf_discoveries_eq_mul p s g).symm
      _ ≤ _ := by
          refine sum_le_sum fun N _ ↦ ?_
          rcases Set.eq_empty_or_nonempty {G : SimpleGraph V | s.discoveries G = N} with
            hE | ⟨G₀, rfl⟩
          · simp [hE]
          -- The next state is the step of the exploration of any graph with these discoveries.
          have hnext := ih (s.step G₀) (disjoint_step hd G₀)
            (by rw [card_step_processed hd, hcur]; omega)
          rw [card_step_waiting, hslots, step_def] at hnext
          gcongr

omit [LinearOrder V] in
/-- **Domination of a component of `G(V, p)` by a binomial walk.** For every vertex `v`, every
`k` and every `m ≥ |V| - 1`, the component of `v` in `G(V, p)` has at least `k` vertices with at
most the probability that the walk `1 + x₀ + ⋯ + x_{s-1} - s` of independent `Bin(m, p)`
variables stays positive for `s < k`. -/
theorem binomialRandom_le_componentSize_le_infinitePi_binomial (p : I) (v : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) (k : ℕ) :
    G(V, p) {G | k ≤ G.componentSize v} ≤
      infinitePi (fun _ : ℕ ↦ Bin(m, p)) {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} := by
  -- The exploration needs a linear order on the vertices; any one will do.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  simp_rw [le_componentSize_iff_forall_waiting_nonempty]
  simpa using binomialRandom_setOf_forall_waiting_nonempty_le p k ⟨∅, {v}⟩ (by simp)
    (by simpa [card_compl] using hm)

omit [LinearOrder V] in
/-- **Domination of a binomial walk by a component of `G(V, p)`.** For every vertex `v`, every `k`
and every `m ≤ |V| + 1 - k`, the component of `v` in `G(V, p)` has at least `k` vertices with at
least the probability that the walk `1 + x₀ + ⋯ + x_{s-1} - s` of independent `Bin(m, p)` variables
stays positive for `s < k`. The subtraction is truncated: for `k > |V|` it forces `m = 0`. -/
theorem infinitePi_binomial_le_binomialRandom_le_componentSize (p : I) (v : V) {m k : ℕ}
    (hm : m ≤ Fintype.card V + 1 - k) :
    infinitePi (fun _ : ℕ ↦ Bin(m, p)) {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} ≤
      G(V, p) {G | k ≤ G.componentSize v} := by
  -- The exploration needs a linear order on the vertices; any one will do.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  simp_rw [le_componentSize_iff_forall_waiting_nonempty]
  simpa using le_binomialRandom_setOf_forall_waiting_nonempty p k ⟨∅, {v}⟩ (by simp)
    (by simpa using hm)

end SimpleGraph
