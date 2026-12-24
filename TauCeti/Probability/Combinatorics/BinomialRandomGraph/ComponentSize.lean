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
# The component of a vertex of a binomial random graph is dominated by a binomial walk

Explore the component of a vertex `v` of `G(V, p)` one vertex at a time: the current vertex
reveals its edges to the `N` vertices not yet seen, and the number of new vertices it discovers
has, given the past of the exploration, the binomial law `Bin(N, p)`. The component has at least
`k` vertices exactly when the exploration walk `1 + X₁ + ⋯ + X_s - s` of these numbers stays
positive for `s < k`. As `N ≤ m` whenever `|V| - 1 ≤ m`, the walk is dominated by the walk of
independent `Bin(m, p)` variables:

  `P(componentSize G v ≥ k) ≤ P(s < 1 + x₀ + ⋯ + x_{s-1} for every s < k)`,

with `x₀, x₁, …` independent of law `Bin(m, p)`, realised as the coordinates of the product
measure `Measure.infinitePi fun _ ↦ Bin(m, p)` on `ℕ → ℕ`. With `m = |V|` the right side is the
tail `P(T ≥ k)` of the total progeny of a Galton–Watson process with offspring law
`Bin(|V|, p)`, by the walk form of the progeny tail.

## Main results

* `SimpleGraph.binomialRandom_le_componentSize_le_walk`: the domination of the component of a
  vertex of `G(V, p)` by the walk of independent `Bin(m, p)` variables, for `|V| - 1 ≤ m`.

## Implementation notes

The proof is by induction on the horizon, over all states of the exploration of
`TauCeti.ExplorationState.step`, without coupling. From a state with a waiting vertex `w`, the
survival event splits according to the set `N` of vertices that `w` discovers. That set is read
off the pairs joining `w` to the unseen vertices, while the future of the exploration from the
next state only reads pairs of vertices that are not processed
(`TauCeti.ExplorationState.iterate_step_eq_of_adj_iff`), and `w` is processed there; the two
events are therefore independent. The number of discoveries has the law `Bin(N, p)`, which is
dominated by `Bin(m, p)` (`TauCeti.Probability.lintegral_binomial_le_of_le_trials`), and the
survival probability of the walk is increasing in its starting point. Splitting off the first
coordinate of the product measure
(`TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ`) gives the same recursion for the walk.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.1.1 and the proof of Theorem 4.2.
-/

public section

open Finset MeasureTheory Measure ProbabilityTheory unitInterval TauCeti TauCeti.Probability
  TauCeti.ExplorationState
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*}

/-- **First-step analysis of the exploration walk.** For a walk with independent `ℕ`-valued
steps of law `ν`, started at `a ≥ 1`, staying positive for `j + 1` steps means making a first
step `r` and then staying positive for `j` steps from `a - 1 + r`. -/
private theorem infinitePi_setOf_forall_lt_add_sum_succ (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {a : ℕ} (ha : a ≠ 0) (j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j + 1, t < a + ∑ i ∈ range t, x i} =
      ∫⁻ r, infinitePi (fun _ : ℕ ↦ ν) {x | ∀ t < j, t < a - 1 + r + ∑ i ∈ range t, x i} ∂ν := by
  set F : Set (ℕ × (ℕ → ℕ)) := {z | ∀ t < j, t < a - 1 + z.1 + ∑ i ∈ range t, z.2 i}
  have hF : MeasurableSet F := by
    simp only [F, Set.ofPred_forall]
    exact .iInter fun t ↦ .iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)
  have hpre : {x : ℕ → ℕ | ∀ t < j + 1, t < a + ∑ i ∈ range t, x i} =
      (fun x ↦ (x 0, fun n ↦ x (n + 1))) ⁻¹' F := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, F]
    constructor
    · intro h t ht
      have := h (t + 1) (by omega)
      rw [sum_range_succ'] at this
      omega
    · intro h t ht
      cases t with
      | zero => simp only [range_zero, sum_empty]; omega
      | succ t =>
        have := h t (by omega)
        rw [sum_range_succ']
        omega
  rw [hpre, ← map_apply (by fun_prop) hF,
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ, prod_apply hF]
  simp only [F, Set.preimage_ofPred_eq]

/-- An event of `G(V, p)` determined by the edge indicators of a set `S` of pairs is measurable
for the σ-algebra those indicators generate. -/
private theorem measurableSet_blockSigma_of_determined [Finite V] {S : Set (Sym2 V)}
    {E : Set (SimpleGraph V)}
    (hE : ∀ G G' : SimpleGraph V, (∀ e ∈ S, e ∈ G.edgeSet ↔ e ∈ G'.edgeSet) → G ∈ E → G' ∈ E) :
    MeasurableSet[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) S] E := by
  rw [blockSigma_eq_comap_restrict]
  refine ⟨(fun G (e : S) ↦ e.val ∈ G.edgeSet) '' E, (Set.to_countable _).measurableSet, ?_⟩
  ext G
  refine ⟨fun ⟨G', hG', h⟩ ↦ hE G' G (fun e he ↦ ?_) hG', fun hG ↦ ⟨G, hG, rfl⟩⟩
  exact iff_of_eq (congrFun h ⟨e, he⟩)

variable [Fintype V] [LinearOrder V]

/-- The state reached from `s` when its current vertex discovers the set `N`. -/
private abbrev nextState (s : ExplorationState V) (N : Finset V) : ExplorationState V :=
  ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ N⟩

/-- From a state with a waiting vertex, discovering a set `N` of undiscovered vertices keeps the
processed and waiting vertices disjoint, adds `#N - 1` waiting vertices, and only removes
vertices from the undiscovered ones. -/
private theorem nextState_spec {s : ExplorationState V} (hd : Disjoint s.processed s.waiting)
    (hne : s.waiting.Nonempty) {N : Finset V} (hN : Disjoint N (s.processed ∪ s.waiting)) :
    Disjoint (nextState s N).processed (nextState s N).waiting ∧
      #(nextState s N).waiting = #s.waiting - 1 + #N ∧
      #((nextState s N).processed ∪ (nextState s N).waiting)ᶜ ≤
        #(s.processed ∪ s.waiting)ᶜ := by
  have hcw := current_subset_waiting hne
  have hdisj : Disjoint (s.waiting \ s.current) N :=
    (hN.mono_right (sdiff_subset.trans subset_union_right)).symm
  refine ⟨Finset.disjoint_left.2 fun x hx hx' ↦ ?_, ?_, card_le_card (compl_subset_compl.2 ?_)⟩
  · simp only [mem_union, mem_sdiff] at hx hx'
    have h₁ : x ∈ s.processed → x ∉ s.waiting := fun h ↦ Finset.disjoint_left.1 hd h
    have h₂ : x ∈ N → x ∉ s.processed ∪ s.waiting := fun h ↦ Finset.disjoint_left.1 hN h
    have h₃ := @hcw x
    simp only [mem_union] at h₂
    grind
  · rw [card_union_of_disjoint hdisj, ← slots_def, slots_eq_card_waiting_sub_one]
  · intro x hx
    have := @hcw x
    simp only [mem_union, mem_sdiff] at hx ⊢
    tauto

/-- **Independence at the first step.** From a state `s` with a waiting vertex `w`, the event that
`w` discovers the set `N` is independent in `G(V, p)` of the event that the exploration from the
next state keeps a waiting vertex for `j` steps: the first reads the pairs joining `w` to the
undiscovered vertices, the second only pairs of vertices that are not processed, and `w` is
processed in the next state. -/
private theorem binomialRandom_setOf_discoveries_eq_inter (p : I) {s : ExplorationState V}
    (hd : Disjoint s.processed s.waiting) (hne : s.waiting.Nonempty) (N : Finset V) (j : ℕ) :
    G(V, p) ({G | s.discoveries G = N} ∩ {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t] (nextState s N)).waiting.Nonempty}) =
      G(V, p) {G | s.discoveries G = N} * G(V, p) {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t] (nextState s N)).waiting.Nonempty} := by
  by_cases hN : Disjoint N (s.processed ∪ s.waiting)
  swap
  · have hE : {G : SimpleGraph V | s.discoveries G = N} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G (hG : s.discoveries G = N) ↦
        hN (hG ▸ disjoint_discoveries G)
    simp [hE]
  set w := s.candidates.min' (candidates_eq_waiting hne ▸ hne)
  have hcur : s.current = {w} := current_eq_singleton_min' _
  -- The discoveries are read off the pairs joining `w` to the undiscovered vertices.
  set S₁ : Set (Sym2 V) := (fun u ↦ s(w, u)) '' ↑((s.processed ∪ s.waiting)ᶜ : Finset V)
  -- The exploration from the next state only reads pairs of unprocessed vertices.
  set S₂ : Set (Sym2 V) := {e | ∀ x ∈ e, x ∉ s.processed ∪ s.current}
  have hS : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, -, rfl⟩ h
    exact h w (Sym2.mem_mk_left w u) (by simp [hcur])
  refine (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint
    (iIndepFun_mem_edgeSet_binomialRandom p) measurable_mem_edgeSet_apply hS) _ _
    (measurableSet_blockSigma_of_determined ?_) (measurableSet_blockSigma_of_determined ?_)
  · rintro G G' hGG' rfl
    ext x
    simp only [mem_discoveries, hcur, mem_singleton, exists_eq_left]
    refine and_congr_right fun hx ↦ ?_
    have hx' : x ∈ (s.processed ∪ s.waiting)ᶜ := by
      simp only [mem_unseen, hcur, mem_singleton] at hx
      simp [hx.1, hx.2.1]
    simpa [← mem_edgeSet] using (hGG' _ ⟨x, hx', rfl⟩).symm
  · intro G G' hGG' hG t ht
    rw [← iterate_step_eq_of_adj_iff (nextState_spec hd hne hN).1 (G := G) (fun x hx y hy ↦ ?_) t]
    · exact hG t ht
    simp only [mem_union, not_or] at hx hy
    simpa [← mem_edgeSet] using hGG' s(x, y) (by simpa [S₂] using ⟨hx, hy⟩)

/-- **Splitting the survival event at the first step.** From a state `s` with a waiting vertex,
the exploration of `G(V, p)` keeps a waiting vertex for `j + 1` steps with the probability
obtained by summing, over the sets `N` that the current vertex may discover, the probability of
discovering `N` times the probability of keeping a waiting vertex for `j` steps from the next
state. -/
private theorem binomialRandom_setOf_forall_waiting_nonempty_succ (p : I)
    {s : ExplorationState V} (hd : Disjoint s.processed s.waiting) (hne : s.waiting.Nonempty)
    (j : ℕ) :
    G(V, p) {G | ∀ t < j + 1, ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} =
      ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} *
        G(V, p) {G | ∀ t < j,
          ((fun s : ExplorationState V ↦ s.step G)^[t] (nextState s N)).waiting.Nonempty} := by
  have hstep (G : SimpleGraph V) : s.step G = nextState s (s.discoveries G) := by
    ext x <;> simp
  have hunion : {G : SimpleGraph V | ∀ t < j + 1,
      ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} =
      ⋃ N, {G | s.discoveries G = N} ∩ {G | ∀ t < j,
        ((fun s : ExplorationState V ↦ s.step G)^[t] (nextState s N)).waiting.Nonempty} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun h ↦ ⟨_, rfl, fun t ht ↦ ?_⟩, fun ⟨N, hN, h⟩ t ht ↦ ?_⟩
    · simpa only [Function.iterate_succ_apply, hstep] using h (t + 1) (by omega)
    · cases t with
      | zero => exact hne
      | succ t =>
        rw [Function.iterate_succ_apply, hstep, hN]
        exact h t (by omega)
  rw [hunion, measure_iUnion (fun N N' hNN' ↦ ?_) fun N ↦ (Set.toFinite _).measurableSet,
    tsum_fintype]
  · exact sum_congr rfl fun N _ ↦ binomialRandom_setOf_discoveries_eq_inter p hd hne N j
  · exact Set.disjoint_left.2 fun G hG hG' ↦ hNN' (hG.1.symm.trans hG'.1)

/-- **The number of discoveries is binomial.** From a state with a waiting vertex, the current
vertex of the exploration of `G(V, p)` discovers each of the `n` undiscovered vertices
independently with probability `p`; summing a function of the number of discoveries against the
law of the discovered set integrates it against `Bin(n, p)`. -/
private theorem sum_binomialRandom_setOf_discoveries_eq_mul (p : I) {s : ExplorationState V}
    (hne : s.waiting.Nonempty) (g : ℕ → ℝ≥0∞) :
    ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N =
      ∫⁻ r, g r ∂Bin(#(s.processed ∪ s.waiting)ᶜ, p) := by
  classical
  set w := s.candidates.min' (candidates_eq_waiting hne ▸ hne)
  have hcur : s.current = {w} := current_eq_singleton_min' _
  have hw : w ∈ s.waiting := current_subset_waiting hne (hcur ▸ mem_singleton_self w)
  -- The discoveries are the witnesses, among the undiscovered vertices, of adjacency to `w`.
  have hlaw : HasLaw (fun G ↦ #(s.discoveries G)) Bin(#(s.processed ∪ s.waiting)ᶜ, p)
      G(V, p) := by
    have h := hasLaw_witnessCount (p := p) (s := {w}) (t := ∅) (c := (s.processed ∪ s.waiting)ᶜ)
      (disjoint_empty_right _) (by simp [hw]) (disjoint_empty_right _)
    have hq : witnessProbability p #{w} #(∅ : Finset V) = p := by
      ext
      simp
    rw [hq] at h
    refine h.congr (ae_of_all _ fun G ↦ ?_)
    simp only [witnessCount_eq_card_filter]
    congr 1
    ext x
    simp only [mem_discoveries, mem_unseen, hcur, mem_singleton, exists_eq_left, mem_filter,
      mem_compl, mem_union, isExtensionWitness_def, notMem_empty, not_false_eq_true,
      forall_eq, true_and, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨⟨h₁, h₂, -⟩, h₃⟩
      exact ⟨by tauto, h₃.symm⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨fun h ↦ h₁ (.inl h), fun h ↦ h₁ (.inr h), fun h ↦ h₁ (.inr (h ▸ hw))⟩, h₂.symm⟩
  rw [← hlaw.lintegral_comp Measurable.of_discrete.aemeasurable,
    ← lintegral_map (f := fun N : Finset V ↦ g #N) .of_discrete .of_discrete, lintegral_fintype]
  refine sum_congr rfl fun N _ ↦ ?_
  rw [map_apply .of_discrete (measurableSet_singleton N), mul_comm]
  simp only [Set.preimage, Set.mem_singleton_iff]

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
    have hg : Monotone g := fun r r' h ↦ measure_mono fun x hx t ht ↦ (hx t ht).trans_le (by omega)
    rw [binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne,
      infinitePi_setOf_forall_lt_add_sum_succ _ (card_ne_zero.2 hne)]
    calc _ ≤ ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N := by
          refine sum_le_sum fun N _ ↦ ?_
          by_cases hN : Disjoint N (s.processed ∪ s.waiting)
          · obtain ⟨hdN, hcard, hcN⟩ := nextState_spec hd hne hN
            grw [ih (nextState s N) hdN (hcN.trans hc), hcard]
          · have hE : {G : SimpleGraph V | s.discoveries G = N} = ∅ :=
              Set.eq_empty_of_forall_notMem fun G (hG : s.discoveries G = N) ↦
                hN (hG ▸ disjoint_discoveries G)
            simp [hE]
      _ = ∫⁻ r, g r ∂Bin(#(s.processed ∪ s.waiting)ᶜ, p) :=
          sum_binomialRandom_setOf_discoveries_eq_mul p hne g
      _ ≤ ∫⁻ r, g r ∂Bin(m, p) := lintegral_binomial_le_of_le_trials hc p hg

omit [LinearOrder V] in
/-- **Domination of a component of `G(V, p)` by a binomial walk.** For every vertex `v`, every
`k` and every `m ≥ |V| - 1`, the component of `v` in `G(V, p)` has at least `k` vertices with at
most the probability that the walk `1 + x₀ + ⋯ + x_{s-1} - s` of independent `Bin(m, p)`
variables stays positive for `s < k`. -/
theorem binomialRandom_le_componentSize_le_walk (p : I) (v : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) (k : ℕ) :
    G(V, p) {G | k ≤ G.componentSize v} ≤
      infinitePi (fun _ : ℕ ↦ Bin(m, p)) {x | ∀ s < k, s < 1 + ∑ i ∈ range s, x i} := by
  -- The exploration needs a linear order on the vertices; any one will do.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  simp_rw [le_componentSize_iff_forall_waiting_nonempty]
  simpa using binomialRandom_setOf_forall_waiting_nonempty_le p k ⟨∅, {v}⟩ (by simp)
    (by simpa [card_compl] using hm)

end SimpleGraph
