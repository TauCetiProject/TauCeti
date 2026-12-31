/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Order.LeftRight

/-!
# Independent edge clocks for binomial random graphs

Under `TauCeti.RandomGraph.clocks`, each unordered pair has an independent uniform arrival
time in `[0, 1]`. The graph `TauCeti.RandomGraph.atTime U t` joins distinct vertices whose
clock reads at most `t` (`TauCeti.RandomGraph.atTime_adj`). Tied edges enter together.
`TauCeti.RandomGraph.edgeSet_atTime` gives the set of all such unordered pairs.
For every choice of clocks, the graph grows monotonically (`TauCeti.RandomGraph.atTime_monotone`),
and it is jointly measurable in the clocks and the time
(`TauCeti.RandomGraph.measurable_uncurry_atTime`). At time `1` it is the complete graph
(`TauCeti.RandomGraph.atTime_one`). Reindexing the clocks along an
injection of unordered pairs, in particular along a permutation, preserves their law
(`TauCeti.RandomGraph.measurePreserving_clocks_comp`). On a finite vertex type the graph changes
only at the clock values of pairs of distinct vertices
(`TauCeti.RandomGraph.atTime_eq_or_exists_atTime_apply_eq`), and it is right-continuous in time
(`TauCeti.RandomGraph.eventually_atTime_eq`) with left limits
(`TauCeti.RandomGraph.eventually_nhdsLT_atTime_eq`). Testing the
clock values also shows that the event that the graph has a given property at some time `t ≥ s` is
measurable (`TauCeti.RandomGraph.measurableSet_setOf_exists_atTime`).

For a countable vertex type `V` and each fixed `t`, `TauCeti.RandomGraph.law_atTime` gives
the law `SimpleGraph.binomialRandom V t`. At time `0` the graph is then almost surely edgeless
(`TauCeti.RandomGraph.ae_atTime_zero_eq_bot`). The strict and closed thresholds give the same
graph almost surely for each fixed time. At an edge's own arrival time, only the closed
threshold includes that edge.

On a countable vertex type, almost surely all clocks lie strictly between zero and one and are
distinct (`TauCeti.RandomGraph.ae_forall_mem_Ioo_clocks`,
`TauCeti.RandomGraph.ae_injective_clocks`).

On a finite vertex type the process is a Markov chain in time with an explicit transition law.
For `s ≤ t` and `(1 - s) q = t - s`, given `G_s = F`, the graph `G_t` has the law of `F ⊔ H`
with `H ∼ G(V, q)` (`TauCeti.RandomGraph.two_times`). Each edge absent at time `s` has a clock
uniform on `(s, 1]`, which has rung by time `t` with probability `q`. The same holds after also
prescribing any family of snapshots at times at most `s`
(`TauCeti.RandomGraph.history_transition`), so the transition determines all finite-dimensional
laws of the process.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, p. 78,
  coupling after Definition 4.7.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Topology unitInterval

namespace TauCeti.RandomGraph

variable {V : Type*}

/-- The joint law of independent uniform clocks on unordered pairs, including the diagonal. -/
noncomputable def clocks (V : Type*) : Measure (Sym2 V → I) :=
  Measure.infinitePi fun _ => (volume : Measure I)

/-- The clock law as a product of unit interval measures. -/
theorem clocks_def (V : Type*) :
    clocks V = Measure.infinitePi fun _ => (volume : Measure I) := (rfl)

instance isProbabilityMeasure_clocks (V : Type*) : IsProbabilityMeasure (clocks V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Sym2 V => (volume : Measure I)))

/-- The graph of pairs whose clocks have rung by time `t`. Diagonal clocks are ignored. -/
def atTime (U : Sym2 V → I) (t : I) : SimpleGraph V :=
  fromEdgeSet {e | U e ≤ t}

/-- The graph at time `t` is spanned by the closed sublevel set of the clocks. -/
theorem atTime_def (U : Sym2 V → I) (t : I) :
    atTime U t = fromEdgeSet {e | U e ≤ t} := (rfl)

/-- Two vertices are adjacent at time `t` exactly when their clock has rung and they differ. -/
@[simp]
theorem atTime_adj (U : Sym2 V → I) (t : I) (x y : V) :
    (atTime U t).Adj x y ↔ U s(x, y) ≤ t ∧ x ≠ y := by
  rw [atTime_def, fromEdgeSet_adj, Set.mem_ofPred_eq]

/-- The edges at time `t` are the pairs whose clocks have rung by `t`, excluding the diagonal. -/
@[simp]
theorem edgeSet_atTime (U : Sym2 V → I) (t : I) :
    (atTime U t).edgeSet = {e | U e ≤ t} \ Sym2.diagSet := by
  rw [atTime_def, edgeSet_fromEdgeSet]

/-- For any fixed clocks, the graph is monotone in time. -/
theorem atTime_monotone (U : Sym2 V → I) : Monotone (atTime U) := by
  intro s t hst
  rw [atTime_def, atTime_def]
  exact fromEdgeSet_mono (Set.ofPred_subset_ofPred.mpr fun _ he => he.trans hst)

/-- Every edge present at time `s` is still present at time `t ≥ s`. -/
@[gcongr]
theorem atTime_le_atTime {U : Sym2 V → I} {s t : I} (hst : s ≤ t) :
    atTime U s ≤ atTime U t :=
  atTime_monotone U hst

/-- At each fixed time, the graph is a measurable function of the clocks. -/
@[fun_prop]
theorem measurable_atTime (t : I) : Measurable fun U : Sym2 V → I => atTime U t := by
  simp only [atTime_def]
  fun_prop

/-- Almost surely, no clock reads a prescribed time. -/
theorem ae_ne_clocks [Countable V] (t : I) : ∀ᵐ U ∂clocks V, ∀ e, U e ≠ t := by
  -- Countably many clocks almost surely avoid this fixed time simultaneously.
  refine ae_all_iff.2 fun e => ?_
  filter_upwards [(measurePreserving_eval_infinitePi (fun _ => volume) e).quasiMeasurePreserving.ae
    (Measure.ae_ne (volume : Measure I) t)] with U hU using hU

/-- On a countable vertex type, almost surely no clock rings at time zero or at time one. -/
theorem ae_forall_mem_Ioo_clocks [Countable V] : ∀ᵐ U ∂clocks V, ∀ e, U e ∈ Set.Ioo 0 1 := by
  filter_upwards [ae_ne_clocks 0, ae_ne_clocks 1] with U h0 h1 e
  exact ⟨unitInterval.pos_iff_ne_zero.2 (h0 e), unitInterval.lt_one_iff_ne_one.2 (h1 e)⟩

/-- On a countable vertex type, almost surely no two clocks ring at the same time. -/
theorem ae_injective_clocks [Countable V] : ∀ᵐ U ∂clocks V, Function.Injective U := by
  rw [clocks_def]
  exact Probability.ae_injective_infinitePi fun _ => volume

/-- At each fixed time `t`, independent uniform edge clocks give the binomial graph
law with parameter `t` on any countable vertex type. -/
@[simp]
theorem law_atTime [Countable V] (t : I) :
    (clocks V).map (fun U => atTime U t) = binomialRandom V t := by
  apply measurableEmbedding_edgeSet.map_injective
  rw [clocks_def, Measure.map_map measurable_edgeSet (measurable_atTime t),
    binomialRandom_map_edgeSet, ← map_infinitePi_volume_eq_setBernoulli]
  apply Measure.map_congr
  filter_upwards [ae_ne_clocks t] with U hU
  ext e
  simp [(hU e).le_iff_lt, and_comm]

/-- The graph process is jointly measurable in the clocks and the time. -/
@[fun_prop]
theorem measurable_uncurry_atTime :
    Measurable (Function.uncurry (atTime (V := V))) := by
  refine measurable_fromEdgeSet.comp (measurable_set_iff.2 fun e => ?_)
  exact measurableSet_setOfPred.1 (measurableSet_le ((measurable_pi_apply e).comp measurable_fst)
    measurable_snd)

/-- At time `1` every clock has rung, so the graph is complete for every choice of clocks. -/
@[simp]
theorem atTime_one (U : Sym2 V → I) : atTime U 1 = ⊤ := by
  ext x y
  simp [le_one']

/-- On a countable vertex type, almost surely no clock reads `0`, so the graph at time `0` is
edgeless. -/
theorem ae_atTime_zero_eq_bot [Countable V] : ∀ᵐ U ∂clocks V, atTime U 0 = ⊥ := by
  filter_upwards [ae_ne_clocks 0] with U hU
  ext x y
  simp [(hU _).le_iff_lt]

/-- Reindexing the clocks along any injection between unordered pairs, possibly on different
vertex types, carries the clock law to the clock law. In particular, every permutation of the
unordered pairs preserves it. -/
theorem measurePreserving_clocks_comp {W : Type*} {f : Sym2 V → Sym2 W}
    (hf : Function.Injective f) :
    MeasurePreserving (fun U : Sym2 W → I => U ∘ f) (clocks W) (clocks V) :=
  ⟨by fun_prop, by
    rw [clocks_def, clocks_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- The graph at time `t` is `G` exactly when, on every non-diagonal pair, the clock has rung
by time `t` precisely for the edges of `G`. -/
theorem atTime_eq_iff (U : Sym2 V → I) (t : I) (G : SimpleGraph V) :
    atTime U t = G ↔ ∀ e, ¬e.IsDiag → (U e ≤ t ↔ e ∈ G.edgeSet) := by
  rw [← edgeSet_inj, edgeSet_atTime, Set.ext_iff]
  refine forall_congr' fun e => ?_
  by_cases he : e.IsDiag <;> simp [he]

/-- On a finite vertex type, the graph changes only when the clock of a pair of distinct vertices
rings: if the graphs at times `s ≤ t` differ, then some such clock rings in `(s, t]` and shows the
same graph as time `t`. -/
theorem atTime_eq_or_exists_atTime_apply_eq [Finite V] (U : Sym2 V → I) {s t : I} (hst : s ≤ t) :
    atTime U t = atTime U s ∨
      ∃ e, ¬e.IsDiag ∧ U e ∈ Set.Ioc s t ∧ atTime U (U e) = atTime U t := by
  -- The last clock to ring in `(s, t]`, if there is one, shows the graph at time `t`.
  rcases Set.eq_empty_or_nonempty {e : Sym2 V | ¬e.IsDiag ∧ U e ∈ Set.Ioc s t} with h | h
  · refine .inl ((atTime_eq_iff _ _ _).2 fun e he => ?_)
    have : ¬(s < U e ∧ U e ≤ t) := fun hU => Set.eq_empty_iff_forall_notMem.1 h e ⟨he, hU⟩
    simp only [edgeSet_atTime, Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, he,
      not_false_eq_true, and_true]
    grind
  · obtain ⟨e, ⟨he, hU⟩, hmax⟩ := Set.exists_max_image _ U (Set.toFinite _) h
    refine .inr ⟨e, he, hU, (atTime_eq_iff _ _ _).2 fun f hf => ?_⟩
    have := hmax f
    simp only [edgeSet_atTime, Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, hf,
      not_false_eq_true, and_true, true_and, Set.mem_Ioc] at this hU ⊢
    grind

/-- On a finite vertex type, the graph process is right-continuous: it stays constant for a
while after each time `s`. -/
theorem eventually_atTime_eq [Finite V] (U : Sym2 V → I) (s : I) :
    ∀ᶠ t in 𝓝[≥] s, atTime U t = atTime U s := by
  have h : ∀ᶠ t in 𝓝[≥] s, ∀ e, s < U e → t < U e :=
    Filter.eventually_all.2 fun e => Filter.eventually_imp_distrib_left.2 fun he =>
      nhdsWithin_le_nhds (eventually_lt_nhds he)
  filter_upwards [h, self_mem_nhdsWithin] with t ht hst
  ext x y
  simp only [atTime_adj]
  exact and_congr_left fun _ =>
    ⟨fun hU => not_lt.1 fun hs => (ht _ hs).not_ge hU, fun hU => hU.trans hst⟩

/-- On a finite vertex type, the graph process has left limits: shortly before a time `t` it is the
graph of the pairs whose clocks ring strictly before `t`. -/
theorem eventually_nhdsLT_atTime_eq [Finite V] (U : Sym2 V → I) (t : I) :
    ∀ᶠ r in 𝓝[<] t, atTime U r = fromEdgeSet {e | U e < t} := by
  filter_upwards [Filter.eventually_all.2 fun e =>
    TauCeti.eventually_nhdsLT_mem_Iic_iff t (U e)] with r hr
  rw [atTime_def]
  exact congrArg fromEdgeSet (Set.ext hr)

/-- On a finite vertex type, the clocks for which the graph has the property `P` at some time
`t ≥ s` form a measurable set: it suffices to test the time `s` and the finitely many clock times
after it. -/
theorem measurableSet_setOf_exists_atTime [Finite V] (s : I) (P : SimpleGraph V → Prop) :
    MeasurableSet {U : Sym2 V → I | ∃ t, s ≤ t ∧ P (atTime U t)} := by
  have hP : MeasurableSet {G | P G} := .of_discrete
  have h : {U : Sym2 V → I | ∃ t, s ≤ t ∧ P (atTime U t)} =
      {U | P (atTime U s)} ∪ ⋃ e, {U | s ≤ U e} ∩ {U | P (atTime U (U e))} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨t, hst, ht⟩ => ?_, ?_⟩
    · rcases atTime_eq_or_exists_atTime_apply_eq U hst with h | ⟨e, -, hUe, h⟩
      · exact .inl (h ▸ ht)
      · exact .inr ⟨e, hUe.1.le, h ▸ ht⟩
    · rintro (h | ⟨e, hse, h⟩)
      exacts [⟨s, le_rfl, h⟩, ⟨U e, hse, h⟩]
  rw [h]
  refine (hP.preimage (measurable_atTime s)).union <| .iUnion fun e =>
    (measurableSet_le (by fun_prop) (by fun_prop)).inter ?_
  exact hP.preimage <|
    measurable_uncurry_atTime.comp (measurable_id.prodMk (measurable_pi_apply e))

section Transition

open Set

/-- One coordinate of the transition identity. -/
private theorem volume_inter_transition {s t q : I} (hq : (1 - s : ℝ) * q = t - s)
    {h : Set I} (hconst : ∀ u v, s < u → s < v → u ∈ h → v ∈ h) (a b : Prop) :
    volume (h ∩ {u | u ≤ s ↔ a} ∩ {u | u ≤ t ↔ b}) =
      volume (h ∩ {u | u ≤ s ↔ a}) * volume {u : I | a ∨ u ≤ q ↔ b} := by
  have hst : s ≤ t := by
    have := mul_nonneg (sub_nonneg.2 (le_one s)) (nonneg q)
    rw [hq, sub_nonneg] at this
    exact_mod_cast this
  by_cases ha : a
  · simp only [ha, iff_true, true_or, true_iff, Iic_def]
    by_cases hb : b
    · simp only [hb, iff_true, Iic_def, ofPred_true, measure_univ, mul_one]
      rw [inter_eq_left.2 fun u (hu : u ∈ h ∩ Iic s) => le_trans hu.2 hst]
    · simp only [hb, iff_false, not_le, Ioi_def, ofPred_false, measure_empty, mul_zero]
      rw [eq_empty_of_forall_notMem fun u (hu : u ∈ h ∩ Iic s ∩ Ioi t) =>
        (hu.1.2.trans hst).not_gt hu.2, measure_empty]
  · simp only [ha, iff_false, false_or, not_le, Ioi_def]
    rcases (h ∩ Ioi s).eq_empty_or_nonempty with h0 | ⟨u, hu, hsu⟩
    · rw [h0, empty_inter, measure_empty, zero_mul]
    rw [inter_eq_right.2 fun v hv => hconst u v hsu hv hu, volume_Ioi]
    by_cases hb : b
    · simp only [hb, iff_true, Iic_def]
      rw [Ioi_inter_Iic, volume_Ioc, volume_Iic, ← ENNReal.ofReal_mul (sub_nonneg.2 (le_one s)), hq]
    · simp only [hb, iff_false, not_le, Ioi_def]
      rw [Ioi_inter_Ioi, sup_eq_right.2 hst, volume_Ioi, volume_Ioi,
        ← ENNReal.ofReal_mul (sub_nonneg.2 (le_one s))]
      congr 1
      linear_combination hq

/-- The coordinate sets of the transition identity are order-connected. -/
private theorem ordConnected_setOf_imp_iff (d c : Prop) (r : I) :
    OrdConnected {u : I | d → (u ≤ r ↔ c)} := by
  by_cases hd : d <;> by_cases hc : c <;>
    simp [hd, hc, Iic_def, Ioi_def, ordConnected_Iic, ordConnected_Ioi, ordConnected_univ]

/-- The coordinate sets of the law of `F ⊔ G_q` are order-connected. -/
private theorem ordConnected_setOf_imp_or_iff (d c c' : Prop) (q : I) :
    OrdConnected {u : I | d → (c ∨ u ≤ q ↔ c')} := by
  by_cases hd : d <;> by_cases hc : c <;> by_cases hc' : c' <;>
    simp [hd, hc, hc', Iic_def, Ioi_def, ordConnected_Iic, ordConnected_Ioi, ordConnected_univ,
      ordConnected_empty]

/-- The event that `F ⊔ G_q` is a given graph is a box in the clocks. -/
private theorem preimage_sup_atTime_singleton (F F' : SimpleGraph V) (q : I) :
    (fun U : Sym2 V → I => F ⊔ atTime U q) ⁻¹' {F'} =
      univ.pi fun e => {u | ¬e.IsDiag → (e ∈ F.edgeSet ∨ u ≤ q ↔ e ∈ F'.edgeSet)} := by
  ext U
  simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, ← edgeSet_inj, edgeSet_sup,
    edgeSet_atTime, Set.ext_iff]
  refine forall_congr' fun e => ?_
  by_cases he : e.IsDiag <;> simp [he]

/-- A snapshot history followed by a snapshot at a later time `s` is a box in the clocks. -/
private theorem setOf_history_eq_pi {ι : Type*} (r : ι → I) (P : ι → SimpleGraph V) (s : I)
    (F : SimpleGraph V) :
    {U : Sym2 V → I | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F} =
      univ.pi fun e => {u | ∀ i, ¬e.IsDiag → (u ≤ r i ↔ e ∈ (P i).edgeSet)} ∩
        {u | ¬e.IsDiag → (u ≤ s ↔ e ∈ F.edgeSet)} := by
  ext U
  simp only [mem_ofPred_eq, mem_univ_pi, mem_inter_iff, atTime_eq_iff, forall_and]
  rw [forall_comm]

/-- The history coordinate sets are order-connected. -/
private theorem ordConnected_setOf_history {ι : Type*} (r : ι → I) (P : ι → SimpleGraph V)
    (e : Sym2 V) : OrdConnected {u : I | ∀ i, ¬e.IsDiag → (u ≤ r i ↔ e ∈ (P i).edgeSet)} := by
  rw [ofPred_forall]
  exact ordConnected_iInter fun i => ordConnected_setOf_imp_iff _ _ (r i)

/-- The transition identity for a single terminal graph `F'`. -/
private theorem clocks_history_inter_atTime_singleton [Finite V] {ι : Type*}
    (r : ι → I) (P : ι → SimpleGraph V) {s t q : I} (hr : ∀ i, r i ≤ s)
    (hq : (1 - s : ℝ) * q = t - s) (F F' : SimpleGraph V) :
    clocks V ((fun U => atTime U t) ⁻¹' {F'} ∩
        {U | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F}) =
      clocks V {U | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F} *
        clocks V ((fun U => F ⊔ atTime U q) ⁻¹' {F'}) := by
  have := Fintype.ofFinite (Sym2 V)
  have hpi (S : Sym2 V → Set I) (hS : ∀ e, OrdConnected (S e)) :
      clocks V (univ.pi S) = ∏ e, volume (S e) := by
    rw [clocks_def, ← Finset.coe_univ, Measure.infinitePi_pi _ fun e _ => (hS e).measurableSet]
  have h1 : (fun U => atTime U t) ⁻¹' {F'} ∩
      {U | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F} = univ.pi fun e =>
        {u | ¬e.IsDiag → (u ≤ t ↔ e ∈ F'.edgeSet)} ∩
          ({u | ∀ i, ¬e.IsDiag → (u ≤ r i ↔ e ∈ (P i).edgeSet)} ∩
          {u | ¬e.IsDiag → (u ≤ s ↔ e ∈ F.edgeSet)}) := by
    rw [setOf_history_eq_pi, pi_inter_distrib]
    ext U
    simp [atTime_eq_iff, forall_and]
  rw [h1, preimage_sup_atTime_singleton, setOf_history_eq_pi,
    hpi _ fun e => (ordConnected_setOf_imp_iff _ _ t).inter <|
      (ordConnected_setOf_history r P e).inter <| ordConnected_setOf_imp_iff _ _ s,
    hpi _ fun e => (ordConnected_setOf_history r P e).inter <|
      ordConnected_setOf_imp_iff _ _ s,
    hpi _ fun e => ordConnected_setOf_imp_or_iff _ _ _ q, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hd : e.IsDiag
  · simp [hd]
  simp only [hd, not_false_eq_true, forall_const]
  rw [inter_comm]
  -- After time `s`, no clock can satisfy a snapshot at the earlier times `r i`.
  refine volume_inter_transition hq (fun u v hu hv h i => ?_) _ _
  rw [iff_false_intro (not_le.2 ((hr i).trans_lt hv)),
    ← iff_false_intro (not_le.2 ((hr i).trans_lt hu))]
  exact h i

variable [Finite V]

/-- **Transition law of the clock process, with a history.** Prescribe snapshots
`G_{r i} = P i` at times `r i ≤ s` and the graph `G_s = F`. On this event, the later graph
`G_t` has the law of `F ⊔ H` with `H ∼ G(V, q)`, where `(1 - s) q = t - s`. For `s < 1` this
forces `q = (t - s) / (1 - s)`; for `s = 1` every `q` works, because then `G_s` is complete.
The identity holds also when the prescribed history is impossible. -/
theorem history_transition {ι : Type*} (r : ι → I) (P : ι → SimpleGraph V) {s t q : I}
    (hr : ∀ i, r i ≤ s) (hq : (1 - s : ℝ) * q = t - s) (F : SimpleGraph V)
    (A : Set (SimpleGraph V)) :
    clocks V {U | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F ∧ atTime U t ∈ A} =
      clocks V {U | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F} *
        G(V, q) {H | F ⊔ H ∈ A} := by
  set E := {U : Sym2 V → I | (∀ i, atTime U (r i) = P i) ∧ atTime U s = F} with hE
  -- The law of `G_t` on `E` is a multiple of the law of `F ⊔ G(V, q)`, checked on singletons.
  have key : ((clocks V).restrict E).map (atTime · t) = clocks V E • G(V, q).map (F ⊔ ·) := by
    refine Measure.ext_iff_singleton.2 fun F' => ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_atTime t)
      (measurableSet_singleton F'), Measure.restrict_apply (measurable_atTime t
      (measurableSet_singleton F')), Measure.map_apply (by fun_prop) (measurableSet_singleton F'),
      ← law_atTime, Measure.map_apply (measurable_atTime q) .of_discrete, preimage_preimage]
    exact clocks_history_inter_atTime_singleton r P hr hq F F'
  have hA := congrArg (· A) key
  rw [Measure.map_apply (measurable_atTime t) .of_discrete, Measure.restrict_apply
    (measurable_atTime t .of_discrete), smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) .of_discrete] at hA
  -- The second goal identifies `{H | F ⊔ H ∈ A}` with the preimage `(F ⊔ ·) ⁻¹' A`.
  convert hA using 2
  · ext
    simp only [hE, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  · congr 1

/-- **Transition law of the clock process.** Given `G_s = F`, the later graph `G_t` has the law
of `F ⊔ H` with `H ∼ G(V, q)`, where `(1 - s) q = t - s`. For `s < 1` this forces
`q = (t - s) / (1 - s)`. -/
theorem two_times {s t q : I} (hq : (1 - s : ℝ) * q = t - s) (F : SimpleGraph V)
    (A : Set (SimpleGraph V)) :
    clocks V {U | atTime U s = F ∧ atTime U t ∈ A} =
      clocks V {U | atTime U s = F} * G(V, q) {H | F ⊔ H ∈ A} := by
  simpa using history_transition (ι := Empty) Empty.elim Empty.elim Empty.rec hq F A

end Transition

end TauCeti.RandomGraph
