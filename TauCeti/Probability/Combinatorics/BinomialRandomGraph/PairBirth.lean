/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clocks
import TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.ProductMeasure

/-!
# Births of isolated pairs in the edge-clock process

A finite graph process that adds one edge at a time can lose the property
`SimpleGraph.AtMostOneNontrivialComponent` in only one way: the new edge joins two vertices that
were both isolated, while some other component already contains an edge. The property is not
monotone, since the new pair may later merge with the rest of the graph, so a bound at each fixed
time does not by itself control all later times.

For a pair `e` of distinct vertices, `TauCeti.RandomGraph.PairBirth s e U` is the event that the
clock of `e` rings after `s` and before the clocks of all non-diagonal pairs that share exactly one
vertex with `e`. For almost all clocks, if `AtMostOneNontrivialComponent` holds at time `s` and
fails at some time `t ≥ s`, then this event occurs for some pair of distinct vertices.

On `n` vertices, `2 n - 3` non-diagonal pairs meet a given non-diagonal pair, counting the pair
itself. Each of them is equally likely to ring first, so the event has probability
`(1 - s) ^ (2 n - 3) / (2 n - 3)` for a given non-diagonal pair. A union bound over the
non-diagonal pairs then controls all times `t ≥ s` at once.

## Main results

* `TauCeti.RandomGraph.clocks_real_setOf_pairBirth`: the probability of `PairBirth s e` for a
  non-diagonal pair `e`.
* `TauCeti.RandomGraph.exists_pairBirth_of_not_atMostOneNontrivialComponent`: a failure after `s`
  forces a pair birth.
* `TauCeti.RandomGraph.clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le`: the
  probability that `AtMostOneNontrivialComponent` fails at some time `t ≥ s`.
* `TauCeti.RandomGraph.clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le_two_mul_cutSum`:
  if `1 ≤ n s`, this probability is at most twice the cut sum at `s`.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, proof of Theorem 5.2. The
  bound here holds simultaneously for all later times, in place of an estimate at a random time.
-/

public section

open MeasureTheory SimpleGraph Topology unitInterval

namespace TauCeti.RandomGraph

variable {V : Type*} {s : I} {U : Sym2 V → I}

/-- The clock of the pair `e` rings after time `s`, and before the clock of every pair that joins a
vertex of `e` to a vertex outside `e`. If `e` consists of two distinct vertices, both are isolated
until this ring, which makes them a component of the graph. -/
def PairBirth (s : I) (e : Sym2 V) (U : Sym2 V → I) : Prop :=
  s < U e ∧ ∀ v ∈ e, ∀ w ∉ e, U e < U s(v, w)

/-- `PairBirth` unfolds to the comparison of the clock of `e` with `s` and with the clocks of the
pairs leaving `e`. -/
theorem pairBirth_def {e : Sym2 V} :
    PairBirth s e U ↔ s < U e ∧ ∀ v ∈ e, ∀ w ∉ e, U e < U s(v, w) :=
  .rfl

/-- For the pair of `x` and `y`, the clocks compared are those joining `x` or `y` to a third
vertex. -/
theorem pairBirth_mk_iff {x y : V} :
    PairBirth s s(x, y) U ↔ s < U s(x, y) ∧
      ∀ z, z ≠ x → z ≠ y → U s(x, y) < U s(x, z) ∧ U s(x, y) < U s(y, z) := by
  simp only [pairBirth_def, Sym2.mem_iff, not_or]
  grind

/-- The clocks for which a given pair is born isolated after time `s` form a measurable set. -/
theorem measurableSet_setOf_pairBirth [Countable V] (s : I) (e : Sym2 V) :
    MeasurableSet {U | PairBirth s e U} := by
  simp only [pairBirth_def, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter <| .iInter fun _ ↦ .iInter fun _ ↦
    .iInter fun _ ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)

/-- **The probability that a given pair of distinct vertices is born isolated after time `s`.** On
`n` vertices this is `(1 - s) ^ (2 n - 3) / (2 n - 3)` for a non-diagonal pair `e`: all `2 n - 3`
non-diagonal pairs meeting `e` must ring after `s`, and `e` is the first of them with probability
`1 / (2 n - 3)`. -/
theorem clocks_real_setOf_pairBirth [Finite V] (s : I) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (clocks V).real {U | PairBirth s e U} =
      (1 - s : ℝ) ^ (2 * Nat.card V - 3) / (2 * Nat.card V - 3 : ℕ) := by
  classical
  have := Fintype.ofFinite V
  induction e with | _ x y
  have hxy : x ≠ y := by simpa only [Sym2.mk_isDiag_iff] using he
  -- The event only involves the clocks of the pairs containing `x` or `y`.
  set T := (⊤ : SimpleGraph V).incidenceFinset x ∪ (⊤ : SimpleGraph V).incidenceFinset y with hT
  have hmem (f : Sym2 V) : f ∈ T ↔ ¬ f.IsDiag ∧ (x ∈ f ∨ y ∈ f) := by
    simp [hT, incidenceSet, ← and_or_left]
  let k : T := ⟨s(x, y), by simp [hmem, hxy]⟩
  have hevent : {U : Sym2 V → I | PairBirth s s(x, y) U} = (fun U (f : T) ↦ U f) ⁻¹'
      {u | (∀ f, u f ∈ Set.Ioi s) ∧ ∀ f ≠ k, u k < u f} := by
    ext U
    simp only [pairBirth_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Subtype.forall,
      Subtype.ext_iff, hmem, ne_eq, k]
    refine ⟨fun ⟨hs, h⟩ ↦ ?_, fun ⟨hs, h⟩ ↦ ⟨hs _ (by simp [hxy]), fun v hv w hw ↦ ?_⟩⟩
    · have hlt (f : Sym2 V) (hf : ¬ f.IsDiag ∧ (x ∈ f ∨ y ∈ f)) (hne : ¬ f = s(x, y)) :
          U s(x, y) < U f := by
        rcases hf with ⟨hd, hf | hf⟩ <;> obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hf
        · exact h x (by simp) w (by grind [Sym2.mk_isDiag_iff])
        · exact h y (by simp) w (by grind [Sym2.mk_isDiag_iff])
      exact ⟨fun f hf ↦ (eq_or_ne f s(x, y)).elim (· ▸ hs) (hs.trans <| hlt f hf ·), hlt⟩
    · exact h s(v, w) (by grind [Sym2.mk_isDiag_iff]) (by grind)
  have hmeas : MeasurableSet {u : T → I | (∀ f, u f ∈ Set.Ioi s) ∧ ∀ f ≠ k, u k < u f} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun _ ↦ measurableSet_Ioi.preimage (by fun_prop)).inter <|
      .iInter fun _ ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  have hread := measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : Sym2 V ↦ (volume : Measure I)) (Subtype.val_injective (p := (· ∈ T)))
  have hcard : Fintype.card T = 2 * Nat.card V - 3 := by
    rw [Fintype.card_coe, card_incidenceFinset_top_union hxy, Nat.card_eq_fintype_card]
  have hvol : (volume : Measure I).real (Set.Ioi s) = 1 - s := by
    rw [measureReal_def, unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg s)]
  calc (clocks V).real {U | PairBirth s s(x, y) U}
      = (Measure.pi fun _ : T ↦ (volume : Measure I)).real
          {u | (∀ f, u f ∈ Set.Ioi s) ∧ ∀ f ≠ k, u k < u f} := by
        rw [hevent, clocks_def, hread.measureReal_preimage hmeas.nullMeasurableSet]
    _ = (volume : Measure I).real (Set.Ioi s) ^ Fintype.card T / Fintype.card T :=
        Measure.measureReal_pi_forall_mem_and_forall_ne_gt _ measurableSet_Ioi
          (measure_ne_top _ _) k
    _ = (1 - s : ℝ) ^ (2 * Nat.card V - 3) / (2 * Nat.card V - 3 : ℕ) := by
        simp only [hcard, hvol]

/-- **A later failure needs the birth of an isolated pair.** Suppose that the clocks of distinct
non-diagonal pairs are distinct and that the graph at time `s` has at most one nontrivial component.
If this fails at some later time, then some pair of distinct vertices is born isolated after `s`. -/
theorem exists_pairBirth_of_not_atMostOneNontrivialComponent [Finite V]
    (hU : Set.InjOn U Sym2.diagSetᶜ) (hs : (atTime U s).AtMostOneNontrivialComponent) {t : I}
    (hst : s ≤ t) (ht : ¬ (atTime U t).AtMostOneNontrivialComponent) :
    ∃ e, ¬ e.IsDiag ∧ PairBirth s e U := by
  -- Take the first clock after `s` at which the property fails.
  let B := {e : Sym2 V | ¬ e.IsDiag ∧ s < U e ∧ ¬ (atTime U (U e)).AtMostOneNontrivialComponent}
  have hB {r : I} (hsr : s ≤ r) (hr : ¬ (atTime U r).AtMostOneNontrivialComponent) :
      ∃ e ∈ B, U e ≤ r := by
    rcases atTime_eq_or_exists_atTime_apply_eq U hsr with h | ⟨e, he, hUe, h⟩
    · exact absurd (h ▸ hs) hr
    · exact ⟨e, ⟨he, hUe.1, h ▸ hr⟩, hUe.2⟩
  obtain ⟨e, ⟨he, hse, hfail⟩, hmin⟩ := Set.exists_min_image B U (Set.toFinite _)
    ((hB hst ht).imp fun _ h ↦ h.1)
  -- The property holds just before the clock of `e` rings.
  have hbefore : (fromEdgeSet {f | U f < U e}).AtMostOneNontrivialComponent := by
    have := nhdsLT_neBot_of_exists_lt ⟨s, hse⟩
    obtain ⟨r, hr, hsr, hre⟩ := ((eventually_nhdsLT_atTime_eq U (U e)).and
      (Ioo_mem_nhdsLT hse)).exists
    by_contra h
    obtain ⟨f, hf, hfr⟩ := hB hsr.le (hr ▸ h)
    exact ((hmin f hf).trans hfr).not_gt hre
  refine ⟨e, he, hse, fun v hv w hw ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have hcompl {a b : V} (h : a ≠ b) : s(a, b) ∈ Sym2.diagSetᶜ := by
    simpa only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff] using h
  have hvy : v ≠ y := by simpa only [Sym2.mk_isDiag_iff] using he
  -- The new graph is the old one with the edge `e`, so `v` was isolated before.
  have hadd : atTime U (U s(v, y)) = fromEdgeSet {f | U f < U s(v, y)} ⊔ edge v y := by
    ext a b
    have hab (h : a ≠ b) : U s(a, b) = U s(v, y) ↔ s(a, b) = s(v, y) :=
      hU.eq_iff (hcompl h) (hcompl hvy)
    simp only [atTime_adj, sup_adj, fromEdgeSet_adj, adj_edge, Set.mem_ofPred_eq]
    grind
  by_contra hlt
  have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
  have hne : U s(v, w) ≠ U s(v, y) := hU.ne (hcompl hvw) (hcompl hvy) (by grind)
  exact hfail <| hadd ▸ hbefore.sup_edge ⟨w, by grind [fromEdgeSet_adj]⟩ y

/-- **At most one nontrivial component at all late times.** Under independent uniform edge clocks on
`n` vertices, the probability that the graph has two components with an edge at some time `t ≥ s` is
at most the cut sum at `s`, which bounds the failure at time `s` itself, plus
`C(n, 2) * (1 - s) ^ (2 n - 3) / (2 n - 3)`, which bounds the expected number of pairs born isolated
after `s`. -/
theorem clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le [Finite V] (s : I) :
    (clocks V).real {U | ∃ t, s ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent} ≤
      cutSum (Nat.card V) s +
        (Nat.card V).choose 2 * (1 - s : ℝ) ^ (2 * Nat.card V - 3) / (2 * Nat.card V - 3 : ℕ) := by
  classical
  have := Fintype.ofFinite V
  have hcover : {U : Sym2 V → I | ∃ t, s ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent}
      ≤ᵐ[clocks V] (fun U ↦ atTime U s) ⁻¹' {G | ¬ G.AtMostOneNontrivialComponent} ∪
        ⋃ e : {e : Sym2 V // ¬ e.IsDiag}, {U | PairBirth s e U} := by
    filter_upwards [ae_injective_clocks] with U hU ⟨t, hst, ht⟩
    by_cases hs : (atTime U s).AtMostOneNontrivialComponent
    · obtain ⟨e, he, hb⟩ := exists_pairBirth_of_not_atMostOneNontrivialComponent hU.injOn hs hst ht
      exact .inr (Set.mem_iUnion.2 ⟨⟨e, he⟩, hb⟩)
    · exact .inl hs
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)).trans <|
    (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← map_measureReal_apply (measurable_atTime s) .of_discrete, law_atTime]
    exact binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le s
  · refine ((clocks V).measureReal_iUnion_fintype_le_card_mul fun e ↦
      (clocks_real_setOf_pairBirth s e.property).le).trans_eq ?_
    rw [Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card, mul_div_assoc]

/-- From time `1 / n` on, the births of isolated pairs cost no more than the cut sum: on `n`
vertices with `1 ≤ n s`, the probability that the graph has two components with an edge at some
time `t ≥ s` is at most twice the cut sum at `s`. -/
theorem clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le_two_mul_cutSum [Finite V]
    (hs : 1 ≤ (Nat.card V * s : ℝ)) :
    (clocks V).real {U | ∃ t, s ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent} ≤
      2 * cutSum (Nat.card V) s := by
  -- On fewer than four vertices there is no room for two components with an edge.
  rcases lt_or_ge (Nat.card V) 4 with hV | hV
  · have hempty : {U : Sym2 V → I | ∃ t, s ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent} =
        ∅ := by
      refine Set.eq_empty_of_forall_notMem fun U ⟨t, _, ht⟩ ↦ ?_
      obtain ⟨C, hC, hC'⟩ := exists_two_le_ncard_supp_of_not_atMostOneNontrivialComponent ht
      lia
    rw [hempty, measureReal_empty]
    exact mul_nonneg zero_le_two (cutSum_nonneg _ _)
  refine (clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le s).trans ?_
  rw [two_mul (cutSum _ _), add_le_add_iff_left]
  generalize Nat.card V = n at hV hs
  have hs₀ := nonneg s
  have hs₁ := one_sub_nonneg s
  -- Compare with the summand of the cut sum for the isolated pairs, `k = 2`.
  have hterm : (n.choose 2 : ℝ) * (s * (1 - s : ℝ) ^ (2 * (n - 2))) ≤ cutSum n s := by
    rw [cutSum_def]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ ↦ by positivity)
      (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩ : 2 ∈ Finset.Icc 2 (n / 2)))
    simp [mul_assoc]
  refine le_trans ?_ hterm
  rw [mul_div_assoc]
  gcongr
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hV
  rw [Nat.cast_sub (by lia), div_le_iff₀ (by push_cast; linarith)]
  push_cast
  calc (1 - s : ℝ) ^ (2 * n - 3)
      ≤ (1 - s : ℝ) ^ (2 * (n - 2)) := pow_le_pow_of_le_one hs₁ (by linarith) (by lia)
    _ ≤ (1 - s : ℝ) ^ (2 * (n - 2)) * (s * (2 * n - 3)) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
    _ = _ := by ring

end TauCeti.RandomGraph
