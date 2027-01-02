/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clocks
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.CutSum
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
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one`:
  at all times from `s` on, with `a log n ≤ n s` and `a > 1 / 2`, at most one component contains an
  edge, with probability tending to `1`.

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

section Asymptotics

open Filter Real

variable {ι : Type*} {l : Filter ι}

/-- The union bound `C(n, 2) (1 - p) ^ (2 n - 3) / (2 n - 3)` for the births of isolated pairs after
time `p`, on `n` vertices, tends to `0` if `a log n ≤ n p` with `a > 1 / 2`: it is eventually at
most `e ^ 3 / 2 * n ^ (1 - 2 a)`. -/
private theorem tendsto_choose_two_mul_one_sub_pow_div_nhds_zero {n : ι → ℕ} {p : ι → I} {a : ℝ}
    (ha : 1 / 2 < a) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, a * log (n i) ≤ n i * p i) :
    Tendsto (fun i ↦ (n i).choose 2 * (1 - p i : ℝ) ^ (2 * n i - 3) / (2 * n i - 3 : ℕ)) l
      (𝓝 0) := by
  have hlog : Tendsto (fun i ↦ exp 3 / 2 * exp ((1 - 2 * a) * log (n i))) l (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop_of_neg (by linarith))).const_mul
        (exp 3 / 2))
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards with i
    have := one_sub_nonneg (p i)
    positivity
  · filter_upwards [h, hn.eventually_ge_atTop 2] with i hi hn2
    have hN2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn2
    set N : ℝ := (n i : ℝ)
    set P : ℝ := (p i : ℝ)
    have hP1 : P ≤ 1 := le_one (p i)
    have hden : ((2 * n i - 3 : ℕ) : ℝ) = 2 * N - 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    -- `(1 - P) ^ (2 n - 3) ≤ exp (-(2 n - 3) P) ≤ exp (3 - 2 a log n)`
    have hpow : (1 - P) ^ (2 * n i - 3) ≤ exp (3 - 2 * a * log N) := by
      refine (pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg P) _).trans ?_
      rw [← exp_natCast_mul, hden, exp_le_exp]
      nlinarith
    have hfrac : N * (N - 1) / 2 / (2 * N - 3) ≤ N / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (n i).choose 2 * (1 - P) ^ (2 * n i - 3) / ((2 * n i - 3 : ℕ) : ℝ)
        = N * (N - 1) / 2 / (2 * N - 3) * (1 - P) ^ (2 * n i - 3) := by
          rw [Nat.cast_choose_two, hden]
          ring
      _ ≤ N / 2 * exp (3 - 2 * a * log N) := by
          gcongr
      _ = exp 3 / 2 * (exp (log N) * exp (-(2 * a * log N))) := by
          rw [exp_log (by linarith), sub_eq_add_neg, exp_add]
          ring
      _ = exp 3 / 2 * exp ((1 - 2 * a) * log N) := by
          rw [← exp_add]
          ring_nf

variable {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **Failure of a single nontrivial component at some late time.** If `n → ∞` and eventually
`a log n ≤ n p` for some fixed `a > 1 / 2`, then the probability that the edge-clock graph on `n`
vertices has two components containing edges at some time `t ≥ p` tends to `0`. -/
theorem tendsto_clocks_real_setOf_exists_not_atMostOneNontrivialComponent_nhds_zero {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * p i) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∃ t, p i ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent}) l (𝓝 0) := by
  have hlim := (tendsto_cutSum_nhds_zero ha hV h).add
    (tendsto_choose_two_mul_one_sub_pow_div_nhds_zero ha hV h)
  rw [add_zero] at hlim
  refine squeeze_zero (fun i ↦ measureReal_nonneg) (fun i ↦ ?_) hlim
  simpa only [Nat.card_eq_fintype_card] using
    clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le (V := V i) (p i)

/-- **A single nontrivial component at all late times.** If `n → ∞` and eventually `a log n ≤ n p`
for some fixed `a > 1 / 2`, then with probability tending to `1` the edge-clock graph on `n`
vertices has at most one component containing edges at every time `t ≥ p` simultaneously. -/
theorem tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * p i) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ t, p i ≤ t → (atTime U t).AtMostOneNontrivialComponent}) l (𝓝 1) := by
  have hlim := (tendsto_clocks_real_setOf_exists_not_atMostOneNontrivialComponent_nhds_zero
    ha hV h).const_sub 1
  rw [sub_zero] at hlim
  refine hlim.congr fun i ↦ ?_
  rw [← probReal_compl_eq_one_sub
    (measurableSet_setOf_exists_atTime (p i) fun G ↦ ¬ G.AtMostOneNontrivialComponent)]
  congr 1
  ext U
  simp

end Asymptotics

end TauCeti.RandomGraph
