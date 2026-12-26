/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Algebra.Order.Ring.GeomSum
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
import TauCeti.Probability.Distributions.Binomial.Chernoff
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.GaltonWatson.Thinning

/-!
# The number of vertices of `G(V, p)` reachable from given vertices

Let `A` be a set of `a` vertices of the binomial random graph `G(V, p)` on `n` vertices, and let
`R` be the number of vertices reachable from `A`; for `A = {v}` it is the size of the component of
`v`, and for two vertices in different components it is the sum of the sizes of their components.
We bound the probability that `R = t` by a binomial point probability,

  `P(R = t) ≤ P(Bin(n - a, 1 - (1 - p)^t) = t - a)`,

and deduce an exponential bound above the typical size. The mean of the binomial law,
`(n - a) (1 - (1 - p)^t)`, is concave in `t`, so once it is below `t - a` at a size `m`, it stays
below for every `t ≥ m`, and these sizes lie in the upper tail: if
`(n - a) (1 - (1 - p)^m) ≤ (m - a) l` for some `0 < l < 1`, then

  `P(R ≥ m) ≤ e^(-(m - a) I_l) / (1 - e^(-I_l))`,

where `I_l = l - 1 - log l` is the Cramér rate of the Poisson law of mean `l` at `1`.

For `p = c / n` with `c > 1` and `m = x n` the ratio of the two sides without `l` tends to
`(1 - e^(-c x)) / x`, which is below `1` exactly for `x` above the survival probability `ζ` of a
Galton–Watson process with Poisson offspring of mean `c`. So for every fixed number of vertices it
is unlikely that `x n` vertices are reachable from them, for `x > ζ`. For two vertices this shows
that at most one component is large.

## Main results

* `SimpleGraph.binomialRandom_real_ncard_reachable_eq_le`: the binomial bound on `P(R = t)`.
* `SimpleGraph.binomialRandom_real_le_ncard_reachable_le`: the bound above the typical size.

## Implementation notes

The binomial bound is proved by exploring the graph from `A`. The exploration stops at time `t`
exactly when `R = t`, and then `n - t` vertices have not been discovered. In `t` steps each of the
`n - a` vertices outside `A` escapes discovery with probability `(1 - p)^t`. Formally the proof is
an induction on `t` over all states of the exploration; the number of vertices escaping the first
step is `Bin(u, 1 - p)`, and thinning it by `(1 - p)^t` gives `Bin(u, (1 - p)^(t + 1))`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Proposition 4.6 (the binomial law of the exploration of one component).
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval Real TauCeti TauCeti.Probability
  TauCeti.ExplorationState

namespace SimpleGraph

variable {V : Type*} [Fintype V]

section Exploration

variable [LinearOrder V]

/-- While some vertex is waiting, the unseen vertices are those neither processed nor waiting. A
step then lowers their number by the number of discoveries, and lowers the number of all
unprocessed vertices by one. -/
private theorem card_compl_step {s : ExplorationState V} (hd : Disjoint s.processed s.waiting)
    (hne : s.waiting.Nonempty) (G : SimpleGraph V) :
    #s.unseen = #(s.processed ∪ s.waiting)ᶜ ∧
      #((s.step G).processed ∪ (s.step G).waiting)ᶜ = #s.unseen - #(s.discoveries G) ∧
      #((s.step G).processed ∪ (s.step G).waiting)ᶜ + #(s.step G).waiting + 1 =
        #(s.processed ∪ s.waiting)ᶜ + #s.waiting := by
  have hu : s.unseen = (s.processed ∪ s.waiting)ᶜ := by
    ext v
    have := @current_subset_waiting _ _ _ s hne v
    simp only [mem_unseen, mem_compl, mem_union]
    tauto
  have hcur : #s.current = 1 := by
    rw [current_eq_singleton_min' (candidates_eq_waiting hne ▸ hne), card_singleton]
  have hp := card_step_processed hd G
  have hw := card_step_waiting (s := s) G
  rw [slots_eq_card_waiting_sub_one] at hw
  have hle := card_le_card (discoveries_subset_unseen (s := s) G)
  have h₁ := card_union_of_disjoint hd
  have h₂ := card_union_of_disjoint (disjoint_step hd G)
  have h₃ := card_le_univ (s.processed ∪ s.waiting)
  have h₄ := card_le_univ ((s.step G).processed ∪ (s.step G).waiting)
  have h₅ := hne.card_pos
  rw [hu] at hle ⊢
  rw [card_compl] at hle ⊢
  rw [card_compl]
  omega

/-- Averaging the binomial law of the vertices that also escape `t` further steps over the number
of discoveries of the current vertex gives the binomial law of the vertices escaping `t + 1`
steps. -/
private theorem sum_binomialRandom_real_setOf_discoveries_eq_mul (p : I) (s : ExplorationState V)
    (t m : ℕ) :
    ∑ N : Finset V, G(V, p).real {G | s.discoveries G = N} *
        Bin(#s.unseen - #N, σ p ^ t).real {m} = Bin(#s.unseen, σ p ^ (t + 1)).real {m} := by
  have hK : AEMeasurable (fun k ↦ Bin(k, σ p ^ t)) Bin(#s.unseen, σ p) :=
    (measurable_of_countable _).aemeasurable
  calc _ = ∫ G, Bin(#s.unseen - #(s.discoveries G), σ p ^ t).real {m} ∂G(V, p) := by
        have h := integral_map (μ := G(V, p)) (φ := s.discoveries)
          Measurable.of_discrete.aemeasurable
          (f := fun N : Finset V ↦ Bin(#s.unseen - #N, σ p ^ t).real {m}) .of_discrete
        rw [← h, integral_fintype .of_finite]
        refine sum_congr rfl fun N _ ↦ ?_
        rw [map_measureReal_apply .of_discrete (measurableSet_singleton N), smul_eq_mul]
        simp only [Set.preimage, Set.mem_singleton_iff]
    _ = ∫ k, Bin(k, σ p ^ t).real {m} ∂Bin(#s.unseen, σ p) :=
        (hasLaw_card_discoveries_binomialRandom p s).sub_binomial.integral_comp
          (f := fun k ↦ Bin(k, σ p ^ t).real {m}) .of_discrete
    _ = _ := by
        rw [← Measure.bind_apply_real hK (measurableSet_singleton m) (by simp), ← thinLaw_def,
          thinLaw_binomial, pow_succ']

/-- From a state `s`, the exploration of `G(V, p)` first runs out of waiting vertices at time `t`
with at most the probability that exactly `m` of the vertices not yet discovered escape discovery
in `t` steps, where `m` is the number of vertices then left. -/
private theorem binomialRandom_real_sub_le (p : I) (t : ℕ) :
    ∀ s : ExplorationState V, Disjoint s.processed s.waiting →
      ∀ m, m + t = #(s.processed ∪ s.waiting)ᶜ + #s.waiting →
      G(V, p).real {G | ∀ i < t, ((fun s : ExplorationState V ↦ s.step G)^[i] s).waiting.Nonempty} -
        G(V, p).real {G | ∀ i < t + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[i] s).waiting.Nonempty} ≤
        Bin(#(s.processed ∪ s.waiting)ᶜ, σ p ^ t).real {m} := by
  induction t with
  | zero =>
    intro s _ m hm
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · obtain rfl : m = #(s.processed ∪ s.waiting)ᶜ := by simpa [he] using hm
      simp [he]
    · have h : {G : SimpleGraph V | ∀ i < 0 + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[i] s).waiting.Nonempty} = Set.univ :=
        Set.eq_univ_of_forall fun G ↦ by simpa using hne
      rw [h, probReal_univ]
      exact (sub_nonpos.2 measureReal_le_one).trans measureReal_nonneg
  | succ t ih =>
    intro s hd m hm
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · have h (j : ℕ) : {G : SimpleGraph V | ∀ i < j + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[i] s).waiting.Nonempty} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG ↦ by simpa [he] using hG 0 j.succ_pos
      rw [h, h, sub_self]
      exact measureReal_nonneg
    have hsucc (j : ℕ) := congrArg ENNReal.toReal
      (binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne j)
    simp only [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _), ENNReal.toReal_mul, ← measureReal_def] at hsucc
    obtain ⟨hu, -, -⟩ := card_compl_step hd hne ⊥
    rw [hsucc, hsucc, ← sum_sub_distrib, ← hu,
      ← sum_binomialRandom_real_setOf_discoveries_eq_mul]
    refine sum_le_sum fun N _ ↦ ?_
    rw [← mul_sub]
    rcases Set.eq_empty_or_nonempty {G : SimpleGraph V | s.discoveries G = N} with hE | ⟨G₀, rfl⟩
    · simp [hE]
    -- The next state is the step of the exploration of any graph with these discoveries.
    obtain ⟨-, h₁, h₂⟩ := card_compl_step hd hne G₀
    rw [← step_def, ← h₁]
    exact mul_le_mul_of_nonneg_left (ih _ (disjoint_step hd G₀) m (by omega)) measureReal_nonneg

end Exploration

variable (p : I) (A : Finset V)

omit [Fintype V] in
/-- The vertices reachable from `A` include `A`. -/
private theorem card_le_ncard_reachable [Finite V] (G : SimpleGraph V) :
    #A ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha ↦ ⟨a, ha, .rfl⟩) (Set.toFinite _)

/-- **The number of vertices reachable from given vertices.** In `G(V, p)`, exactly `t` vertices
are reachable from the set `A` of vertices with at most the probability that a binomial variable
with `|V| - #A` trials and success probability `1 - (1 - p) ^ t` equals `t - #A`: each vertex
outside `A` is joined to one of `t` given vertices with that success probability. -/
theorem binomialRandom_real_ncard_reachable_eq_le (t : ℕ) :
    G(V, p).real {G | {x | ∃ a ∈ A, G.Reachable a x}.ncard = t} ≤
      Bin(Fintype.card V - #A, σ (σ p ^ t)).real {t - #A} := by
  -- The exploration needs a linear order on the vertices; any one will do.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  by_cases ht : #A ≤ t ∧ t ≤ Fintype.card V
  swap
  · have h : {G : SimpleGraph V | {x | ∃ a ∈ A, G.Reachable a x}.ncard = t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun G hG ↦ ht ?_
      rw [← hG, ← Nat.card_eq_fintype_card]
      exact ⟨card_le_ncard_reachable A G, Set.ncard_le_card _⟩
    simp [h]
  have h := binomialRandom_real_sub_le p t ⟨∅, A⟩ (by simp) (Fintype.card V - t)
    (by simp only [empty_union, card_compl]; omega)
  simp only [← le_ncard_setOf_exists_reachable_iff_forall_waiting_nonempty, empty_union,
    card_compl] at h
  rw [← measureReal_sdiff (fun G hG ↦ (Nat.le_succ t).trans hG) (Set.toFinite _).measurableSet] at h
  refine (measureReal_mono (fun G hG ↦ ?_)).trans (h.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hG ⊢
    omega
  -- Counting the vertices discovered instead of those that escape.
  · rw [binomial_real_singleton, binomial_real_singleton,
      ← Nat.choose_symm (by omega : t - #A ≤ Fintype.card V - #A),
      show Fintype.card V - #A - (t - #A) = Fintype.card V - t by omega,
      show Fintype.card V - #A - (Fintype.card V - t) = t - #A by omega, coe_symm_eq,
      sub_sub_cancel]
    ring

omit [Fintype V] in
/-- If the probability that `X = t` is at most `e^(-(t - a) r)` for every `t` between `k` and `m`,
then the probability that `k ≤ X ≤ m` is at most the sum of the whole geometric series from
`t = k` on. -/
private theorem measureReal_le_and_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {k m : ℕ} {a r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc k m, μ.real {ω | X ω = t} ≤ exp (-((t - a) * r))) :
    μ.real {ω | k ≤ X ω ∧ X ω ≤ m} ≤ exp (-((k - a) * r)) / (1 - exp (-r)) := by
  have hset : {ω | k ≤ X ω ∧ X ω ≤ m} = ⋃ t ∈ Icc k m, {ω | X ω = t} := by
    ext ω
    simp
  have hgeom := hasSum_geometric_of_lt_one (exp_pos (-r)).le (exp_lt_one_iff.2 (neg_neg_of_pos hr))
  rw [hset]
  calc _ ≤ ∑ t ∈ Icc k m, μ.real {ω | X ω = t} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Icc k m, exp (-((k - a) * r)) * exp (-r) ^ (t - k) := by
        refine sum_le_sum fun t ht ↦ (h t ht).trans_eq ?_
        rw [← exp_natCast_mul, ← exp_add, Nat.cast_sub (mem_Icc.1 ht).1]
        congr 1
        ring
    _ = exp (-((k - a) * r)) * ∑ j ∈ range (m + 1 - k), exp (-r) ^ j := by
        rw [← mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
        simp
    _ ≤ exp (-((k - a) * r)) * (1 - exp (-r))⁻¹ := by
        gcongr
        exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hgeom
    _ = _ := (div_eq_mul_inv _ _).symm

/-- **No reachable set above the typical size.** Let `a = #A` and `n = |V|`, and suppose that at the
size `m` the mean `(n - a) (1 - (1 - p) ^ m)` of the binomial law is at most `(m - a) l`, for some
`0 < l < 1`. Then in `G(V, p)` at least `m` vertices are reachable from `A` with probability at most
`e^(-(m - a) I_l) / (1 - e^(-I_l))`, where `I_l = l - 1 - log l`. -/
theorem binomialRandom_real_le_ncard_reachable_le {l : ℝ} (hl0 : 0 < l) (hl : l < 1) {m : ℕ}
    (hm : ((Fintype.card V : ℝ) - #A) * (1 - (1 - p) ^ m) ≤ ((m : ℝ) - #A) * l) :
    G(V, p).real {G | m ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard} ≤
      exp (-((m - #A) * (l - 1 - log l))) / (1 - exp (-(l - 1 - log l))) := by
  have hr : 0 < l - 1 - log l := sub_pos.2 (log_lt_sub_one_of_pos hl0 hl.ne)
  have hAV : #A ≤ Fintype.card V := card_le_univ A
  have hAV' : (0 : ℝ) ≤ Fintype.card V - #A := sub_nonneg.2 (Nat.cast_le.2 hAV)
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.property.2
  have hAm : (#A : ℝ) ≤ m := by
    have hpow : (1 - (p : ℝ)) ^ m ≤ 1 := pow_le_one₀ hq (by simp [p.property.1])
    have hmean := (mul_nonneg hAV' (sub_nonneg.2 hpow)).trans hm
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left hmean hl0)
  rcases m.eq_zero_or_pos with rfl | hm0
  · -- The size `0` forces `A = ∅`, where the bound is at least `1`.
    have hA : (#A : ℝ) = 0 := le_antisymm (by simpa using hAm) (#A).cast_nonneg
    have hr1 : exp (-(l - 1 - log l)) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hr)
    refine measureReal_le_one.trans ((one_le_div (sub_pos.2 hr1)).2 ?_)
    simp [hA, (exp_pos _).le]
  have hset : {G : SimpleGraph V | m ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard} =
      {G | m ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard ∧
        {x | ∃ a ∈ A, G.Reachable a x}.ncard ≤ Fintype.card V} := by
    ext G
    exact (and_iff_left (Nat.card_eq_fintype_card (α := V) ▸ Set.ncard_le_card _)).symm
  rw [hset]
  refine measureReal_le_and_le_le hr fun t ht ↦ ?_
  have hmt := (mem_Icc.1 ht).1
  have htA : #A ≤ t := (Nat.cast_le.1 hAm).trans hmt
  refine (binomialRandom_real_ncard_reachable_eq_le p A t).trans ?_
  rw [← Nat.cast_sub htA]
  refine (measureReal_mono (Set.singleton_subset_iff.2 Set.self_mem_Ici)).trans
    (binomial_real_Ici_le_exp_neg hl.le ?_)
  rw [Nat.cast_sub htA, Nat.cast_sub hAV, coe_symm_eq, Set.Icc.coe_pow, coe_symm_eq]
  -- Compare with the size `m`: the binomial mean is concave in the size and vanishes at `0`.
  have hslope := natCast_mul_one_sub_pow_le hq hmt
  have hmt' : (m : ℝ) ≤ t := Nat.cast_le.2 hmt
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hm0 : (0 : ℝ) < m)
  calc (m : ℝ) * ((Fintype.card V - #A) * (1 - (1 - p : ℝ) ^ t)) =
        (Fintype.card V - #A) * (m * (1 - (1 - p : ℝ) ^ t)) := by ring
    _ ≤ (Fintype.card V - #A) * (t * (1 - (1 - p : ℝ) ^ m)) := by gcongr
    _ = t * ((Fintype.card V - #A) * (1 - (1 - p : ℝ) ^ m)) := by ring
    _ ≤ t * ((m - #A) * l) := by gcongr
    _ ≤ m * ((t - #A) * l) := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hmt') (#A).cast_nonneg) hl0.le]

end SimpleGraph
