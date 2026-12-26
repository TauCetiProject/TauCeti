/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Probability.Distributions.Binomial.Chernoff
import TauCeti.Probability.Distributions.Binomial.TwoRounds
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Components of intermediate size in a supercritical binomial random graph

Let `n = |V|`. Exploring the component of a vertex `v` of `G(V, p)` for `t` steps tries each of the
other `n - 1` vertices once per step until it is found, so it is found with probability
`1 - (1 - p) ^ t`. If the component of `v` has exactly `t` vertices, then exactly `t - 1` vertices
have been found, whence

  `P(componentSize G v = t) ≤ P(Bin(n - 1, 1 - (1 - p) ^ t) = t - 1)`.

In the supercritical regime the mean of this binomial law is larger than `t` by a constant factor
as long as `t ≤ α n` with `α` below the asymptotic density `ζ` of the giant component, and the lower
tail is exponentially small. More precisely, if `ρ ≥ 1` and `ρ α ≤ 1 - e^(-n p α)`, then

  `P(componentSize G v = t) ≤ e^(-t I_ρ)` for every `t ≤ α n`, with `I_ρ = ρ - 1 - log ρ`.

Summing over `t` and over the vertices shows that there is a gap in the component sizes: if
`1 - ζ = e^(-c ζ)`, `α < ζ` and `n p_n ≥ c`, then, up to a probability `O(n ^ (-δ))`, no component
of `G(n, p_n)` has between `K log n` and `α n` vertices. This is what separates the giant component
from all the others.

## Main results

* `SimpleGraph.binomialRandom_componentSize_eq_le_binomial`: the comparison of the law of the size
  of a component with binomial laws.
* `SimpleGraph.binomialRandom_real_componentSize_eq_le_exp_neg`: the exponential bound for a single
  size.
* `SimpleGraph.binomialRandom_real_componentSize_mem_Icc_le`: the exponential bound for the
  component of a vertex to have between `κ` and `α n` vertices.
* `SimpleGraph.binomialRandom_real_exists_componentSize_mem_Icc_le`: the same for some component.
* `SimpleGraph.exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc`: the gap in the
  component sizes of `G(n, p_n)`.

## Implementation notes

The comparison with the binomial law is proved by induction on the number of steps, over all states
of the exploration `TauCeti.ExplorationState.step`. It is stated there as an upper bound for the
probability that some vertex is still waiting after `j` steps by the same probability for `j + 1`
steps plus a binomial mass, which avoids subtraction.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.4: Propositions 4.6 and 4.12 and Corollary 4.13.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real unitInterval TauCeti
  TauCeti.Probability TauCeti.ExplorationState

namespace SimpleGraph

section Exploration

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- From a state `s` with `u` vertices neither processed nor waiting, the exploration of `G(V, p)`
runs out of waiting vertices at time `j` with at most the probability that `Bin(u, 1 - (1 - p) ^ j)`
is `j - #s.waiting`: in `j` steps each of the `u` vertices is found with probability
`1 - (1 - p) ^ j`, and `j` vertices have been processed. -/
private theorem binomialRandom_setOf_forall_waiting_nonempty_le_add (p : I) (j : ℕ) :
    ∀ s : ExplorationState V, Disjoint s.processed s.waiting →
      G(V, p) {G | ∀ t < j, ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} ≤
        Bin(Fintype.card V - #s.processed - #s.waiting, σ (σ p ^ j)) {r | r + #s.waiting = j} +
          G(V, p) {G | ∀ t < j + 1,
            ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} := by
  induction j with
  | zero =>
    intro s _
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · simp [he]
    · simp [hne]
  | succ j ih =>
    intro s hd
    rcases s.waiting.eq_empty_or_nonempty with he | hne
    · have h : {G : SimpleGraph V | ∀ t < j + 1,
          ((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting.Nonempty} = ∅ :=
        Set.eq_empty_of_forall_notMem fun G hG ↦ by simpa [he] using hG 0 j.succ_pos
      rw [h, measure_empty]
      exact zero_le
    have hcur : #s.current = 1 := by
      rw [current_eq_singleton_min' (candidates_eq_waiting hne ▸ hne), card_singleton]
    have hslots := slots_eq_card_waiting_sub_one (s := s)
    have hpos := hne.card_pos
    have hcard := card_unseen_add hd
    -- The number of vertices found in the `j` steps after the first one, which finds `r`.
    set g : ℕ → ENNReal := fun r ↦
      Bin(#s.unseen - r, σ (σ p ^ j)) {x | r + x ∈ {y | y + #s.waiting = j + 1}}
    have hg : ∑ N : Finset V, G(V, p) {G | s.discoveries G = N} * g #N =
        Bin(#s.unseen, σ (σ p ^ (j + 1))) {r | r + #s.waiting = j + 1} := by
      rw [sum_binomialRandom_setOf_discoveries_eq_mul, lintegral_binomial_sub_setOf_add_mem,
        symm_symm, pow_succ']
    rw [binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne,
      binomialRandom_setOf_forall_waiting_nonempty_succ p hd hne,
      show Fintype.card V - #s.processed - #s.waiting = #s.unseen by omega, ← hg,
      ← sum_add_distrib]
    refine sum_le_sum fun N _ ↦ ?_
    rcases Set.eq_empty_or_nonempty {G : SimpleGraph V | s.discoveries G = N} with hE | ⟨G₀, rfl⟩
    · simp [hE]
    -- The next state is the step of the exploration of any graph with these discoveries.
    have hnext := ih (s.step G₀) (disjoint_step hd G₀)
    rw [card_step_waiting, card_step_processed hd, hcur, step_def,
      show Fintype.card V - (#s.processed + 1) - (s.slots + #(s.discoveries G₀)) =
        #s.unseen - #(s.discoveries G₀) by omega,
      show {r | r + (s.slots + #(s.discoveries G₀)) = j} =
        {x | #(s.discoveries G₀) + x ∈ {y | y + #s.waiting = j + 1}} by
        ext x; simp only [Set.mem_ofPred_eq]; omega] at hnext
    rw [← mul_add]
    gcongr

end Exploration

variable {V : Type*} [Fintype V]

/-- **The law of the size of a component.** The component of a vertex of `G(V, p)` has exactly `t`
vertices with at most the probability that `Bin(|V| - 1, 1 - (1 - p) ^ t)` takes the value `t - 1`:
`t` steps of the exploration find each of the other vertices with probability
`1 - (1 - p) ^ t`. -/
theorem binomialRandom_componentSize_eq_le_binomial (p : I) (v : V) (t : ℕ) :
    G(V, p) {G | G.componentSize v = t} ≤ Bin(Fintype.card V - 1, σ (σ p ^ t)) {t - 1} := by
  -- The exploration needs a linear order on the vertices; any one will do.
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rcases t.eq_zero_or_pos with rfl | ht
  · simp [componentSize_pos.ne']
  have hdiff : {G : SimpleGraph V | G.componentSize v = t} =
      {G | t ≤ G.componentSize v} \ {G | t + 1 ≤ G.componentSize v} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  rw [hdiff, measure_sdiff (fun G hG ↦ Nat.le_of_succ_le hG)
    (Set.toFinite _).measurableSet.nullMeasurableSet (measure_ne_top _ _), tsub_le_iff_right]
  simp_rw [le_componentSize_iff_forall_waiting_nonempty]
  have h := binomialRandom_setOf_forall_waiting_nonempty_le_add p t ⟨∅, {v}⟩ (by simp)
  have hset : {r | r + 1 = t} = {t - 1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rwa [card_empty, card_singleton, tsub_zero, hset] at h

/-- The optimized Chernoff bound for the lower tail at `t - 1` of a law of mean at least
`ρ (t - α)` is at most `e^(-t I_ρ)`, where `I_ρ = ρ - 1 - log ρ`. -/
private lemma rpow_mul_exp_le_exp_neg {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : ρ * α ≤ 1) {t : ℕ}
    (ht : 0 < t) :
    (ρ * (t - α) / (t - 1 : ℕ)) ^ ((t - 1 : ℕ) : ℝ) * exp ((t - 1 : ℕ) - ρ * (t - α)) ≤
      exp (-(t * (ρ - 1 - log ρ))) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hlog : 0 ≤ log ρ := log_nonneg hρ
  have hαρ : α ≤ ρ⁻¹ := by rwa [← one_div, le_div_iff₀' hρ0]
  rw [Nat.add_sub_cancel]
  push_cast
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [Nat.cast_zero, rpow_zero, one_mul]
    exact exp_le_exp.2 (by linarith)
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hm : 0 < s + 1 - α := by linarith [inv_le_one_of_one_le₀ hρ]
  rw [rpow_def_of_pos (by positivity), ← exp_add, mul_div_assoc,
    log_mul hρ0.ne' (by positivity)]
  refine exp_le_exp.2 ?_
  -- `log y ≤ y - 1` at the ratio `(s + 1 - α) / s`, and `α (ρ - 1) ≤ 1 - ρ⁻¹ ≤ log ρ`.
  have h1 : log ((s + 1 - α) / s) * s ≤ 1 - α :=
    (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by positivity)) hs0.le).trans_eq
      (by field_simp; ring)
  have h2 : α * (ρ - 1) ≤ 1 - ρ⁻¹ :=
    (mul_le_mul_of_nonneg_right hαρ (sub_nonneg.2 hρ)).trans_eq (by field_simp)
  linarith [one_sub_inv_le_log_of_pos hρ0]

/-- By concavity of `x ↦ 1 - e^(-c x)`, a linear lower bound at `α` holds on `[0, α]`. -/
private lemma mul_le_one_sub_exp_neg {ρ α c x : ℝ} (hx0 : 0 ≤ x) (hxα : x ≤ α)
    (h : ρ * α ≤ 1 - exp (-(c * α))) : ρ * x ≤ 1 - exp (-(c * x)) := by
  rcases hx0.eq_or_lt with rfl | hx0
  · simp
  have hα : 0 < α := hx0.trans_le hxα
  have hθ : 0 ≤ x / α := by positivity
  have hconv := convexOn_exp.2 (Set.mem_univ (-(c * α))) (Set.mem_univ 0) hθ
    (sub_nonneg.2 ((div_le_one hα).2 hxα)) (add_sub_cancel _ _)
  have hx : x / α * -(c * α) = -(c * x) := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, hx, exp_zero, mul_one] at hconv
  calc ρ * x = x / α * (ρ * α) := by field_simp
    _ ≤ x / α * (1 - exp (-(c * α))) := by gcongr
    _ ≤ 1 - exp (-(c * x)) := by linarith

/-- **Exponential bound for a component of a given size.** Let `n = |V|`, `ρ ≥ 1` and
`ρ α ≤ 1 - e^(-n p α)`. For every `t ≤ α n`, the component of a vertex of `G(V, p)` has exactly `t`
vertices with probability at most `e^(-t I_ρ)`, where `I_ρ = ρ - 1 - log ρ`. -/
theorem binomialRandom_real_componentSize_eq_le_exp_neg {p : I} {ρ α : ℝ} (hρ : 1 ≤ ρ)
    (h : ρ * α ≤ 1 - exp (-(Fintype.card V * p * α))) (v : V) {t : ℕ}
    (ht : t ≤ α * Fintype.card V) :
    G(V, p).real {G | G.componentSize v = t} ≤ exp (-(t * (ρ - 1 - log ρ))) := by
  rcases t.eq_zero_or_pos with rfl | ht0
  · simp [componentSize_pos.ne']
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hn0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hn
  have hα1 : ρ * α ≤ 1 := h.trans (by linarith [exp_pos (-(Fintype.card V * p * α))])
  have htα : t / (Fintype.card V : ℝ) ≤ α := (div_le_iff₀ hn0).2 ht
  -- A vertex is found with probability at least `ρ t / n`, so the mean is at least `ρ (t - α)`.
  have hq : ρ * (t / Fintype.card V) ≤ (σ (σ p ^ t) : I) := by
    refine (mul_le_one_sub_exp_neg (by positivity) htα h).trans ?_
    rw [coe_symm_eq, Set.Icc.coe_pow, coe_symm_eq]
    have hpow : (1 - (p : ℝ)) ^ t ≤ exp (-(t * p)) := by
      rw [← mul_neg, exp_natCast_mul]
      exact pow_le_pow_left₀ (one_sub_nonneg p) (one_sub_le_exp_neg _) t
    rw [show (Fintype.card V : ℝ) * p * (t / Fintype.card V) = t * p by field_simp]
    linarith
  have hmean : ρ * (t - α) ≤ (Fintype.card V - 1 : ℕ) * ((σ (σ p ^ t) : I) : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
    rw [Nat.cast_pred hn, show ((Fintype.card V : ℝ) - 1) * (ρ * (t / Fintype.card V)) =
      ρ * (t - t / Fintype.card V) by field_simp]
    gcongr
  calc G(V, p).real {G | G.componentSize v = t}
      ≤ Bin(Fintype.card V - 1, σ (σ p ^ t)).real {t - 1} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (binomialRandom_componentSize_eq_le_binomial p v t)
    _ ≤ Bin(Fintype.card V - 1, σ (σ p ^ t)).real {j : ℕ | (j : ℝ) ≤ (t - 1 : ℕ)} :=
        measureReal_mono (by simp)
    _ ≤ (ρ * (t - α) / (t - 1 : ℕ)) ^ ((t - 1 : ℕ) : ℝ) *
          exp ((t - 1 : ℕ) - ρ * (t - α)) := by
        refine binomial_real_le_le_rpow_mul_exp (Nat.cast_nonneg _) ?_ hmean
        rw [Nat.cast_pred ht0]
        nlinarith
    _ ≤ _ := rpow_mul_exp_le_exp_neg hρ hα1 ht0

/-- **Exponential bound for a component of intermediate size.** Let `n = |V|`, `ρ > 1` and
`ρ α ≤ 1 - e^(-n p α)`. The component of a vertex of `G(V, p)` has between `κ` and `α n` vertices
with probability at most `e^(-κ I_ρ) / (1 - e^(-I_ρ))`, where `I_ρ = ρ - 1 - log ρ`. -/
theorem binomialRandom_real_componentSize_mem_Icc_le {p : I} {ρ α : ℝ} (hρ : 1 < ρ)
    (h : ρ * α ≤ 1 - exp (-(Fintype.card V * p * α))) (v : V) (κ : ℝ) :
    G(V, p).real {G | (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)} ≤
      exp (-(κ * (ρ - 1 - log ρ))) / (1 - exp (-(ρ - 1 - log ρ))) := by
  have hI : 0 < ρ - 1 - log ρ :=
    sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hρ) hρ.ne')
  set r := exp (-(ρ - 1 - log ρ))
  have hr1 : r < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hI)
  have hr (t : ℕ) : exp (-(t * (ρ - 1 - log ρ))) = r ^ t := by rw [← mul_neg, exp_natCast_mul]
  rcases lt_or_ge (α * Fintype.card V) 0 with hα | hα
  · have hempty : {G : SimpleGraph V |
        (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hG ↦
        (hα.trans_le (Nat.cast_nonneg (G.componentSize v))).not_ge hG.2
    rw [hempty, measureReal_empty]
    exact div_nonneg (exp_pos _).le (sub_nonneg.2 hr1.le)
  calc G(V, p).real {G | (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)}
      ≤ G(V, p).real (⋃ t ∈ Ico ⌈κ⌉₊ (⌊α * Fintype.card V⌋₊ + 1),
          {G | G.componentSize v = t}) := by
        refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, exists_eq_right', mem_Ico]
        exact ⟨Nat.ceil_le.2 hG.1, Nat.lt_succ_of_le (Nat.le_floor hG.2)⟩
    _ ≤ ∑ t ∈ Ico ⌈κ⌉₊ (⌊α * Fintype.card V⌋₊ + 1), r ^ t := by
        refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
        rw [← hr]
        exact binomialRandom_real_componentSize_eq_le_exp_neg hρ.le h v
          ((Nat.le_floor_iff hα).1 (Nat.lt_succ_iff.1 (mem_Ico.1 ht).2))
    _ ≤ r ^ ⌈κ⌉₊ / (1 - r) := geom_sum_Ico_le_of_lt_one (exp_pos _).le hr1
    _ ≤ _ := by
        rw [← hr]
        have := sub_pos.2 hr1
        gcongr
        exact Nat.le_ceil κ

/-- **No component of intermediate size.** Let `n = |V|`, `ρ > 1` and `ρ α ≤ 1 - e^(-n p α)`. Some
component of `G(V, p)` has between `κ` and `α n` vertices with probability at most
`n e^(-κ I_ρ) / (1 - e^(-I_ρ))`, where `I_ρ = ρ - 1 - log ρ`. -/
theorem binomialRandom_real_exists_componentSize_mem_Icc_le {p : I} {ρ α : ℝ} (hρ : 1 < ρ)
    (h : ρ * α ≤ 1 - exp (-(Fintype.card V * p * α))) (κ : ℝ) :
    G(V, p).real {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)} ≤
      Fintype.card V * (exp (-(κ * (ρ - 1 - log ρ))) / (1 - exp (-(ρ - 1 - log ρ)))) := by
  simp_rw [Set.ofPred_exists]
  calc _ ≤ ∑ v : V, G(V, p).real
          {G | (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : V, exp (-(κ * (ρ - 1 - log ρ))) / (1 - exp (-(ρ - 1 - log ρ))) :=
        sum_le_sum fun v _ ↦ binomialRandom_real_componentSize_mem_Icc_le hρ h v κ
    _ = _ := by simp

/-- **The gap in the component sizes of a supercritical random graph.** Let `1 - ζ = e^(-c ζ)`, let
`α < ζ`, and let the edge probabilities `p n` satisfy `c ≤ n p n` for large `n`. For every `δ` there
is `K > 0` such that the probability that some component of `G(n, p n)` has between `K log n` and
`α n` vertices is `O(n ^ (-δ))`. -/
theorem exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc {c ζ α : ℝ}
    (hζ : 1 - ζ = exp (-(c * ζ))) (hα : α < ζ) {p : ℕ → I}
    (hp : ∀ᶠ n : ℕ in atTop, c ≤ n * (p n : ℝ)) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, p n).real
        {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (K * log n) (α * n)}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  rcases le_or_gt α 0 with hα0 | hα0
  · -- Every component has a vertex, so there is nothing to prove.
    refine ⟨1, one_pos, .of_bound 1 (.of_forall fun n ↦ ?_)⟩
    have hempty : {G : SimpleGraph (Fin n) |
        ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (1 * log n) (α * n)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun G ⟨v, hv⟩ ↦ hv.2.not_gt ?_
      exact (mul_nonpos_of_nonpos_of_nonneg hα0 n.cast_nonneg).trans_lt
        (Nat.cast_pos.2 componentSize_pos)
    rw [hempty, measureReal_empty, norm_zero]
    positivity
  have hα1 := lt_one_sub_exp_neg_mul hα0 hα hζ
  set ρ := (1 - exp (-(c * α))) / α
  have hρ : 1 < ρ := (one_lt_div hα0).2 hα1
  have hρα : ρ * α = 1 - exp (-(c * α)) := div_mul_cancel₀ _ hα0.ne'
  have hI : 0 < ρ - 1 - log ρ :=
    sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hρ) hρ.ne')
  set I₀ := ρ - 1 - log ρ
  have hr : 0 < 1 - exp (-I₀) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hI))
  refine ⟨(1 + |δ|) / I₀, by positivity, .of_bound (1 - exp (-I₀))⁻¹ ?_⟩
  filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have h := binomialRandom_real_exists_componentSize_mem_Icc_le (V := Fin n) (p := p n)
    (α := α) hρ (by rw [hρα, Fintype.card_fin]; gcongr) ((1 + |δ|) / I₀ * log n)
  rw [Fintype.card_fin] at h
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity)]
  refine h.trans ?_
  -- The bound is `n · n ^ (-(1 + |δ|))` up to the constant factor.
  have hexp : exp (-((1 + |δ|) / I₀ * log n * I₀)) = (n : ℝ) ^ (-(1 + |δ|)) := by
    rw [rpow_def_of_pos hn0]
    congr 1
    field_simp
  have hmul : (n : ℝ) * (n : ℝ) ^ (-(1 + |δ|)) = (n : ℝ) ^ (-|δ|) := by
    nth_rw 1 [← rpow_one (n : ℝ)]
    rw [← rpow_add hn0]
    ring_nf
  rw [hexp, ← mul_div_assoc, hmul, div_eq_inv_mul]
  gcongr
  exact le_abs_self δ

end SimpleGraph
