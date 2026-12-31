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
import Mathlib.Order.Interval.Finset.Floor
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Binomial.Chernoff

/-!
# Components of intermediate size in a supercritical binomial random graph

Let `n = |V|`. The probability that the component of a vertex `v` of `G(V, p)` has exactly `t`
vertices is at most a binomial mass (`SimpleGraph.binomialRandom_componentSize_eq_le_binomial`):

  `P(componentSize G v = t) ≤ P(Bin(n - 1, 1 - (1 - p) ^ t) = t - 1)`.

If `ρ α ≤ 1 - e^(-n p α)`, then for `t ≤ α n` the mean of this binomial law is at least `ρ (t - α)`.
Such a `ρ > 1` exists in the supercritical regime when `α > 0` is below the asymptotic density `ζ`
of the giant component. The value `t - 1` then lies in the lower tail of the binomial law, and
Chernoff's bound gives, for `ρ ≥ 1`,

  `P(componentSize G v = t) ≤ e^(-t I_ρ)` for every `t ≤ α n`, with `I_ρ = ρ - 1 - log ρ`.

Summing over `t` and over the vertices shows that there is a gap in the component sizes: if
`1 - ζ = e^(-c ζ)`, `α < ζ` and `n p_n ≥ c`, then, up to a probability `O(n ^ (-δ))`, no component
of `G(n, p_n)` has between `K log n` and `α n` vertices. This is what separates the giant component
from all the others.

## Main results

* `SimpleGraph.binomialRandom_real_componentSize_eq_le_exp_neg`: the exponential bound for a single
  size.
* `SimpleGraph.binomialRandom_real_componentSize_mem_Icc_le`: the exponential bound for the
  component of a vertex to have between `κ` and `α n` vertices.
* `SimpleGraph.binomialRandom_real_exists_componentSize_mem_Icc_le`: the same for some component.
* `SimpleGraph.exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc`: the gap in the
  component sizes of `G(n, p_n)`.
* `SimpleGraph.exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc_of_tendsto`: the same
  gap when `n p_n` converges to `c`, from either side.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.4: Proposition 4.12 and Corollary 4.13.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real unitInterval
  TauCeti.Probability
open scoped Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V]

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
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hle : ((t - 1 : ℕ) : ℝ) ≤ ρ * (t - α) := by
    rw [Nat.cast_pred ht0]
    nlinarith
  -- The success probability of the binomial law is at least `ρ t / n`, so its mean is at least
  -- `ρ (t - α)`.
  have hq : ρ * (t / Fintype.card V) ≤ (σ (σ p ^ t) : I) := by
    refine (mul_le_one_sub_exp_neg_mul (by positivity) htα h).trans ?_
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
    _ ≤ (ρ * (t - α) / (t - 1 : ℕ)) ^ ((t - 1 : ℕ) : ℝ) * exp ((t - 1 : ℕ) - ρ * (t - α)) :=
        binomial_real_le_le_rpow_mul_exp (Nat.cast_nonneg _) hle hmean
    -- Compare the optimized Chernoff bound with the one at the parameter `-log ρ`.
    _ ≤ exp (- -log ρ * (t - 1 : ℕ)) * exp (ρ * (t - α) * (exp (-log ρ) - 1)) :=
        rpow_mul_exp_le_exp_neg_mul_mul_exp ((Nat.cast_nonneg _).trans hle) (Nat.cast_nonneg _) _
    _ ≤ exp (-(t * (ρ - 1 - log ρ))) := by
        have hlog := mul_le_mul_of_nonneg_right hα1 (sub_nonneg.2 (inv_le_one_of_one_le₀ hρ))
        rw [show ρ * α * (1 - ρ⁻¹) = α * (ρ - 1) by field_simp] at hlog
        rw [exp_neg, exp_log hρ0, ← exp_add, exp_le_exp, Nat.cast_pred ht0,
          show ρ * (t - α) * (ρ⁻¹ - 1) = (t - α) * (1 - ρ) by field_simp]
        linarith [one_sub_inv_le_log_of_pos hρ0]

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
  have hpre : {G : SimpleGraph V | (G.componentSize v : ℝ) ∈ Set.Icc κ (α * Fintype.card V)} =
      (fun G ↦ G.componentSize v) ⁻¹' Ico ⌈κ⌉₊ (⌊α * Fintype.card V⌋₊ + 1) := by
    simp_rw [Nat.cast_mem_Icc_iff hα, ← Ico_add_one_right_eq_Icc]
    rfl
  rw [hpre, ← sum_measureReal_preimage_singleton _ fun _ _ ↦ (Set.toFinite _).measurableSet]
  calc _ ≤ ∑ t ∈ Ico ⌈κ⌉₊ (⌊α * Fintype.card V⌋₊ + 1), r ^ t := by
        refine sum_le_sum fun t ht ↦ ?_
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
  exact G(V, p).measureReal_iUnion_fintype_le_card_mul fun v ↦
    binomialRandom_real_componentSize_mem_Icc_le hρ h v κ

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
  have hα1 := lt_one_sub_exp_neg_mul hα0 hα (by linarith)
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

/-- **The gap in the component sizes when `n p_n` converges.** Let `ζ > 0` solve `1 - ζ = e^(-c ζ)`,
let `α < ζ`, and let `n p n` converge to `c`, from either side. For every `δ` there is `K > 0` such
that the probability that some component of `G(n, p n)` has between `K log n` and `α n` vertices is
`O(n ^ (-δ))`. -/
theorem exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc_of_tendsto {c ζ α : ℝ}
    (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ))) (hα : α < ζ) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ (fun n : ℕ ↦ G(Fin n, p n).real
        {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (K * log n) (α * n)}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨β, hβ, hβζ⟩ := exists_between (max_lt hα hζ0)
  obtain ⟨hαβ, hβ0⟩ := max_lt_iff.1 hβ
  have hlt := lt_one_sub_exp_neg_mul hβ0 hβζ (by linarith)
  have hβ1 : 0 < 1 - β := (exp_pos (-(c * β))).trans (by linarith)
  -- The number `c' < c` whose root is `β` is a lower bound for `n p n` when `n` is large.
  refine exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc (c := -log (1 - β) / β)
    (by rw [div_mul_cancel₀ _ hβ0.ne', neg_neg, exp_log hβ1]) hαβ ?_ δ
  refine (hp.eventually_const_lt ?_).mono fun _ ↦ le_of_lt
  rw [div_lt_iff₀ hβ0, neg_lt, lt_log_iff_exp_lt hβ1]
  linarith

end SimpleGraph
