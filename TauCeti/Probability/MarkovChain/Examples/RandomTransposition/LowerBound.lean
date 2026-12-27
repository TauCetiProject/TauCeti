/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.EmptyBoxes
import TauCeti.Probability.Distributions.Uniform.Permutation
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# A lower bound for the mixing time of random transpositions

After `t` steps, the random transposition shuffle of `n` cards has exchanged the cards at `2 t`
independent uniform positions, two at each step. A card at a position that was never chosen is
still in place. The number of such untouched cards is the number of empty bins when `2 t` balls are
thrown into `n` bins, which has mean `m = n (1 - 1/n) ^ (2 t)` and variance at most `m`
(`TauCeti.Probability.integral_card_emptyBoxes`,
`TauCeti.Probability.variance_card_emptyBoxes_le`). By Chebyshev's inequality, the permutation after
`t` steps has at least `m / 2` fixed points except with probability at most `4 / m`. A uniform
permutation has one fixed point on average, so by Markov's inequality it has at least `m / 2` fixed
points with probability at most `2 / m`. The event of having at least `m / 2` fixed points
therefore shows that the distance to stationarity `d(t)` is at least `1 - 6 / m`.

The mean `m` stays large while `t` is smaller than `((n - 1) / 2) log n` by a bounded multiple of
`n`, so the mixing time `t_mix(ε)` is at least `((n - 1) / 2) log ((1 - ε) n / 6)`. This is the
lower side of the cutoff of the random transposition shuffle at `(1/2) n log n`.

## Main results

* `TauCeti.Probability.hasLaw_prod_swap_mconvolutionPower`: the product of the transpositions of `t`
  independent uniform pairs of positions has law the `t`-th convolution power of
  `TauCeti.Probability.randomTransposition n`.
* `TauCeti.Probability.one_sub_six_div_le_tvToStationary_randomTransposition`: for `n ≥ 2`,
  `d(t) ≥ 1 - 6 / (n (1 - 1/n) ^ (2 t))`.
* `TauCeti.Probability.ceil_le_mixingTime_randomTransposition`: for `ε < 1`,
  `⌈((n - 1) / 2) log ((1 - ε) n / 6)⌉₊ ≤ t_mix(ε)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 7.13 and Proposition 8.4.
-/

public section

open Equiv Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {n : ℕ} [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- **The random transposition shuffle as a product of transpositions.** If `w` is a uniform
sequence of `t` pairs of positions, the product of the transpositions of these pairs has law the
`t`-th convolution power of the law of a random transposition: it is the position at time `t` of
the random transposition walk started at the identity. -/
theorem hasLaw_prod_swap_mconvolutionPower [NeZero n] (t : ℕ) :
    HasLaw (fun w : Fin t → Fin n × Fin n ↦ (List.ofFn fun s ↦ swap (w s).1 (w s).2).prod)
      ((randomTransposition n).mconvolutionPower t) (uniformOn Set.univ) := by
  rw [uniformOn_univ_pi]
  have hind : iIndepFun (fun s (w : Fin t → Fin n × Fin n) ↦ swap (w s).1 (w s).2)
      (Measure.pi fun _ ↦ uniformOn Set.univ) :=
    iIndepFun_pi (X := fun _ (p : Fin n × Fin n) ↦ swap p.1 p.2) fun _ ↦ .of_discrete
  refine hind.hasLaw_prod_ofFn_mconvolutionPower fun s ↦ ⟨.of_discrete, ?_⟩
  have heval :=
    (measurePreserving_eval (fun _ : Fin t ↦ uniformOn (Set.univ : Set (Fin n × Fin n))) s).map_eq
  rw [randomTransposition_def]
  conv_rhs => rw [← heval, Measure.map_map .of_discrete .of_discrete]
  rfl

omit [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] in
/-- A card at a position chosen by none of the transpositions is fixed by their product. -/
private theorem prod_swap_apply_of_forall_ne {t : ℕ} {u v : Fin t → Fin n} {a : Fin n}
    (ha : ∀ s, u s ≠ a ∧ v s ≠ a) :
    (List.ofFn fun s ↦ swap (u s) (v s)).prod a = a := by
  have hmem : (List.ofFn fun s ↦ swap (u s) (v s)).prod ∈
      MulAction.stabilizer (Perm (Fin n)) a :=
    Subgroup.list_prod_mem _ <| List.forall_mem_ofFn_iff.2 fun s ↦ by
      simpa [MulAction.mem_stabilizer_iff, Perm.smul_def] using
        swap_apply_of_ne_of_ne (ha s).1.symm (ha s).2.symm
  simpa [MulAction.mem_stabilizer_iff, Perm.smul_def] using hmem

/-- After `t` steps of the random transposition shuffle of `n` cards, fewer than `m / 2` cards
are fixed with probability at most `4 / m`, where `m = n (1 - 1/n) ^ (2 t)` is the mean number of
untouched cards. -/
private theorem measureReal_card_fixedPoints_lt_le (t : ℕ) :
    ((randomTransposition n).mconvolutionPower t).real
        {σ | (#{x | σ x = x} : ℝ) < n * (1 - 1 / n : ℝ) ^ (2 * t) / 2} ≤
      4 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) := by
  set m : ℝ := n * (1 - 1 / n : ℝ) ^ (2 * t)
  -- If `m = 0`, which happens for `n ≤ 1` and `t ≥ 1`, both sides are `0`.
  rcases (show 0 ≤ m by simp only [m, pow_mul]; positivity).eq_or_lt with hm0 | hm0
  · simp [← hm0, not_lt.2 (Nat.cast_nonneg _)]
  have : NeZero n := ⟨by rintro rfl; simp [m] at hm0⟩
  -- The `2 t` positions chosen by the `t` transpositions are the balls thrown into the `n` bins.
  let e : (Fin t → Fin n × Fin n) ≃ (Fin t ⊕ Fin t → Fin n) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  -- The pair chosen at step `s` consists of the balls `inl s` and `inr s`.
  have he (x : Fin t ⊕ Fin t → Fin n) (s : Fin t) : e.symm x s = (x (.inl s), x (.inr s)) := by
    simp [e]
  set Q : Measure (Fin t ⊕ Fin t → Fin n) := uniformOn Set.univ
  set R : (Fin t ⊕ Fin t → Fin n) → ℝ := fun x ↦ #{a | ∀ i, x i ≠ a}
  set W : (Fin t ⊕ Fin t → Fin n) → Perm (Fin n) :=
    fun x ↦ (List.ofFn fun s ↦ swap (x (.inl s)) (x (.inr s))).prod
  have hW : HasLaw W ((randomTransposition n).mconvolutionPower t) Q := by
    have h := (hasLaw_prod_swap_mconvolutionPower (n := n) t).comp
      ⟨.of_discrete, e.symm.map_uniformOn_univ⟩
    simpa only [Function.comp_def, he] using h
  have hR : Q[R] = m := by
    simp only [Q, R, integral_card_emptyBoxes, Fintype.card_sum, Fintype.card_fin, two_mul, m]
  have hRV : Var[R; Q] ≤ m := by
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul, m] using
      variance_card_emptyBoxes_le (α := Fin t ⊕ Fin t) (β := Fin n)
  -- Chebyshev's inequality for the number of untouched cards.
  have hcheb : Q.real {x | m / 2 ≤ |R x - Q[R]|} ≤ 4 / m := by
    have := meas_ge_le_variance_div_sq (μ := Q) (X := R) .of_discrete (half_pos hm0)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) this).trans ?_
    rw [div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  -- If fewer than `m / 2` cards are fixed, fewer than `m / 2` are untouched.
  have hsub : W ⁻¹' {σ | (#{x | σ x = x} : ℝ) < m / 2} ⊆ {x | m / 2 ≤ |R x - Q[R]|} :=
    fun x hx ↦ by
      have hle : R x ≤ #{a | W x a = a} :=
        Nat.cast_le.2 <| card_le_card fun a ha ↦ by
          simp only [mem_filter_univ] at ha ⊢
          exact prod_swap_apply_of_forall_ne fun s ↦ ⟨ha (.inl s), ha (.inr s)⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
      rw [Set.mem_ofPred_eq, hR, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
  rw [← hW.map_eq, map_measureReal_apply .of_discrete .of_discrete]
  exact (measureReal_mono hsub).trans hcheb

/-- **Lower bound for random transpositions through the fixed points.** For `n ≥ 2` cards, the
distance to stationarity of the random transposition shuffle after `t` steps satisfies
`d(t) ≥ 1 - 6 / (n (1 - 1/n) ^ (2 t))`. -/
theorem one_sub_six_div_le_tvToStationary_randomTransposition (hn : 2 ≤ n) (t : ℕ) :
    1 - 6 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) ≤
      (randomTransposition n).multiplicativeWalk.tvToStationary
        (Measure.uniformOfFinset Finset.univ) t := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set m : ℝ := n * (1 - 1 / n : ℝ) ^ (2 * t)
  have hm0 : 0 < m :=
    mul_pos (by linarith) (pow_pos (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))) _)
  set ν := (randomTransposition n).mconvolutionPower t
  set U : Measure (Perm (Fin n)) := uniformOn Set.univ
  have hU : Measure.uniformOfFinset Finset.univ = U := by
    rw [← uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  rw [Measure.tvToStationary_multiplicativeWalk, hU]
  -- The permutations with at least `m / 2` fixed points.
  set A : Set (Perm (Fin n)) := {σ | m / 2 ≤ (#{x | σ x = x} : ℝ)}
  -- Under the uniform law, by Markov's inequality, since the mean number of fixed points is `1`.
  have hUA : U.real A ≤ 2 / m := by
    have := mul_meas_ge_le_integral_of_nonneg (μ := U)
      (f := fun σ : Perm (Fin n) ↦ (#{x | σ x = x} : ℝ)) (.of_forall fun σ ↦ by positivity)
      Integrable.of_finite (m / 2)
    rw [integral_card_fixedPoints_uniformOn_perm] at this
    rw [le_div_iff₀ hm0]
    linarith
  -- Under the law after `t` steps, through the untouched cards.
  have hνA : 1 - 4 / m ≤ ν.real A := by
    have hAc : Aᶜ = {σ | (#{x | σ x = x} : ℝ) < m / 2} := by
      ext σ
      simp [A]
    have := measureReal_card_fixedPoints_lt_le (n := n) t
    rw [← hAc, measureReal_compl .of_discrete, probReal_univ] at this
    linarith
  have htv := (abs_le.1 (abs_measureReal_sub_le_tvDist_div_two (μ := ν) (ν := U) (by simp) A)).2
  have : 6 / m = 4 / m + 2 / m := by ring
  linarith

omit [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] in
/-- For `n ≤ 1` the time `((n - 1) / 2) log ((1 - ε) n / 6)` is `0`, so no time is before it. -/
private theorem two_le_of_lt_mul_log {ε : ℝ} {t : ℕ}
    (ht : (t : ℝ) < (n - 1) / 2 * Real.log ((1 - ε) * n / 6)) : 2 ≤ n := by
  by_contra h
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals norm_num at ht; linarith [t.cast_nonneg (α := ℝ)]

omit [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] in
/-- Before time `((n - 1) / 2) log ((1 - ε) n / 6)`, the mean number `n (1 - 1/n) ^ (2 t)` of
untouched cards exceeds `6 / (1 - ε)`. -/
private theorem six_div_lt_one_sub {ε : ℝ} (hε : ε < 1) {t : ℕ}
    (ht : (t : ℝ) < (n - 1) / 2 * Real.log ((1 - ε) * n / 6)) :
    6 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) < 1 - ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast two_le_of_lt_mul_log ht
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hε' : 0 < 1 - ε := by linarith
  have hq : 0 < 1 - 1 / (n : ℝ) := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  -- `log (1 - 1/n) ≥ 1 - (1 - 1/n)⁻¹ = -1/(n - 1)`.
  have hbase : -(1 / (n - 1)) ≤ Real.log (1 - 1 / n) := by
    have h1 : (1 : ℝ) - (1 - 1 / (n : ℝ))⁻¹ = -(1 / (n - 1)) := by field_simp; ring
    exact h1 ▸ Real.one_sub_inv_le_log_of_pos hq
  have hexp : Real.log (6 / (1 - ε)) < Real.log (n * (1 - 1 / n : ℝ) ^ (2 * t)) := by
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hq.ne'), Real.log_pow,
      Real.log_div (by norm_num) hε'.ne']
    have h2 : Real.log ((1 - ε) * n / 6) = Real.log (1 - ε) + Real.log n - Real.log 6 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hε'.ne' (by positivity)]
    have h3 : 2 * (t : ℝ) * (1 / (n - 1)) < Real.log ((1 - ε) * n / 6) := by
      rw [mul_one_div, div_lt_iff₀ hn1]
      nlinarith
    push_cast
    nlinarith
  have hm := (Real.log_lt_log_iff (by positivity) (by positivity)).1 hexp
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε'] at hm
  linarith

variable (n) in
/-- **Lower bound for the mixing time of random transpositions.** For `ε < 1`, the mixing time of
the random transposition shuffle of `n` cards is at least `((n - 1) / 2) log ((1 - ε) n / 6)`. No
lower bound on `ε` is needed, and for `n ≤ 1` the bound is `0`. -/
theorem ceil_le_mixingTime_randomTransposition {ε : ℝ} (hε : ε < 1) :
    (⌈(n - 1 : ℝ) / 2 * Real.log ((1 - ε) * n / 6)⌉₊ : ℕ∞) ≤
      (randomTransposition n).multiplicativeWalk.mixingTime
        (Measure.uniformOfFinset Finset.univ) ε := by
  rw [Kernel.mixingTime_def]
  refine le_iInf₂ fun t ht ↦ Nat.cast_le.2 (Nat.ceil_le.2 ?_)
  by_contra! hlt
  linarith [one_sub_six_div_le_tvToStationary_randomTransposition (two_le_of_lt_mul_log hlt) t,
    six_div_lt_one_sub hε hlt]

end TauCeti.Probability
