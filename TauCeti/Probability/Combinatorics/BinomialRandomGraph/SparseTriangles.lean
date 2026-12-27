/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Triangles of `G(n, p)` near the threshold `1 / n`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, with mean
`E T = C(n, 3) p³`. This file describes `T` according to the limit of `n p`.

* **At the threshold**, where `n → ∞` and `n p → c`, the mean and the variance of `T` both tend to
  `c³ / 6`, as they would for Poisson laws. With `λ = E T`, the bound
  `2 (1 - e^(-λ)) / λ · (Var T - λ + 2 λ p³)`, which
  `TauCeti.Probability.tvDist_le_of_increasingCoupling` gives for the distance between the law of
  `T` and the Poisson law of mean `λ`, equals `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))`.
  Multiplied by `n`, it tends to `6 c² (1 - e^(-c³ / 6))`, so it is of order `1 / n`.
* **Above the threshold**, where `n p → ∞`, there is a triangle with probability tending to `1`.
  This is the second moment method, with the explicit bound
  `P(T = 0) ≤ Var T / (E T)² ≤ 1 / (C(n, 3) p³) + 9 / (C(n, 2) p)`. The two denominators are the
  mean numbers of triangles and of edges.
* **Below the threshold**, where `n p → 0`, there is no triangle with probability tending to `1`,
  since `P(T > 0) ≤ E T`.

The graphs live on finite vertex types `V i` indexed along any filter.

## Main results

* `SimpleGraph.tendsto_integral_triangleCount_nhds` and
  `SimpleGraph.tendsto_variance_triangleCount_nhds`: the mean and the variance at the threshold;
* `SimpleGraph.tendsto_card_mul_two_mul_one_sub_exp_mul`: the order of the Poisson approximation
  bound at the threshold;
* `SimpleGraph.variance_triangleCount_div_sq_integral_le`: the bound on `Var T / (E T)²`;
* `SimpleGraph.binomialRandom_real_setOf_cliqueFree_three_le` and
  `SimpleGraph.one_sub_le_binomialRandom_real_setOf_cliqueFree_three`: explicit bounds on the
  probability that there is no triangle;
* `SimpleGraph.tendsto_binomialRandom_real_setOf_cliqueFree_three_nhds_zero` and
  `SimpleGraph.tendsto_binomialRandom_real_setOf_cliqueFree_three_nhds_one`: the limits of this
  probability above and below the threshold.

## References

* P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5
  (1960), 17–61, for the threshold.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Theorem 4.15,
  for the Poisson approximation bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

namespace SimpleGraph

/-! ### Bounds for every `n` and `p` -/

section Bounds

variable {V : Type*} [Fintype V] (p : I)

/-- The variance of the number of triangles of `G(V, p)`, divided by the square of the mean, is at
most `1 / (C(n, 3) p³) + 9 / (C(n, 2) p)`, the sum of the inverse mean number of triangles and nine
times the inverse mean number of edges. -/
theorem variance_triangleCount_div_sq_integral_le :
    Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] / (∫ G, (G.triangleCount : ℝ) ∂G(V, p)) ^ 2 ≤
      1 / ((Fintype.card V).choose 3 * (p : ℝ) ^ 3) + 9 / ((Fintype.card V).choose 2 * p) := by
  rw [variance_triangleCount, integral_triangleCount]
  set n := Fintype.card V
  have hp₀ : 0 ≤ (p : ℝ) := nonneg p
  rcases eq_or_ne ((n.choose 3 : ℝ) * (p : ℝ) ^ 3) 0 with h | h
  · rw [h]
    simp only [zero_mul, zero_div, div_zero, zero_add]
    positivity
  have hp : 0 < (p : ℝ) := hp₀.lt_of_ne' fun h' ↦ h (by simp [h'])
  have hn : 3 ≤ n := not_lt.1 fun h' ↦ h (by simp [Nat.choose_eq_zero_of_lt h'])
  have hc₂ : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have hc₃ : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- `3 C(n, 3) = (n - 2) C(n, 2)`
  have hsucc : (n.choose 3 : ℝ) * 3 = n.choose 2 * (n - 2) := by
    have h' : ((n.choose 3 * 3 : ℕ) : ℝ) = (n.choose 2 * (n - 2) : ℕ) :=
      congrArg _ (Nat.choose_succ_right_eq n 2)
    simpa [Nat.cast_sub (by omega : 2 ≤ n)] using h'
  rw [sq ((n.choose 3 : ℝ) * (p : ℝ) ^ 3), mul_div_mul_left _ _ h, ← sub_le_iff_le_add', ← sub_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  -- `3 (n - 3) (1 - p) C(n, 2) ≤ 3 (n - 2) C(n, 2) = 9 C(n, 3)`
  have h₁ : (n - 3) * (1 - (p : ℝ)) ≤ n - 2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3 * (n.choose 2 : ℝ) * (p : ℝ) ^ 3)
  have h₃ : 0 ≤ (p : ℝ) ^ 3 * (n.choose 2 * p) := by positivity
  linear_combination h₂ + h₃ - 3 * (p : ℝ) ^ 3 * hsucc

/-- **The second moment method for triangles.** The probability that `G(V, p)` has no triangle is at
most `1 / (C(n, 3) p³) + 9 / (C(n, 2) p)`, if `n ≥ 2` and `p ≠ 0`. -/
theorem binomialRandom_real_setOf_cliqueFree_three_le [Nontrivial V] (hp : p ≠ 0) :
    G(V, p).real {G | G.CliqueFree 3} ≤
      1 / ((Fintype.card V).choose 3 * (p : ℝ) ^ 3) + 9 / ((Fintype.card V).choose 2 * p) := by
  have hp₀ : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rcases hcard.eq_or_lt with hn | hn
  · -- on two vertices the second term is at least `1`
    refine measureReal_le_one.trans ?_
    rw [← hn, Nat.choose_self, Nat.choose_eq_zero_of_lt (by norm_num), Nat.cast_zero, zero_mul,
      div_zero, zero_add, Nat.cast_one, one_mul, le_div_iff₀ hp₀]
    linarith [le_one p]
  refine le_trans ?_ (variance_triangleCount_div_sq_integral_le p)
  have hμ : 0 < ∫ G, (G.triangleCount : ℝ) ∂G(V, p) := by
    rw [integral_triangleCount]
    have : 0 < (Fintype.card V).choose 3 := Nat.choose_pos hn
    positivity
  -- Chebyshev's inequality, since `|T - E T| = E T` when `T = 0`
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    ((measure_mono fun G hG ↦ ?_).trans (meas_ge_le_variance_div_sq .of_discrete hμ))
  rw [Set.mem_ofPred_eq, triangleCount_eq_zero_iff.2 hG, Nat.cast_zero, zero_sub, abs_neg]
  exact le_abs_self _

/-- **The first moment method for triangles.** The probability that `G(V, p)` has no triangle is at
least `1 - C(n, 3) p³`. -/
theorem one_sub_le_binomialRandom_real_setOf_cliqueFree_three :
    1 - (Fintype.card V).choose 3 * (p : ℝ) ^ 3 ≤ G(V, p).real {G | G.CliqueFree 3} := by
  -- Markov's inequality
  have key := mul_meas_ge_le_integral_of_nonneg (μ := G(V, p))
    (f := fun G : SimpleGraph V ↦ (G.triangleCount : ℝ)) (.of_forall fun G ↦ Nat.cast_nonneg _)
    .of_finite 1
  have hset : {G : SimpleGraph V | (1 : ℝ) ≤ G.triangleCount} = {G | G.CliqueFree 3}ᶜ := by
    ext G
    simp [Nat.one_le_iff_ne_zero]
  rw [one_mul, integral_triangleCount, hset, probReal_compl_eq_one_sub .of_discrete] at key
  linarith

end Bounds

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-! ### At the threshold -/

section Threshold

variable {c : ℝ} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
  (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c))

include hV h

/-- If `n → ∞` and `n p` converges, then `p → 0`. -/
private theorem tendsto_coe_nhds_zero : Tendsto (fun i ↦ (p i : ℝ)) l (𝓝 0) := by
  refine (h.div_atTop (tendsto_natCast_atTop_atTop.comp hV)).congr' ?_
  filter_upwards [hV.eventually_ne_atTop 0] with i hi
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hi)

/-- **The mean number of triangles at the threshold.** If `n → ∞` and `n p → c`, the mean number of
triangles of `G(V, p)` tends to `c³ / 6`. -/
theorem tendsto_integral_triangleCount_nhds :
    Tendsto (fun i ↦ ∫ G, (G.triangleCount : ℝ) ∂G(V i, p i)) l (𝓝 (c ^ 3 / 6)) := by
  have hlim := TauCeti.tendsto_choose_div_pow_of_tendsto_div (a := fun i ↦ Fintype.card (V i))
    (b := fun i ↦ (p i : ℝ)⁻¹) (by simpa using h) (by simpa using tendsto_coe_nhds_zero hV h) 3
  simpa [integral_triangleCount, Nat.factorial] using hlim

/-- **The variance of the number of triangles at the threshold.** If `n → ∞` and `n p → c`, the
variance of the number of triangles of `G(V, p)` tends to `c³ / 6`, the limit of the mean. -/
theorem tendsto_variance_triangleCount_nhds :
    Tendsto (fun i ↦ Var[fun G ↦ (G.triangleCount : ℝ); G(V i, p i)]) l (𝓝 (c ^ 3 / 6)) := by
  have hp := tendsto_coe_nhds_zero hV h
  -- `3 (n - 3) p² (1 - p) = 3 (n p - 3 p) p (1 - p)`
  have hlim := (tendsto_integral_triangleCount_nhds hV h).mul
    (((hp.pow 3).const_sub 1).add ((((h.sub (hp.const_mul 3)).const_mul 3).mul hp).mul
      (hp.const_sub 1)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, add_zero,
    mul_one] at hlim
  refine hlim.congr fun i ↦ ?_
  rw [variance_triangleCount, integral_triangleCount]
  ring

/-- **The Poisson approximation bound at the threshold is of order `1 / n`.** For the number `T` of
triangles of `G(V, p)`, with mean `λ = C(n, 3) p³`, the quantity
`2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` is the bound
`2 (1 - e^(-λ)) / λ · (Var T - λ + 2 λ p³)` of
`TauCeti.Probability.tvDist_le_of_increasingCoupling`. If `n → ∞` and `n p → c`, its product with
`n` tends to `6 c² (1 - e^(-c³ / 6))`. -/
theorem tendsto_card_mul_two_mul_one_sub_exp_mul :
    Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) *
      (2 * (1 - Real.exp (-((Fintype.card (V i)).choose 3 * (p i : ℝ) ^ 3))) *
        ((p i : ℝ) ^ 3 + 3 * ((Fintype.card (V i) : ℝ) - 3) * (p i : ℝ) ^ 2 * (1 - p i)))) l
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) := by
  have hp := tendsto_coe_nhds_zero hV h
  have hμ := tendsto_integral_triangleCount_nhds hV h
  simp only [integral_triangleCount] at hμ
  -- `n (p³ + 3 (n - 3) p² (1 - p)) = n p · p² + 3 n p (n p - 3 p) (1 - p)`
  have hlim := (((hμ.neg.rexp).const_sub 1).const_mul 2).mul ((h.mul (hp.pow 2)).add
    (((h.const_mul 3).mul (h.sub (hp.const_mul 3))).mul (hp.const_sub 1)))
  refine (hlim.congr fun i ↦ by ring).trans_eq ?_
  congr 1
  ring

end Threshold

/-! ### Away from the threshold -/

/-- **Above the threshold there are triangles.** If `n p → ∞`, which forces `n → ∞`, the probability
that `G(V, p)` has no triangle tends to `0`. -/
theorem tendsto_binomialRandom_real_setOf_cliqueFree_three_nhds_zero
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l atTop) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.CliqueFree 3}) l (𝓝 0) := by
  have hchoose {k : ℕ} (hk : k ≠ 0) := TauCeti.tendsto_choose_mul_pow_atTop_of_tendsto_mul
    (.of_forall fun i ↦ nonneg (p i)) (.of_forall fun i ↦ le_one (p i)) h hk
  -- the mean number of edges is at least `C(n, 2) p²`
  have hedges : Tendsto (fun i ↦ ((Fintype.card (V i)).choose 2 : ℝ) * p i) l atTop :=
    tendsto_atTop_mono (fun i ↦ mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (nonneg (p i)) (le_one (p i)) two_ne_zero) (Nat.cast_nonneg _))
      (hchoose two_ne_zero)
  have hlim := ((hchoose three_ne_zero).const_div_atTop 1).add (hedges.const_div_atTop 9)
  rw [add_zero] at hlim
  refine squeeze_zero' (.of_forall fun i ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [h.eventually_gt_atTop 1] with i hi
  have hn : (1 : ℝ) < Fintype.card (V i) :=
    hi.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (le_one (p i)))
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 (by exact_mod_cast hn)
  refine binomialRandom_real_setOf_cliqueFree_three_le (p i) fun h0 ↦ ?_
  norm_num [h0] at hi

/-- **Below the threshold there are no triangles.** If `n p → 0`, the probability that `G(V, p)` has
no triangle tends to `1`. -/
theorem tendsto_binomialRandom_real_setOf_cliqueFree_three_nhds_one
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 0)) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.CliqueFree 3}) l (𝓝 1) := by
  have hlim := ((h.pow 3).div_const (Nat.factorial 3 : ℝ)).const_sub 1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun i ↦ ?_)
    fun i ↦ measureReal_le_one
  refine le_trans ?_ (one_sub_le_binomialRandom_real_setOf_cliqueFree_three (p i))
  -- `C(n, 3) p³ ≤ (n p)³ / 3!`
  rw [mul_pow, mul_div_right_comm]
  have := nonneg (p i)
  gcongr
  exact Nat.choose_le_pow_div 3 _

end SimpleGraph
