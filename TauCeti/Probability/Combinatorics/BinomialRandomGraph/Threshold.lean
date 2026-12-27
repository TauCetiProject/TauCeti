/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import TauCeti.Analysis.SpecificLimits.LogThreshold
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet
import TauCeti.Probability.Moments.PaleyZygmund

/-!
# Isolated vertices of `G(n, p)` near the threshold `log n / n`

Let `W` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n` vertices.
Its mean `n (1 - p) ^ (n - 1)` passes from `∞` to `0` as `p` crosses `log n / n`, the threshold for
connectivity. This file describes `W` as `n → ∞`, according to the limit of `n p - log n`.

* **Inside the window**, where `n p - log n → c`, that is `p = (log n + c + o(1)) / n`, the mean and
  the variance of `W` both tend to `e^(-c)`, as they would for Poisson laws. The size-bias coupling
  that compares `W` with a Poisson variable takes for `Wˢ` the number of isolated vertices after the
  edges at a fixed vertex are erased. Its error `E|W + 1 - Wˢ|` is asymptotic to
  `e^(-c) log n / n`.
* **Below the window**, where `n p - log n → -∞`, there is an isolated vertex with probability
  tending to `1`. The variance is small compared with the square of the mean, and this is the second
  moment method.
* **Above the window**, where `n p - log n → ∞`, there is no isolated vertex with probability
  tending to `1`, since the mean tends to `0`.

The graphs live on finite vertex types `V i` indexed along any filter. For `V n = Fin n`, the
statements outside the window are also given at the times `TauCeti.RandomGraph.logTime a b n`, which
are `(a log n + b) / n` clipped to `[0, 1]`.

## Main results

* `SimpleGraph.tendsto_integral_isolatedCount_nhds_exp_neg` and
  `SimpleGraph.tendsto_variance_isolatedCount_nhds_exp_neg`: the mean and the variance inside
  the window;
* `SimpleGraph.isEquivalent_integral_abs_isolatedCount_add_one_sub`: the error of the size-bias
  coupling inside the window, and
  `SimpleGraph.isEquivalent_two_mul_one_sub_exp_mul_integral_abs_isolatedCount`: the resulting
  bound `2 (1 - e^(-λ)) E|W + 1 - Wˢ|` of `TauCeti.Probability.tvDist_le_of_sizeBias`, with `λ` the
  mean of `W`;
* `SimpleGraph.tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one`: isolated vertices
  exist below the window;
* `SimpleGraph.tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_zero`: they do not above it;
* `SimpleGraph.tendsto_binomialRandom_logTime_real_setOf_isolatedCount_pos_nhds_one` and
  `SimpleGraph.tendsto_binomialRandom_logTime_real_setOf_isolatedCount_pos_nhds_zero`: the cases
  `p = (a log n + b) / n` with `a < 1` and with `1 < a`.

## References

* P. Erdős and A. Rényi, *On random graphs I*, Publicationes Mathematicae Debrecen 6 (1959),
  290–297.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 4.5 and
  Proposition 4.13, for the size-bias coupling.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real TauCeti.RandomGraph unitInterval
open scoped Topology

namespace SimpleGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-! ### Inside the window -/

section Window

variable {c : ℝ} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
  (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l (𝓝 c))

include hV h

/-- **The mean number of isolated vertices in the window.** If `n → ∞` and `n p - log n → c`, the
mean number of isolated vertices of `G(V, p)` tends to `e^(-c)`. -/
theorem tendsto_integral_isolatedCount_nhds_exp_neg :
    Tendsto (fun i ↦ ∫ G, (G.isolatedCount : ℝ) ∂G(V i, p i)) l (𝓝 (exp (-c))) := by
  simp_rw [integral_isolatedCount]
  exact tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 1

/-- **The variance of the number of isolated vertices in the window.** If `n → ∞` and
`n p - log n → c`, the variance of the number of isolated vertices of `G(V, p)` tends to `e^(-c)`,
the limit of the mean. -/
theorem tendsto_variance_isolatedCount_nhds_exp_neg :
    Tendsto (fun i ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]) l (𝓝 (exp (-c))) := by
  have hp := tendsto_zero_of_tendsto_natCast_mul_sub_log hV h
  have h1 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 1
  have h2 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 2
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hV)
  -- `Var W = μ (1 + (p - 1 / n) (n (1 - p) ^ (n - 2)))`
  have hlim := h1.mul (((hp.sub hinv).mul h2).const_add 1)
  simp only [sub_zero, zero_mul, add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hV.eventually_ge_atTop 2] with i hi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  have hn : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
  rw [variance_isolatedCount, Function.comp_apply, Function.comp_apply]
  field_simp

/-- **The error of the size-bias coupling in the window.** Let `W` be the number of isolated
vertices of `G(V, p)` and `Wˢ` the number of isolated vertices once the edges at a fixed vertex are
erased. If `n → ∞` and `n p - log n → c`, then `E|W + 1 - Wˢ|` is asymptotic to
`e^(-c) log n / n`. -/
theorem isEquivalent_integral_abs_isolatedCount_add_one_sub (v : ∀ i, V i) :
    (fun i ↦ ∫ G, |(G.isolatedCount : ℝ) + 1 - (G.deleteIncidenceSet (v i)).isolatedCount|
        ∂G(V i, p i)) ~[l]
      fun i ↦ exp (-c) * (log (Fintype.card (V i)) / Fintype.card (V i)) := by
  have hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  have hlog := tendsto_log_atTop.comp hn
  have hp := tendsto_zero_of_tendsto_natCast_mul_sub_log hV h
  have h1 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 1
  have h2 := tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 2
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [hn.eventually_gt_atTop 1] with i hi
    have := log_pos hi
    positivity
  -- multiplied by `n / log n`, the error is
  -- `n (1 - p) ^ (n - 1) / log n + (1 + (n p - log n - p) / log n) (n (1 - p) ^ (n - 2))`
  have hlim := ((h1.div_atTop hlog).add
    ((((h.sub hp).div_atTop hlog).const_add 1).mul h2)).div_const (exp (-c))
  simp only [add_zero, one_mul, zero_add, div_self (exp_pos (-c)).ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 1] with i hi
  have h0 := (log_pos hi).ne'
  have h0' : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, integral_abs_isolatedCount_add_one_sub, Function.comp_apply]
  field_simp
  ring

/-- **The Poisson approximation bound in the window.** With `W` and `Wˢ` as in
`SimpleGraph.isEquivalent_integral_abs_isolatedCount_add_one_sub` and `λ = n (1 - p) ^ (n - 1)` the
mean of `W`, the bound `2 (1 - e^(-λ)) E|W + 1 - Wˢ|` of
`TauCeti.Probability.tvDist_le_of_sizeBias` is asymptotic to
`2 (1 - exp (-e^(-c))) e^(-c) log n / n` when `n → ∞` and `n p - log n → c`. -/
theorem isEquivalent_two_mul_one_sub_exp_mul_integral_abs_isolatedCount (v : ∀ i, V i) :
    (fun i ↦ 2 * (1 - exp (-(Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)))) *
        ∫ G, |(G.isolatedCount : ℝ) + 1 - (G.deleteIncidenceSet (v i)).isolatedCount|
          ∂G(V i, p i)) ~[l]
      fun i ↦ 2 * (1 - exp (-exp (-c))) *
        (exp (-c) * (log (Fintype.card (V i)) / Fintype.card (V i))) := by
  have hne : 2 * (1 - exp (-exp (-c))) ≠ 0 := by
    have : exp (-exp (-c)) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 (exp_pos _))
    linarith
  exact ((isEquivalent_const_iff_tendsto hne).2
    (((tendsto_natCast_mul_one_sub_pow_nhds_exp_neg hV h 1).neg.rexp.const_sub 1).const_mul 2)).mul
      (isEquivalent_integral_abs_isolatedCount_add_one_sub hV h v)

end Window

/-! ### Outside the window -/

/-- **Below the window**, the mean number of isolated vertices of `G(V, p)` tends to `∞`. -/
theorem tendsto_integral_isolatedCount_atTop
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atBot) :
    Tendsto (fun i ↦ ∫ G, (G.isolatedCount : ℝ) ∂G(V i, p i)) l atTop := by
  simp_rw [integral_isolatedCount]
  exact tendsto_natCast_mul_one_sub_pow_atTop hV h 1

/-- **Above the window**, the mean number of isolated vertices of `G(V, p)` tends to `0`. -/
theorem tendsto_integral_isolatedCount_nhds_zero
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atTop) :
    Tendsto (fun i ↦ ∫ G, (G.isolatedCount : ℝ) ∂G(V i, p i)) l (𝓝 0) := by
  simp_rw [integral_isolatedCount]
  exact tendsto_natCast_mul_one_sub_pow_nhds_zero (.of_forall fun i ↦ le_one (p i)) h 1

/-- Below the window, the variance of the number of isolated vertices of `G(V, p)` is small compared
with the square of the mean. -/
theorem tendsto_variance_isolatedCount_div_sq_integral_nhds_zero
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atBot) :
    Tendsto (fun i ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)] /
      (∫ G, (G.isolatedCount : ℝ) ∂G(V i, p i)) ^ 2) l (𝓝 0) := by
  have hp : Tendsto (fun i ↦ (p i : ℝ)) l (𝓝 0) :=
    tendsto_zero_of_isBoundedUnder_natCast_mul_sub_log hV (.of_forall fun i ↦ nonneg (p i))
      (h.isBoundedUnder_le_atBot)
  have hμ := tendsto_integral_isolatedCount_atTop hV h
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hV)
  -- `Var W / μ² = 1 / μ + (p - 1 / n) / (1 - p)`
  have hlim := (tendsto_inv_atTop_zero.comp hμ).add
    ((hp.sub hinv).div (hp.const_sub 1) (by norm_num))
  simp only [sub_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hV.eventually_ge_atTop 2, hp.eventually_lt_const zero_lt_one] with i hi hpi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  have hn : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
  have hq : (1 - p i : ℝ) ≠ 0 := (sub_pos.2 hpi).ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Function.comp_apply, Pi.div_apply, integral_isolatedCount, variance_isolatedCount]
  rw [show Fintype.card (V i) - 1 = m + 1 by omega, show Fintype.card (V i) - 2 = m by omega,
    pow_succ]
  field_simp

/-- **Below the window there are isolated vertices.** If `n → ∞` and `n p - log n → -∞`, the
probability that `G(V, p)` has an isolated vertex tends to `1`. -/
theorem tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atBot) :
    Tendsto (fun i ↦ G(V i, p i).real {G | 0 < G.isolatedCount}) l (𝓝 1) := by
  have hlim := ((tendsto_variance_isolatedCount_div_sq_integral_nhds_zero hV h).const_add 1).inv₀
    (by norm_num)
  simp only [add_zero, inv_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun i ↦ measureReal_le_one)
  filter_upwards [(tendsto_integral_isolatedCount_atTop hV h).eventually_gt_atTop 0] with i hi
  -- the second moment method: `μ² ≤ P(0 < W) (Var W + μ²)`
  have key := (MemLp.of_discrete (f := fun G : SimpleGraph (V i) ↦ (G.isolatedCount : ℝ)) (p := 2)
    (μ := G(V i, p i))).sq_integral_sub_le_measureReal_lt_mul_variance_add_sq hi.le
  simp only [sub_zero, Nat.cast_pos] at key
  have := variance_nonneg (fun G : SimpleGraph (V i) ↦ (G.isolatedCount : ℝ)) G(V i, p i)
  rw [inv_le_iff_one_le_mul₀ (by positivity), one_add_div (by positivity), ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul, add_comm]
  exact key

/-- **Above the window there are no isolated vertices.** If `n p - log n → ∞`, the probability that
`G(V, p)` has an isolated vertex tends to `0`. -/
theorem tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_zero
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atTop) :
    Tendsto (fun i ↦ G(V i, p i).real {G | 0 < G.isolatedCount}) l (𝓝 0) := by
  refine squeeze_zero (fun i ↦ measureReal_nonneg) (fun i ↦ ?_)
    (tendsto_integral_isolatedCount_nhds_zero h)
  -- Markov's inequality
  have key := mul_meas_ge_le_integral_of_nonneg (μ := G(V i, p i))
    (f := fun G : SimpleGraph (V i) ↦ (G.isolatedCount : ℝ))
    (.of_forall fun G ↦ Nat.cast_nonneg _) .of_finite 1
  simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using key

/-- If `a < 1`, the probability that `G(n, p)` with `p = (a log n + b) / n`, clipped to `[0, 1]`,
has an isolated vertex tends to `1`. -/
theorem tendsto_binomialRandom_logTime_real_setOf_isolatedCount_pos_nhds_one {a : ℝ} (ha : a < 1)
    (b : ℝ) :
    Tendsto (fun n : ℕ ↦ G(Fin n, logTime a b n).real {G | 0 < G.isolatedCount}) atTop (𝓝 1) :=
  tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one (V := fun n ↦ Fin n)
    (tendsto_id.congr (by simp)) (by simpa using tendsto_natCast_mul_logTime_sub_log_atBot ha b)

/-- If `1 < a`, the probability that `G(n, p)` with `p = (a log n + b) / n`, clipped to `[0, 1]`,
has an isolated vertex tends to `0`. -/
theorem tendsto_binomialRandom_logTime_real_setOf_isolatedCount_pos_nhds_zero {a : ℝ} (ha : 1 < a)
    (b : ℝ) :
    Tendsto (fun n : ℕ ↦ G(Fin n, logTime a b n).real {G | 0 < G.isolatedCount}) atTop (𝓝 0) :=
  tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_zero (V := fun n ↦ Fin n)
    (by simpa using tendsto_natCast_mul_logTime_sub_log_atTop ha b)

end SimpleGraph
