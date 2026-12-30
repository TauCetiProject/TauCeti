/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Variance

/-!
# The number of edges of a binomial random graph

The number `M` of edges of `G(V, p)` on `n` vertices has the binomial law with `C(n, 2)` trials and
success probability `p`. Hence its average degree `2 M / n` has mean `(n - 1) p` and variance at
most `2 p`, and it is close to `n p` when `p` is small, however large `n p` is.

In the connectivity window `n p = log n + b`, this says that `2 M / n - log n` converges in
probability to `b`. This concentration is what allows statements about `G(V, p)` to be carried over
to the uniform random graph with a fixed number of edges, by
`TauCeti.RandomGraph.binomialRandom_real_sub_le_clocks_real_setOf_atStep_mem` and
`TauCeti.RandomGraph.clocks_real_setOf_atStep_mem_le_binomialRandom_real_add`.

## Main results

* `SimpleGraph.binomialRandom_map_ncard_edgeSet`: the number of edges has a binomial law, with
  mean `SimpleGraph.integral_ncard_edgeSet_binomialRandom` and variance
  `SimpleGraph.variance_ncard_edgeSet_binomialRandom`.
* `SimpleGraph.hasLaw_ncard_edgeSet_binomialRandom`: the same law in `HasLaw` form, for the number
  of edges as a real random variable.
* `SimpleGraph.binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub_le`: the average degree
  differs from `n p` by at least `ε` with probability at most `2 p / ε ^ 2`.
* `SimpleGraph.tendsto_binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub`: if `p n → 0`,
  then the average degree of `G(n, p n)` minus `n * p n` converges in probability to `0`.
* `TauCeti.RandomGraph.tendsto_binomialRandom_logTime_real_le_abs_two_mul_ncard_edgeSet_div_sub`:
  at time `(a log n + b) / n` with `0 < a`, the average degree minus `a log n` converges in
  probability to `b`.

## References

* B. Bollobás, *Random Graphs*, second edition, Cambridge University Press, 2001, Chapter 2,
  for the comparison of the models `G(n, p)` and `G(n, m)`.
* Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/Defs.lean` at
  [revision `efac131e2`](https://github.com/leanprover-community/mathlib4/blob/efac131e2a6e814f5b17ff660635b2330090675b/Mathlib/Probability/Combinatorics/BinomialRandomGraph/Defs.lean),
  `SimpleGraph.map_ncard_edgeSet_binomialRandom`, for the binomial law of the number of edges.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology unitInterval

namespace SimpleGraph

section Finite

variable {V : Type*} [Finite V] (p : I)

/-- **The law of the number of edges.** The number of edges of `G(V, p)` has the binomial law with
one trial for each pair of distinct vertices. -/
@[simp]
theorem binomialRandom_map_ncard_edgeSet :
    G(V, p).map (fun G => G.edgeSet.ncard) = Bin((Nat.card V).choose 2, p) := by
  rw [← Sym2.ncard_diagSet_compl, ← map_ncard_setBernoulli (Set.toFinite _),
    ← binomialRandom_map_edgeSet, Measure.map_map measurable_ncard measurable_edgeSet,
    Function.comp_def]

/-- The number of edges of `G(V, p)`, as a real random variable, has the binomial law with one trial
for each pair of distinct vertices. This is the `HasLaw` form of
`SimpleGraph.binomialRandom_map_ncard_edgeSet`. -/
theorem hasLaw_ncard_edgeSet_binomialRandom :
    HasLaw (fun G : SimpleGraph V => (G.edgeSet.ncard : ℝ)) Bin(ℝ, (Nat.card V).choose 2, p)
      G(V, p) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    rw [← binomialRandom_map_ncard_edgeSet, Measure.map_map .of_discrete .of_discrete,
      Function.comp_def]

/-- The mean number of edges of `G(V, p)` is `p` times the number of pairs of distinct vertices. -/
@[simp]
theorem integral_ncard_edgeSet_binomialRandom :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(V, p) = p * (Nat.card V).choose 2 :=
  integral_of_hasLaw_binomial (hasLaw_ncard_edgeSet_binomialRandom p)

/-- The variance of the number of edges of `G(V, p)` is `p (1 - p)` times the number of pairs of
distinct vertices. -/
theorem variance_ncard_edgeSet_binomialRandom :
    Var[fun G => (G.edgeSet.ncard : ℝ); G(V, p)] = p * (1 - p) * (Nat.card V).choose 2 :=
  TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_ncard_edgeSet_binomialRandom p)

/-- The mean square distance between the average degree `2 M / n` of `G(V, p)` and `n p` is at most
`2 p`: the variance is at most `2 p (1 - p)`, and the bias is at most `p`. -/
theorem integral_two_mul_ncard_edgeSet_div_sub_sq_binomialRandom_le :
    ∫ G, (2 * (G.edgeSet.ncard : ℝ) / Nat.card V - Nat.card V * p) ^ 2 ∂G(V, p) ≤
      2 * (p : ℝ) := by
  have hp0 := p.property.1
  have hp1 := p.property.2
  rcases (Nat.card V).eq_zero_or_pos with hn | hn
  · simpa [hn] using hp0
  have hX : MemLp (fun G : SimpleGraph V => 2 / (Nat.card V : ℝ) * G.edgeSet.ncard) 2 G(V, p) :=
    .of_discrete
  have h := integral_sub_sq_eq_variance_add hX (Nat.card V * p)
  rw [variance_const_mul, integral_const_mul, variance_ncard_edgeSet_binomialRandom,
    integral_ncard_edgeSet_binomialRandom, Nat.cast_choose_two] at h
  simp only [mul_div_right_comm]
  have hbias : 2 / (Nat.card V : ℝ) * (p * (Nat.card V * (Nat.card V - 1) / 2)) - Nat.card V * p =
      -p := by
    field_simp
    ring
  have hvar : (2 / (Nat.card V : ℝ)) ^ 2 * (p * (1 - p) * (Nat.card V * (Nat.card V - 1) / 2)) =
      2 * (p * (1 - p)) * (1 - (Nat.card V : ℝ)⁻¹) := by
    field_simp
  rw [h, hbias, hvar]
  have hle : 2 * (p * (1 - p) : ℝ) * (1 - (Nat.card V : ℝ)⁻¹) ≤ 2 * (p * (1 - p)) :=
    mul_le_of_le_one_right (by have := sub_nonneg.2 hp1; positivity)
      (sub_le_self _ (by positivity))
  nlinarith

/-- **Concentration of the average degree.** The average degree `2 M / n` of `G(V, p)` differs from
`n p` by at least `ε` with probability at most `2 p / ε ^ 2`. -/
theorem binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub_le {ε : ℝ} (hε : 0 < ε) :
    G(V, p).real {G | ε ≤ |2 * (G.edgeSet.ncard : ℝ) / Nat.card V - Nat.card V * p|} ≤
      2 * p / ε ^ 2 := by
  have h := TauCeti.meas_ge_le_integral_sq_div_sq (μ := G(V, p))
    (Y := fun G => |2 * (G.edgeSet.ncard : ℝ) / Nat.card V - Nat.card V * p|)
    Integrable.of_finite hε
  simp only [sq_abs] at h
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans ?_
  gcongr
  exact integral_two_mul_ncard_edgeSet_div_sub_sq_binomialRandom_le p

end Finite

/-- If `p n → 0`, then the average degree `2 M / n` of `G(n, p n)` minus `n * p n` converges in
probability to `0`. -/
theorem tendsto_binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub {p : ℕ → I}
    (hp : Tendsto p atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => G(Fin n, p n).real
      {G | ε ≤ |2 * (G.edgeSet.ncard : ℝ) / n - n * p n|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => 2 * (p n : ℝ) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (((continuous_subtypeVal.tendsto _).comp hp).const_mul 2).div_const (ε ^ 2)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  simpa using binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub_le (V := Fin n) (p n) hε

end SimpleGraph

namespace TauCeti.RandomGraph

/-- **The number of edges in the connectivity window.** For `0 < a`, the average degree `2 M / n`
of the random graph on `n` vertices at time `(a log n + b) / n`, minus `a log n`, converges in
probability to `b`. The connectivity window is the case `a = 1`. -/
theorem tendsto_binomialRandom_logTime_real_le_abs_two_mul_ncard_edgeSet_div_sub {a : ℝ}
    (ha : 0 < a) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => G(Fin n, logTime a b n).real
      {G | ε ≤ |2 * (G.edgeSet.ncard : ℝ) / n - a * Real.log n - b|}) atTop (𝓝 0) := by
  refine (SimpleGraph.tendsto_binomialRandom_real_le_abs_two_mul_ncard_edgeSet_div_sub
    (tendsto_logTime a b) hε).congr' ?_
  filter_upwards [eventually_natCast_mul_logTime ha b] with n h
  simp only [h, sub_sub]

end TauCeti.RandomGraph
