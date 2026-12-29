/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.MeasureTheory.Integral.LayerCake.GeometricTail
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LargeComponentCount
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomWalk.SubcriticalExploration

/-!
# The second moment method for large components of a binomial random graph

Let `C(v)` be the component of a vertex `v` of `G(V, p)` on `n` vertices, and let `Z` be the number
of vertices in components with at least `k` vertices. Write `E[X; A]` for the truncated expectation
`E[X 1_A]`. The mean of `Z` is `n P(|C(v)| ≥ k)` and its variance is at most
`n E[|C(v)|; |C(v)| ≥ k]`. A random variable that vanishes on an event `B` has variance at least
`P(B)` times its second moment, so for the event `Z = 0`, that is, that no component has at least
`k` vertices,

  `P(no component has at least k vertices) · n P(|C(v)| ≥ k)² ≤ E[|C(v)|; |C(v)| ≥ k]`.

If `(n - 1) p ≤ l` with `0 < l < 1`, then `|C(v)|` has an exponential tail with rate
`I_l = l - 1 - log l`, and the truncated mean is at most of order `k e^(-k I_l)`. Suppose moreover
that, at `k ≥ a log n`, the lower bound `P(|C(v)| ≥ k) ≥ n^(-b)` holds with `2 b < 1 + a I_l`. Then
the probability that no component has at least `k` vertices is polynomially small. The lower bound
is a hypothesis here. Where it is available for every `b > a I_l`, the condition on `b` can be met
for every `a < 1 / I_l`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_forall_componentSize_lt_mul_le`: the second moment bound
  for the probability that no component has at least `k` vertices, for every `p`.
* `SimpleGraph.integral_ite_le_componentSize_le_exp_neg`: the exponential bound for the truncated
  mean of the size of a subcritical component.
* `SimpleGraph.isBigO_binomialRandom_real_setOf_forall_componentSize_lt`: for `(n - 1) p_n ≤ l`
  with `0 < l < 1`, if `P(|C(v)| ≥ k_n) ≥ n^(-b)` with `k_n ≥ a log n` and `2 b < 1 + a I_l`, then
  some component of `G(n, p_n)` has at least `k_n` vertices, outside an event of polynomially small
  probability.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.3.3 and the proof of Theorem 4.5.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **The second moment bound for large components.** On `n` vertices, the probability that no
component of `G(V, p)` has at least `k` vertices, multiplied by `n P(|C(v)| ≥ k)²`, is at most
`E[|C(v)|; |C(v)| ≥ k]`, where `|C(v)|` is the size of the component of a given vertex `v`. -/
theorem binomialRandom_real_setOf_forall_componentSize_lt_mul_le (p : I) (v : V) (k : ℕ) :
    G(V, p).real {G | ∀ w, G.componentSize w < k} *
        (Fintype.card V * G(V, p).real {G | k ≤ G.componentSize v} ^ 2) ≤
      ∫ G, (if k ≤ G.componentSize v then (G.componentSize v : ℝ) else 0) ∂G(V, p) := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨v⟩)
  let Z (G : SimpleGraph V) : ℝ := #{w | k ≤ G.componentSize w}
  have hmean : ∫ G, Z G ∂G(V, p) =
      Fintype.card V * G(V, p).real {G | k ≤ G.componentSize v} :=
    integral_card_le_componentSize p v k
  have hsq : (∫ G, Z G ∂G(V, p)) ^ 2 ≤ ∫ G, Z G ^ 2 ∂G(V, p) :=
    sub_nonneg.1 ((variance_nonneg Z _).trans_eq (variance_eq_sub .of_discrete))
  -- `Z` vanishes when no component has at least `k` vertices.
  have hvar : G(V, p).real {G | ∀ w, G.componentSize w < k} * ∫ G, Z G ^ 2 ∂G(V, p) ≤
      Var[Z; G(V, p)] :=
    TauCeti.measureReal_mul_integral_sq_le_variance .of_discrete .of_discrete fun G hG ↦ by
      simpa [Z, Finset.filter_eq_empty_iff] using hG
  refine le_of_mul_le_mul_left ?_ hn
  calc _ = G(V, p).real {G | ∀ w, G.componentSize w < k} * (∫ G, Z G ∂G(V, p)) ^ 2 := by
        rw [hmean]
        ring
    _ ≤ G(V, p).real {G | ∀ w, G.componentSize w < k} * ∫ G, Z G ^ 2 ∂G(V, p) := by gcongr
    _ ≤ _ := hvar.trans (variance_card_le_componentSize_le p v k)

/-- **The truncated mean of a subcritical component.** If `(|V| - 1) p ≤ l` with `0 < l < 1`,
then the size `|C(v)|` of the component of a vertex `v` of `G(V, p)` satisfies
`E[|C(v)| 1{|C(v)| ≥ k}] ≤ e^(-(k - 1) I_l) (k + 1 / (e^(I_l) - 1))`, where
`I_l = l - 1 - log l`. -/
theorem integral_ite_le_componentSize_le_exp_neg {p : I} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hnp : (Fintype.card V - 1 : ℕ) * (p : ℝ) ≤ l) (v : V) (k : ℕ) :
    ∫ G, (if k ≤ G.componentSize v then (G.componentSize v : ℝ) else 0) ∂G(V, p) ≤
      exp (-((k - 1) * (l - 1 - log l))) * (k + (exp (l - 1 - log l) - 1)⁻¹) := by
  have hI : 0 < l - 1 - log l := sub_pos.2 (log_lt_sub_one_of_pos hl0 hl1.ne)
  set J := l - 1 - log l
  have hr : exp (-J) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hI)
  -- The exponential tail, in the form `P(|C(v)| ≥ t) ≤ e^J (e^(-J)) ^ t`.
  have htail (t : ℕ) : G(V, p) {G | t ≤ G.componentSize v} ≤
      ENNReal.ofReal (exp J) * ENNReal.ofReal (exp (-J)) ^ t := by
    rw [← ENNReal.ofReal_pow (exp_nonneg _), ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_natCast_mul,
      ← exp_add]
    rcases t with _ | t
    · exact prob_le_one.trans (by simpa using hI.le)
    refine (binomialRandom_le_componentSize_le_infinitePi_binomial p v le_rfl (t + 1)).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal
      ((TauCeti.Probability.infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg hl1.le hnp
        t).trans_eq (congrArg exp ?_))
    push_cast
    ring
  have hlin := G(V, p).lintegral_ite_le_natCast_le_of_measure_le_mul_pow
    (fun G ↦ G.componentSize v) (k := k) fun t _ ↦ htail t
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun G ↦ by positivity) .of_discrete]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (exp_nonneg _) (add_nonneg k.cast_nonneg
      (inv_nonneg.2 (sub_nonneg.2 (one_le_exp hI.le))))) ?_
  calc _ = ∫⁻ G : SimpleGraph V, (if k ≤ G.componentSize v then (G.componentSize v : ℝ≥0∞) else 0)
          ∂G(V, p) := lintegral_congr fun G ↦ by split_ifs <;> simp
    _ ≤ _ := hlin
    _ = ENNReal.ofReal (exp J * exp (-J) ^ k * (k + exp (-J) * (1 - exp (-J))⁻¹)) := by
        have h1 : 0 < 1 - exp (-J) := sub_pos.2 hr
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
          ENNReal.ofReal_add, ENNReal.ofReal_inv_of_pos h1, ENNReal.ofReal_sub, ENNReal.ofReal_one,
          ENNReal.ofReal_natCast]
    _ = _ := by
        congr 2
        · rw [← exp_natCast_mul, ← exp_add]
          ring_nf
        · rw [exp_sub_one_eq_one_sub_exp_neg_mul, mul_inv, ← exp_neg, mul_comm (exp (-J))]

/-- **Existence of large components in a subcritical graph.** Let `0 < c < 1` and
`I_c = c - 1 - log c`, let `(n - 1) p_n ≤ c` and `k_n ≥ a log n` for large `n`, and suppose that
for large `n` the component of some vertex of `G(n, p_n)` has at least `k_n` vertices with
probability at least `n ^ (-b)`. If `2 b < 1 + a I_c`, then with probability `1 - O(n ^ (-δ))`,
for every `δ < 1 + a I_c - 2 b`, some component of `G(n, p_n)` has at least `k_n` vertices. -/
theorem isBigO_binomialRandom_real_setOf_forall_componentSize_lt {a b c δ : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) {p : ℕ → I} {k : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (n - 1 : ℕ) * (p n : ℝ) ≤ c)
    (hk : ∀ᶠ n : ℕ in atTop, a * log n ≤ k n)
    (hb : ∀ᶠ n : ℕ in atTop, ∃ v : Fin n,
      (n : ℝ) ^ (-b) ≤ G(Fin n, p n).real {G | k n ≤ G.componentSize v})
    (hδ : δ < 1 + a * (c - 1 - log c) - 2 * b) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∀ w, G.componentSize w < k n}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  have hI : 0 < c - 1 - log c := sub_pos.2 (log_lt_sub_one_of_pos hc0 hc1.ne)
  have hbound (n : ℕ) := integral_ite_le_componentSize_le_exp_neg (V := Fin n) (p := p n) hc0 hc1
  set r := c - 1 - log c
  -- A slightly smaller rate `J` absorbs the factor `k_n`.
  obtain ⟨J, hδJ, hJ0, hJr⟩ : ∃ J, δ < 1 + a * J - 2 * b ∧ 0 < J ∧ J < r := by
    have hcont : ContinuousAt (fun J ↦ 1 + a * J - 2 * b) r := by fun_prop
    exact (((hcont.eventually_const_lt hδ).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hI)).exists
  set D := (exp r - 1)⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (sub_nonneg.2 (one_le_exp hI.le))
  refine .of_bound (((r - J)⁻¹ + D) * exp r) ?_
  filter_upwards [hp, hk, hb, eventually_ge_atTop 1] with n hpn hkn ⟨v, hv⟩ hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have : 0 ≤ ((r - J)⁻¹ + D) * exp r :=
    mul_nonneg (add_nonneg (inv_nonneg.2 (sub_nonneg.2 hJr.le)) hD) (exp_nonneg _)
  set P := G(Fin n, p n).real {G | ∀ w, G.componentSize w < k n}
  have key : P * (n * ((n : ℝ) ^ (-b)) ^ 2) ≤
      ((r - J)⁻¹ + D) * exp r * (n : ℝ) ^ (-(a * J)) :=
    calc _ ≤ P * (n * G(Fin n, p n).real {G | k n ≤ G.componentSize v} ^ 2) := by gcongr
      _ ≤ _ := by simpa using binomialRandom_real_setOf_forall_componentSize_lt_mul_le (p n) v (k n)
      _ ≤ _ := hbound n (by simpa using hpn) v (k n)
      _ ≤ ((r - J)⁻¹ + D) * exp r * exp (-(J * k n)) := by
          simpa [mul_comm] using
            TauCeti.add_mul_exp_neg_mul_sub_le hD hJr (Nat.cast_nonneg (k n)) 1
      _ ≤ _ := by
          rw [rpow_def_of_pos hn0]
          gcongr
          linarith [mul_le_mul_of_nonneg_right hkn hJ0.le]
  have hpow : n * ((n : ℝ) ^ (-b)) ^ 2 = (n : ℝ) ^ (1 - 2 * b) := by
    rw [← rpow_mul_natCast hn0.le, sub_eq_add_neg, rpow_add hn0, rpow_one]
    push_cast
    ring_nf
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity)]
  calc P ≤ ((r - J)⁻¹ + D) * exp r * (n : ℝ) ^ (-(a * J)) / (n : ℝ) ^ (1 - 2 * b) := by
        rwa [le_div_iff₀ (by positivity), ← hpow]
    _ = ((r - J)⁻¹ + D) * exp r * (n : ℝ) ^ (-(1 + a * J - 2 * b)) := by
        rw [mul_div_assoc, ← rpow_sub hn0]
        ring_nf
    _ ≤ _ := by gcongr

end SimpleGraph
