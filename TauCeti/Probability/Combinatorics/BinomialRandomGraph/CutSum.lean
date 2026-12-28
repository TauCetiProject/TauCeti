/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AtMostOneNontrivialComponent
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Asymptotics of the cut sum

The cut sum `TauCeti.RandomGraph.cutSum n p` bounds the probability that the binomial random graph
on `n` vertices with parameter `p` has two components containing edges. When `n p → ∞` it is
`O(n * (n p) * exp (-2 n p))`. The term for sets of two vertices, which is the expected number of
edges that are components, has this order when `n p²` is bounded, so then nothing is lost. In
particular the cut sum tends to `0` as soon as `n → ∞` and `n p ≥ a log n` for some fixed
`a > 1 / 2`. This lower bound is half of the threshold `log n` for connectivity. So in this range
all vertices of positive degree lie in one component, with probability tending to `1`.

## Main results

* `TauCeti.RandomGraph.isBigO_cutSum`: the cut sum is `O(n * (n p) * exp (-2 n p))` if `n p → ∞`.
* `TauCeti.RandomGraph.tendsto_cutSum_nhds_zero`: the cut sum tends to `0` if `a log n ≤ n p` with
  `1 / 2 < a`. The case `p = logTime a b n` is
  `TauCeti.RandomGraph.tendsto_cutSum_logTime_nhds_zero`.
* `SimpleGraph.tendsto_binomialRandom_real_setOf_atMostOneNontrivialComponent_nhds_one`: in this
  range `G(V, p)` has at most one nontrivial component with probability tending to `1`.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Lemma 5.3, for the
  corresponding estimate above `p = (2 / 3) log n / n`. Here the sets of at most four vertices are
  treated separately, which gives the bound for every `p` with `n p → ∞`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology unitInterval

namespace TauCeti.RandomGraph

/-- Without the factor `(1 - p) ^ (k (n - k))` of the empty cut, and multiplied by `L = n p`, the
term of the cut sum for sets of `k` vertices is at most `n (e² L)^k`. -/
private theorem mul_choose_mul_choose_mul_pow_le {n k : ℕ} (hk : 1 ≤ k) (p : I) :
    (n * p : ℝ) * ((n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) * (p : ℝ) ^ (k - 1)) ≤
      n * (exp 2 * (n * p)) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp := nonneg p
  have h1 := Nat.choose_le_exp_one_mul_div_pow n (m + 1)
  -- `C(k, 2) / (k - 1) = k / 2`
  have h2 : (((m + 1).choose 2).choose m : ℝ) ≤ (exp 1 * (m + 1 : ℕ)) ^ m := by
    refine (Nat.choose_le_exp_one_mul_div_pow _ m).trans ?_
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    have hm0 : (0 : ℝ) < m := by positivity
    gcongr
    have h : (((m + 1).choose 2 : ℕ) : ℝ) = (m + 1 : ℕ) * m / 2 := by
      rw [Nat.cast_choose_two ℝ]
      push_cast
      ring
    rw [h, div_le_iff₀ hm0, mul_assoc]
    gcongr
    exact half_le_self (by positivity)
  have he : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have he1 : 1 ≤ exp 1 := one_le_exp zero_le_one
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ (n * p : ℝ) * ((exp 1 * n / (m + 1 : ℕ)) ^ (m + 1) * (exp 1 * (m + 1 : ℕ)) ^ m *
        (p : ℝ) ^ m) := by gcongr
    _ = n * (exp 2 * (n * p)) ^ (m + 1) * ((exp 1)⁻¹ * ((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [he, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      field_simp
      ring
    _ ≤ n * (exp 2 * (n * p)) ^ (m + 1) := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← mul_inv]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le he1 (by exact_mod_cast hk))

/-- The factor of the empty cut, for sets of at most four vertices. -/
private theorem one_sub_pow_mul_sub_le_of_le_four {n k : ℕ} (hk : k ≤ 4) (hkn : k ≤ n) (p : I) :
    (1 - p : ℝ) ^ (k * (n - k)) ≤ exp 16 * exp (-(n * p)) ^ k := by
  have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hk2 : (k : ℝ) * k * p ≤ 16 := by
    nlinarith [nonneg p, le_one p, mul_le_mul hk4 hk4 k.cast_nonneg (by norm_num)]
  refine (pow_le_pow_left₀ (one_sub_nonneg p) (one_sub_le_exp_neg _) _).trans ?_
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  push_cast [Nat.cast_sub hkn]
  linarith

/-- The factor of the empty cut, for sets of at most half of the vertices. -/
private theorem one_sub_pow_mul_sub_le_of_le_half {n k : ℕ} (hk : k ≤ n / 2) (p : I) :
    (1 - p : ℝ) ^ (k * (n - k)) ≤ exp (-(n * p / 2)) ^ k := by
  have hkn : 2 * (k : ℝ) ≤ n := by exact_mod_cast (by lia : 2 * k ≤ n)
  refine (pow_le_pow_left₀ (one_sub_nonneg p) (one_sub_le_exp_neg _) _).trans ?_
  rw [← exp_natCast_mul, ← exp_natCast_mul, exp_le_exp]
  push_cast [Nat.cast_sub (by lia : k ≤ n)]
  nlinarith [mul_nonneg (k.cast_nonneg (α := ℝ)) (nonneg p)]

/-- If `L = n p` is large, the term of the cut sum for sets of `k` vertices is at most geometric in
`k`, with first term of order `n L exp (-2 L)`. -/
private theorem mul_cutSum_term_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n / 2) (p : I)
    (h₁ : exp 2 * (n * p) * exp (-(n * p / 2)) ≤ 1 / 2)
    (h₂ : (n * p : ℝ) ^ 3 * exp (-(n * p / 2)) ≤ 1) :
    (n * p : ℝ) * ((n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) * (p : ℝ) ^ (k - 1) *
        (1 - p : ℝ) ^ (k * (n - k))) ≤
      4 * exp 16 * n * (exp 2 * (n * p) * exp (-(n * p))) ^ 2 * (1 / 2) ^ k := by
  have hcoeff := mul_choose_mul_choose_mul_pow_le (n := n) (by lia : 1 ≤ k) p
  have hL : (0 : ℝ) ≤ n * p := mul_nonneg n.cast_nonneg (nonneg p)
  set L : ℝ := n * p
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← mul_assoc]
  rcases le_or_gt (2 + j) 4 with hk4 | hk4
  · -- `k ≤ 4`: here `(e² L e^(-L))^k` appears, and `e² L e^(-L) ≤ 1 / 2`
    have hs : exp 2 * L * exp (-L) ≤ 1 / 2 := by
      refine le_trans ?_ h₁
      gcongr
      linarith
    calc
      _ ≤ n * (exp 2 * L) ^ (2 + j) * (exp 16 * exp (-L) ^ (2 + j)) :=
        mul_le_mul hcoeff (one_sub_pow_mul_sub_le_of_le_four hk4 (by lia) p)
          (pow_nonneg (one_sub_nonneg p) _) (by positivity)
      _ = exp 16 * n * (exp 2 * L * exp (-L)) ^ 2 * (exp 2 * L * exp (-L)) ^ j := by ring
      _ ≤ exp 16 * n * (exp 2 * L * exp (-L)) ^ 2 * (1 / 2) ^ j := by gcongr
      _ = _ := by ring
  · -- `5 ≤ k`: here `r^k` appears with `r = e² L e^(-L/2) ≤ 1 / 2`, and `r^5` is small enough
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by lia : 3 ≤ j)
    have hexp : exp (-(L / 2)) ^ 4 = exp (-L) ^ 2 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      ring_nf
    have he : exp 2 ^ 3 ≤ exp 16 / 8 := by
      have h8 : (8 : ℝ) ≤ exp 10 := by linarith [add_one_le_exp (10 : ℝ)]
      rw [le_div_iff₀ (by norm_num), ← exp_natCast_mul,
        show (16 : ℝ) = (3 : ℕ) * 2 + 10 by norm_num, exp_add]
      gcongr
    calc
      _ ≤ n * (exp 2 * L) ^ (2 + (3 + i)) * exp (-(L / 2)) ^ (2 + (3 + i)) :=
        mul_le_mul hcoeff (one_sub_pow_mul_sub_le_of_le_half hkn p)
          (pow_nonneg (one_sub_nonneg p) _) (by positivity)
      _ = n * (exp 2 ^ 3 * (exp 2 * L) ^ 2 * (L ^ 3 * exp (-(L / 2))) * exp (-(L / 2)) ^ 4) *
          (exp 2 * L * exp (-(L / 2))) ^ i := by ring
      _ ≤ n * (exp 16 / 8 * (exp 2 * L) ^ 2 * 1 * exp (-(L / 2)) ^ 4) * (1 / 2) ^ i := by gcongr
      _ = _ := by
        rw [hexp]
        ring

/-- An explicit bound for the cut sum when `L = n p` is large. -/
private theorem cutSum_le {n : ℕ} {p : I} (hL : 0 < (n * p : ℝ))
    (h₁ : exp 2 * (n * p) * exp (-(n * p / 2)) ≤ 1 / 2)
    (h₂ : (n * p : ℝ) ^ 3 * exp (-(n * p / 2)) ≤ 1) :
    cutSum n p ≤ 2 * exp 20 * (n * (n * p) * exp (-(2 * (n * p)))) := by
  refine le_of_mul_le_mul_left ?_ hL
  have hgeom : ∑ k ∈ Finset.Icc 2 (n / 2), (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have he : exp 20 * exp (-(2 * (n * p))) = exp 16 * (exp 2 * exp (-(n * p))) ^ 2 := by
    rw [← exp_add, ← exp_add, ← exp_natCast_mul, ← exp_add]
    ring_nf
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 (n / 2),
        4 * exp 16 * n * (exp 2 * (n * p) * exp (-(n * p))) ^ 2 * (1 / 2 : ℝ) ^ k := by
      rw [cutSum_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ mul_cutSum_term_le (Finset.mem_Icc.1 hk).1
        (Finset.mem_Icc.1 hk).2 p h₁ h₂
    _ ≤ 4 * exp 16 * n * (exp 2 * (n * p) * exp (-(n * p))) ^ 2 * (1 / 2) := by
      rw [← Finset.mul_sum]
      gcongr
    _ = _ := by linear_combination (-2 * n * (n * p : ℝ) ^ 2) * he

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → I}

/-- **The order of the cut sum.** If `n p → ∞`, the cut sum is `O(n * (n p) * exp (-2 n p))`. -/
theorem isBigO_cutSum (h : Tendsto (fun i ↦ (n i * p i : ℝ)) l atTop) :
    (fun i ↦ cutSum (n i) (p i)) =O[l]
      fun i ↦ (n i : ℝ) * (n i * p i) * exp (-(2 * (n i * p i))) := by
  have hlim (m : ℕ) : Tendsto (fun x : ℝ ↦ x ^ m * exp (-(x / 2))) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m (1 / 2) one_half_pos).congr fun x ↦ ?_
    rw [rpow_natCast, neg_mul, one_div_mul_eq_div]
  have h₁ : Tendsto (fun x : ℝ ↦ exp 2 * x * exp (-(x / 2))) atTop (𝓝 0) := by
    simpa [mul_assoc] using (hlim 1).const_mul (exp 2)
  refine .of_bound (2 * exp 20) ?_
  filter_upwards [h.eventually_gt_atTop 0,
    (h₁.comp h).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ((hlim 3).comp h).eventually_le_const one_pos] with i h0 hi₁ hi₂
  rw [norm_of_nonneg (cutSum_nonneg _ _), norm_of_nonneg (by positivity)]
  exact cutSum_le h0 hi₁ hi₂

/-- **The cut sum vanishes above half of the connectivity threshold.** If `n → ∞` and eventually
`a log n ≤ n p` for some fixed `a > 1 / 2`, the cut sum tends to `0`. -/
theorem tendsto_cutSum_nhds_zero {a : ℝ} (ha : 1 / 2 < a) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, a * log (n i) ≤ n i * p i) :
    Tendsto (fun i ↦ cutSum (n i) (p i)) l (𝓝 0) := by
  have ha0 : 0 < a := one_half_pos.trans ha
  have hL : Tendsto (fun i ↦ (n i * p i : ℝ)) l atTop :=
    tendsto_atTop_mono' l h ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop ha0)
  -- `n ≤ exp (L / a)`, and `b = 2 - 1 / a` is positive
  obtain ⟨b, hb, hab⟩ : ∃ b : ℝ, 0 < b ∧ b = 2 - 1 / a :=
    ⟨_, sub_pos.2 ((div_lt_iff₀ ha0).2 (by linarith)), rfl⟩
  have hlim : Tendsto (fun i ↦ (n i * p i : ℝ) * exp (-(b * (n i * p i)))) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp hL
  refine (isBigO_cutSum hL).trans_tendsto (squeeze_zero' ?_ ?_ hlim)
  · filter_upwards [hL.eventually_ge_atTop 0] with i hi
    positivity
  · filter_upwards [h, hL.eventually_ge_atTop 0, hn.eventually_gt_atTop 0] with i hi h0 hni
    have hle : (n i : ℝ) ≤ exp (n i * p i / a) := by
      rw [← log_le_iff_le_exp (Nat.cast_pos.2 hni), le_div_iff₀' ha0]
      exact hi
    calc
      _ ≤ exp (n i * p i / a) * (n i * p i) * exp (-(2 * (n i * p i))) := by gcongr
      _ = _ := by
        rw [mul_comm (exp _), mul_assoc, ← exp_add, hab]
        ring_nf

/-- If `n → ∞` and `n p - log n` is bounded below, the cut sum tends to `0`. -/
theorem tendsto_cutSum_nhds_zero_of_isBoundedUnder (hn : Tendsto n l atTop)
    (h : l.IsBoundedUnder (· ≥ ·) fun i ↦ (n i * p i : ℝ) - log (n i)) :
    Tendsto (fun i ↦ cutSum (n i) (p i)) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := h.eventually_ge
  refine tendsto_cutSum_nhds_zero (a := 3 / 4) (by norm_num) hn ?_
  filter_upwards [hc, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hn)).eventually_ge_atTop (-4 * c)] with i hi hlog
  simp only [Function.comp_apply] at hlog
  linarith

/-- For `a > 1 / 2`, the cut sum at the time `(a log n + b) / n`, clipped to `[0, 1]`, tends
to `0`. -/
theorem tendsto_cutSum_logTime_nhds_zero {a : ℝ} (ha : 1 / 2 < a) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ cutSum n (logTime a b n)) atTop (𝓝 0) := by
  obtain ⟨a', ha', haa'⟩ := exists_between ha
  refine tendsto_cutSum_nhds_zero ha' tendsto_id ?_
  filter_upwards [eventually_natCast_mul_logTime (one_half_pos.trans ha) b,
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sub_pos.2 haa')).eventually_ge_atTop (-b)] with n hn hlog
  simp only [Function.comp_apply] at hlog ⊢
  rw [hn]
  linarith

end TauCeti.RandomGraph

namespace SimpleGraph

open TauCeti.RandomGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **One nontrivial component above half of the connectivity threshold.** If `n → ∞` and
eventually `a log n ≤ n p` for some fixed `a > 1 / 2`, then all vertices of positive degree of
`G(V, p)` on `n` vertices lie in one component, with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_setOf_atMostOneNontrivialComponent_nhds_one {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * p i) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.AtMostOneNontrivialComponent}) l (𝓝 1) := by
  have hlim := (tendsto_cutSum_nhds_zero ha hV h).const_sub 1
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun i ↦ ?_)
    fun i ↦ measureReal_le_one
  have hcut := binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le (V := V i) (p i)
  rw [← Set.compl_ofPred, probReal_compl_eq_one_sub .of_discrete, Nat.card_eq_fintype_card] at hcut
  exact sub_le_comm.1 hcut

end SimpleGraph
