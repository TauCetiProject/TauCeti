/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.TreeWalkCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Serre's theorem on the eigenvalues of regular graphs

For every degree `d` and every `ε > 0` there is a constant `c > 0` such that every `d`-regular
graph on `n` vertices has at least `c n` adjacency eigenvalues greater than `2 √(d - 1) - ε`
(`SimpleGraph.exists_pos_mul_le_card_lt_adjEigenvalues`). The Alon–Boppana bound
(`SimpleGraph.alon_boppana`) says that the second eigenvalue of a large regular graph is not much
smaller than `2 √(d - 1)`; Serre's theorem says that a positive proportion of all the eigenvalues
are not much smaller.

The proof, due to Cioabă, compares two estimates of the moments `∑ᵢ (λᵢ + d)^k` of the shifted
spectrum. From below, every closed walk at a vertex of a graph of minimum degree at least `d` is
at least as frequent as at the root of the `d`-regular tree, so
`n ∑_j C(k, j) d^(k - j) t_j ≤ ∑ᵢ (λᵢ + d)^k` with `t_j = TauCeti.treeWalkCount d j 0`
(`SimpleGraph.card_mul_sum_treeWalkCount_le_sum_adjEigenvalues_add_pow`). The Catalan bound
`t_(2l) ≥ C_l (d - 1)^l` and `C_l ≥ 4^l / ((2l + 1)(l + 1))` bound this sum below by
`(d + 2√(d - 1))^k / (2 (k + 1)²)`. From above, every shifted eigenvalue lies in `[0, 2d]`, so the
eigenvalues at most `T` contribute at most `n (T + d)^k` and the others at most `(2d)^k` each
(`SimpleGraph.IsRegularOfDegree.card_mul_sub_le_card_lt_adjEigenvalues_mul`). For
`T = 2√(d - 1) - ε` and `k` large, the polynomial loss `2 (k + 1)²` is beaten by the exponential
gain `((d + 2√(d - 1)) / (d + 2√(d - 1) - ε))^k`.

## Main results

* `SimpleGraph.card_mul_sum_treeWalkCount_le_sum_adjEigenvalues_add_pow`: Cioabă's moment bound.
* `SimpleGraph.IsRegularOfDegree.card_mul_sub_le_card_lt_adjEigenvalues_mul`: an explicit lower
  bound on the number of eigenvalues above `T`, for each `k`.
* `SimpleGraph.exists_pos_mul_le_card_lt_adjEigenvalues`: Serre's theorem.

## References

* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull. Amer. Math.
  Soc. 43 (2006), 439–561, Theorem 5.8 and Cioabă's proof, pp. 487–488.
-/

public section

open Finset Filter Topology TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Cioabă's moment bound.** In a finite graph of minimum degree at least `d`, the `k`-th moment
of the adjacency spectrum shifted by `d` is at least `n` times the corresponding moment for the
root of the `d`-regular tree, `∑_j C(k, j) d^(k - j) t_j` with `t_j = treeWalkCount d j 0`. -/
theorem card_mul_sum_treeWalkCount_le_sum_adjEigenvalues_add_pow {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) (k : ℕ) :
    (Fintype.card V : ℝ) * ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j *
        treeWalkCount d j 0 ≤
      ∑ i, (G.adjEigenvalues i + d) ^ k := by
  have htr (j : ℕ) : (Fintype.card V : ℝ) * treeWalkCount d j 0 ≤ ∑ i, G.adjEigenvalues i ^ j := by
    rw [G.adjEigenvalues_def, (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow,
      RCLike.re_to_real, Matrix.trace, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun v _ ↦ G.treeWalkCount_le_adjMatrix_pow_apply hd v j
  calc (Fintype.card V : ℝ) * ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j *
          treeWalkCount d j 0
      = ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j *
          ((Fintype.card V : ℝ) * treeWalkCount d j 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j * ∑ i, G.adjEigenvalues i ^ j :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htr j) (by positivity)
    _ = ∑ i, (G.adjEigenvalues i + d) ^ k := by
        simp_rw [add_pow, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- The square of `2 √(d - 1)` is `4 (d - 1)`, with truncated subtraction. -/
private theorem two_mul_sqrt_sq (d : ℕ) : (2 * √((d : ℝ) - 1)) ^ 2 = 4 * ((d - 1 : ℕ) : ℝ) := by
  rcases d with _ | d
  · norm_num [Real.sqrt_eq_zero']
  · rw [mul_pow, Real.sq_sqrt (by simp)]
    push_cast
    ring

/-- `2 √(d - 1) ≤ d`, since `d² - 4 (d - 1) = (d - 2)²`. -/
private theorem two_mul_sqrt_le (d : ℕ) : 2 * √((d : ℝ) - 1) ≤ d := by
  refine pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg d) two_ne_zero |>.mp ?_
  rw [two_mul_sqrt_sq]
  rcases d with _ | d
  · simp
  · push_cast
    nlinarith [sq_nonneg ((d : ℝ) - 1)]

/-- The tree numbers through length `k` dominate the even part of the binomial expansion of
`(d + 2√(d - 1))^k`, up to the factor `2 (k + 1)²`: `t_j ≥ (2√(d - 1))^j / (k + 1)²` for even
`j ≤ k`. -/
private theorem pow_mul_one_add_neg_one_pow_le {d j k : ℕ} (hjk : j ≤ k) :
    (2 * √((d : ℝ) - 1)) ^ j * (1 + (-1) ^ j) ≤
      2 * ((k : ℝ) + 1) ^ 2 * treeWalkCount d j 0 := by
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pow_mul, two_mul_sqrt_sq, (even_two_mul l).neg_one_pow, one_add_one_eq_two]
    -- `4^l ≤ (2l + 1) C(2l, l) = (2l + 1)(l + 1) C_l`, and `C_l (d - 1)^l ≤ t_(2l)`.
    have hcat : ((4 * (d - 1)) ^ l : ℕ) ≤ (2 * l + 1) * (l + 1) * treeWalkCount d (2 * l) 0 := by
      rw [mul_pow, mul_assoc]
      refine (Nat.mul_le_mul_right _ (Nat.four_pow_le_two_mul_add_one_mul_centralBinom l)).trans ?_
      rw [← succ_mul_catalan_eq_centralBinom, mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (catalan_mul_pow_le_treeWalkCount d l))
    have hk : ((2 * l + 1) * (l + 1) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (l : ℝ) + 1 ≤ k + 1 := by exact_mod_cast (show l + 1 ≤ k + 1 by omega)
      have : (2 * l + 1 : ℝ) ≤ k + 1 := by exact_mod_cast (show 2 * l + 1 ≤ k + 1 by omega)
      nlinarith
    have hcat' : (4 * ((d - 1 : ℕ) : ℝ)) ^ l ≤
        (2 * l + 1) * (l + 1) * treeWalkCount d (2 * l) 0 := by
      exact_mod_cast hcat
    nlinarith [Nat.cast_nonneg (α := ℝ) (treeWalkCount d (2 * l) 0)]
  · rw [(odd_two_mul_add_one l).neg_one_pow, add_neg_cancel, mul_zero]
    positivity

/-- Cioabă's moment bound evaluated: the moment of the `d`-regular tree is at least
`(d + 2√(d - 1))^k / (2 (k + 1)²)`. -/
private theorem pow_div_le_sum_treeWalkCount (d k : ℕ) :
    ((d : ℝ) + 2 * √((d : ℝ) - 1)) ^ k / (2 * ((k : ℝ) + 1) ^ 2) ≤
      ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j * treeWalkCount d j 0 := by
  set s := 2 * √((d : ℝ) - 1)
  rw [div_le_iff₀ (by positivity)]
  -- `(d + s)^k + (d - s)^k = ∑_j C(k, j) d^(k - j) s^j (1 + (-1)^j)`, and `(d - s)^k ≥ 0`.
  have hexp : (s + d) ^ k + (-s + d) ^ k =
      ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j * (s ^ j * (1 + (-1) ^ j)) := by
    rw [add_pow, add_pow, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [neg_pow]; ring
  have hds : 0 ≤ (-s + d) ^ k := pow_nonneg (by linarith [two_mul_sqrt_le d]) k
  calc ((d : ℝ) + s) ^ k ≤ (s + d) ^ k + (-s + d) ^ k := by rw [add_comm (d : ℝ)]; linarith
    _ ≤ ∑ j ∈ range (k + 1), (d : ℝ) ^ (k - j) * k.choose j *
          (2 * ((k : ℝ) + 1) ^ 2 * treeWalkCount d j 0) := by
        rw [hexp]
        refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_mul_one_add_neg_one_pow_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ ↦ by ring

variable {G} in
/-- **Cioabă's counting bound.** In a `d`-regular graph on `n` vertices, for every `k` and every
`T ≥ -d`, the number `N` of adjacency eigenvalues greater than `T` satisfies
`n ((d + 2√(d - 1))^k / (2 (k + 1)²) - (T + d)^k) ≤ N (2d)^k`. -/
theorem IsRegularOfDegree.card_mul_sub_le_card_lt_adjEigenvalues_mul {d : ℕ}
    (hG : G.IsRegularOfDegree d) (k : ℕ) {T : ℝ} (hT : -d ≤ T) :
    (Fintype.card V : ℝ) *
        (((d : ℝ) + 2 * √((d : ℝ) - 1)) ^ k / (2 * ((k : ℝ) + 1) ^ 2) - (T + d) ^ k) ≤
      #{i | T < G.adjEigenvalues i} * (2 * d) ^ k := by
  -- Every shifted eigenvalue `λᵢ + d` lies in `[0, 2d]`.
  have hev := abs_adjEigenvalues_le_of_isRegularOfDegree hG
  have hlow : (Fintype.card V : ℝ) * (((d : ℝ) + 2 * √((d : ℝ) - 1)) ^ k /
      (2 * ((k : ℝ) + 1) ^ 2)) ≤ ∑ i, (G.adjEigenvalues i + d) ^ k :=
    (mul_le_mul_of_nonneg_left (pow_div_le_sum_treeWalkCount d k) (by positivity)).trans
      (G.card_mul_sum_treeWalkCount_le_sum_adjEigenvalues_add_pow (fun v ↦ (hG v).ge) k)
  have hhigh : ∑ i ∈ ({i | T < G.adjEigenvalues i} : Finset _), (G.adjEigenvalues i + d) ^ k ≤
      #{i | T < G.adjEigenvalues i} * (2 * d) ^ k := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i _ ↦ pow_le_pow_left₀ ?_ ?_ k
    · linarith [neg_abs_le (G.adjEigenvalues i), hev i]
    · linarith [le_abs_self (G.adjEigenvalues i), hev i]
  have hrest : ∑ i ∈ ({i | ¬T < G.adjEigenvalues i} : Finset _), (G.adjEigenvalues i + d) ^ k ≤
      Fintype.card V * (T + d) ^ k := by
    calc _ ≤ ∑ _i ∈ ({i | ¬T < G.adjEigenvalues i} : Finset _), (T + d) ^ k :=
          sum_le_sum fun i hi ↦ pow_le_pow_left₀
            (by linarith [neg_abs_le (G.adjEigenvalues i), hev i])
            (by linarith [not_lt.mp (mem_filter.mp hi).2]) k
      _ ≤ Fintype.card V * (T + d) ^ k := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) k)
          exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ T < G.adjEigenvalues i)] at hlow
  linarith

universe u

/-- **Serre's theorem.** For every degree `d` and every `ε > 0` there is `c > 0` such that every
`d`-regular graph on `n` vertices has at least `c n` adjacency eigenvalues, counted with
multiplicity, greater than `2 √(d - 1) - ε`. -/
theorem exists_pos_mul_le_card_lt_adjEigenvalues (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsRegularOfDegree d →
        c * Fintype.card V ≤ #{i | 2 * √((d : ℝ) - 1) - ε < G.adjEigenvalues i} := by
  set u := (d : ℝ) + 2 * √((d : ℝ) - 1)
  set T := 2 * √((d : ℝ) - 1) - ε
  rcases lt_or_ge T (-d) with hT | hT
  · -- Every eigenvalue is at least `-d > T`.
    refine ⟨1, one_pos, fun {V} _ _ G _ hG ↦ ?_⟩
    rw [one_mul, filter_true_of_mem fun i _ ↦ hT.trans_le ?_, card_univ, Fintype.card_fin]
    exact neg_le_of_abs_le (abs_adjEigenvalues_le_of_isRegularOfDegree hG i)
  -- Here `0 ≤ T + d = u - ε < u`, so `r = (T + d) / u < 1`; pick `k` with `2 (k + 1)² r^k < 1`.
  have hTd : 0 ≤ T + d := by linarith
  have hu : 0 < u := by linarith
  have hd : 0 < d := by
    by_contra! h
    obtain rfl := Nat.le_zero.mp h
    norm_num [u, Real.sqrt_eq_zero'] at hu
  set r := (T + d) / u
  have hr₀ : 0 ≤ r := div_nonneg hTd hu.le
  have hr₁ : r < 1 := (div_lt_one hu).mpr (by linarith)
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (abs_lt.mpr ⟨by linarith, hr₁⟩)
  obtain ⟨k, hk₁, hk⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))).exists
  have hkr : 2 * ((k : ℝ) + 1) ^ 2 * r ^ k < 1 := by
    have : (k : ℝ) + 1 ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
      linarith
    have : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    nlinarith [pow_nonneg hr₀ k]
  have hgap : 0 < u ^ k / (2 * ((k : ℝ) + 1) ^ 2) - (T + d) ^ k := by
    have hru : T + d = r * u := (div_mul_cancel₀ _ hu.ne').symm
    rw [sub_pos, lt_div_iff₀ (by positivity), hru]
    nlinarith [pow_pos hu k, mul_pow r u k]
  refine ⟨(u ^ k / (2 * ((k : ℝ) + 1) ^ 2) - (T + d) ^ k) / (2 * d) ^ k,
    div_pos hgap (by positivity), fun {V} _ _ G _ hG ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
  exact hG.card_mul_sub_le_card_lt_adjEigenvalues_mul k hT

end SimpleGraph
