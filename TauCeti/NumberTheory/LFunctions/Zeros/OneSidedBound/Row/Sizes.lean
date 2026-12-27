/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Factorial

/-!
# Logarithmic row costs of a theta lift chain

The cost of differentiating to order `r` at logarithmic scale `C` is `log(r!) + r C`.
For a row with extra boxes, the cost per box is controlled by the log of the row
length plus `C`. To remove the cap on row lengths, observe that at most `k - 1` rows
use the reference weight `w`. When the weight is large, its remaining factorial
absorbs the dependence of the excess on `w`. The total error is linear in the number
of diagrams, with no bound on the chain length.

The reference lengths and error budget are those in `New.Data.sum_rowSizeSum_le` of
`New/UpperBound/Size/ArchimedeanSize.lean` in lsernau/grh-lean (`72fead1`).
-/

public section

open Finset

namespace TauCeti

-- The first row has its own reference length, leaving only the indices 1, …, k − 1.
private theorem sum_row_cost_le_pred {n k a w u v B : ℕ} {C : ℝ} (hC : 0 ≤ C) (r : ℕ → ℕ)
    (hB : ∀ i < n, r i ≤ B)
    (hr : ∀ i < n, r i ≤ (if i = 0 then a else if i < k then w else 0) +
      ((if i = 0 then u else 0) + v)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    ∑ i ∈ range n, cost (r i) ≤ cost a + ((k - 1 : ℕ) : ℝ) * cost w +
      (Real.log (B : ℝ) + C) * (u + n * v) := by
  dsimp only
  let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
  have hcost (l : ℕ) : 0 ≤ cost l :=
    add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
  have hbox : 0 ≤ Real.log (B : ℝ) + C := add_nonneg (Real.log_natCast_nonneg _) hC
  have hrow (i : ℕ) (hi : i < n) :
      cost (r i) ≤ cost (if i = 0 then a else if i < k then w else 0) +
        (Real.log (B : ℝ) + C) * (((if i = 0 then u else 0) + v : ℕ) : ℝ) := by
    simpa only [cost, mul_comm (Real.log (B : ℝ) + C)] using
      Real.log_factorial_add_mul_le_of_le_add hC (hr i hi) (hB i hi)
  have hmain : (∑ i ∈ range n, cost (if i = 0 then a else if i < k then w else 0)) ≤
      cost a + ((k - 1 : ℕ) : ℝ) * cost w := by
    cases n with
    | zero => simpa using add_nonneg (hcost a) (mul_nonneg (Nat.cast_nonneg (k - 1)) (hcost w))
    | succ n =>
      have hs : (range n).filter (fun i ↦ i + 1 < k) ⊆ range (k - 1) := by
        intro i hi
        exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
      rw [sum_range_succ']
      have hz : cost 0 = 0 := by simp [cost]
      simp only [Nat.succ_ne_zero, ite_false, ite_true, apply_ite cost, hz, ← sum_filter, sum_const,
        nsmul_eq_mul]
      have hk : (((range n).filter (fun i ↦ i + 1 < k)).card : ℝ) ≤ (↑(k - 1) : ℝ) := by
        exact_mod_cast (card_le_card hs).trans_eq (card_range (k - 1))
      linarith only [mul_le_mul_of_nonneg_right hk (hcost w)]
  have hslack : (∑ i ∈ range n, ((if i = 0 then u else 0) + v : ℕ)) ≤ u + n * v := by
    cases n with
    | zero => simp
    | succ n => rw [sum_range_succ']; simp [Nat.succ_mul, add_assoc, add_comm]
  calc
    _ ≤ ∑ i ∈ range n, (cost (if i = 0 then a else if i < k then w else 0) +
          (Real.log (B : ℝ) + C) * (((if i = 0 then u else 0) + v : ℕ) : ℝ)) :=
      sum_le_sum fun i hi ↦ hrow i (mem_range.mp hi)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
      exact add_le_add hmain (mul_le_mul_of_nonneg_left (by exact_mod_cast hslack) hbox)

/-- Bound the cost of one lift diagram at one place by the cost of the first reference
row and at most `k` equal reference rows. Each extra box costs at most `log B + C`,
where `B` bounds the actual row lengths. The first row may have additional slack `u`
on top of the common per-row slack `v`. -/
theorem sum_row_cost_le {n k a w u v B : ℕ} {C : ℝ} (hC : 0 ≤ C) (r : ℕ → ℕ)
    (hB : ∀ i < n, r i ≤ B)
    (hr : ∀ i < n, r i ≤ (if i = 0 then a else if i < k then w else 0) +
      ((if i = 0 then u else 0) + v)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    ∑ i ∈ range n, cost (r i) ≤ cost a + k * cost w + (Real.log (B : ℝ) + C) * (u + n * v) := by
  refine (sum_row_cost_le_pred hC r hB hr).trans ?_
  have h : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right h
    (add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC))) _) _

-- The last S factors of w! pay for S extra boxes at a cost of log (w − S + 1) each.
private theorem slack_mul_log_le_log_factorial (w S : ℕ) :
    (S : ℝ) * Real.log ((w - S + 1 : ℕ) : ℝ) ≤ Real.log (w.factorial : ℝ) := by
  rcases le_total S w with h | h
  · have hp : (w - S + 1) ^ S ≤ w.factorial := by
      calc
        _ ≤ (w - S).factorial * (w - S + 1) ^ S :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ (w - S + S).factorial := Nat.factorial_mul_pow_le_factorial
        _ = _ := by rw [Nat.sub_add_cancel h]
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hp)
  · simpa [Nat.sub_eq_zero_of_le h] using Real.log_natCast_nonneg w.factorial

private theorem reference_cost_le {k w S : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    let cost := Real.log (w.factorial : ℝ) + w * C
    ((k - 1 : ℕ) : ℝ) * cost + S * Real.log (((if k = 0 then 0 else w) - S + 1 : ℕ) : ℝ) ≤
      k * cost := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_succ]
    have h := slack_mul_log_le_log_factorial w S
    rw [Nat.cast_succ] at h
    linarith only [h, mul_nonneg (Nat.cast_nonneg w) hC]

/-- No row cap is needed if one budgets `k` reference rows. At most `k - 1` use the weight
`w`, and the last factors of the spare `w!` cover the dependence on `w` of the cost per
extra box. The excess bound `(log (a + 2 S + 1) + C) S` is independent of `w`. -/
theorem sum_row_cost_le_of_slack {n k a w u v S : ℕ} {C : ℝ} (hC : 0 ≤ C) (r : ℕ → ℕ)
    (hS : u + n * v ≤ S)
    (hr : ∀ i < n, r i ≤ (if i = 0 then a else if i < k then w else 0) +
      ((if i = 0 then u else 0) + v)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    ∑ i ∈ range n, cost (r i) ≤ cost a + k * cost w +
      (Real.log ((a + 2 * S + 1 : ℕ) : ℝ) + C) * S := by
  let t := (if k = 0 then 0 else w) - S + 1
  have ht : 1 ≤ t := Nat.succ_pos _
  have hB (i : ℕ) (hi : i < n) : r i ≤ (a + 2 * S + 1) * t := by
    refine (hr i hi).trans ?_
    have hv : v ≤ n * v := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul, one_mul]
    have ha : a + 2 * S ≤ (a + 2 * S) * t := Nat.le_mul_of_pos_right _ ht
    refine le_trans ?_ (Nat.add_le_add_right ha t)
    unfold t
    split_ifs <;> omega
  have h := sum_row_cost_le_pred hC r hB hr
  dsimp only at h ⊢
  have hs : (u : ℝ) + n * (v : ℝ) ≤ S := by exact_mod_cast hS
  refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hs
    (add_nonneg (Real.log_natCast_nonneg _) hC)) _).trans ?_)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hc := reference_cost_le (k := k) (w := w) (S := S) hC
  dsimp only at hc
  unfold t
  linarith only [hc]

/-- Sum row costs without capping the row lengths or the number of lifts. The total
allowance per diagram is at most `3 b` boxes. Hence the error grows linearly with the
number of places and lifts, even for unbounded reference weights. -/
theorem _root_.Finset.sum_row_size_sum_le_add_linear_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (κ : ι → ℕ) (n : ℕ → ℕ) (r : ℕ → ι → ℕ → ℕ) {x x₁ b m k g : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hS : ∀ j < m, b + x * b / x₁ + n j * g ^ 2 ≤ 3 * b)
    (hrow : ∀ j < m, ∀ p i, i < n j →
      r j p i ≤ (if i = 0 then if p ∈ A then x * b else 0 else if i < k then κ p else 0) +
        ((if i = 0 then b + x * b / x₁ else 0) + g ^ 2)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    (∑ j ∈ range m, ∑ p : ι, ∑ i ∈ range (n j), cost (r j p i)) ≤
      m * (A.card * cost (x * b) + k * ∑ p : ι, cost (κ p)) +
        m * (Fintype.card ι * ((Real.log ((x * b + 2 * (3 * b) + 1 : ℕ) : ℝ) + C) * ↑(3 * b))) := by
  dsimp only
  let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
  let E := (Real.log ((x * b + 2 * (3 * b) + 1 : ℕ) : ℝ) + C) * ↑(3 * b)
  have hcost (j : ℕ) (hj : j ∈ range m) (p : ι) :
      (∑ i ∈ range (n j), cost (r j p i)) ≤
        (if p ∈ A then cost (x * b) else 0) + k * cost (κ p) + E := by
    have h := sum_row_cost_le_of_slack (a := if p ∈ A then x * b else 0) hC (r j p)
      (hS j (mem_range.mp hj)) (hrow j (mem_range.mp hj) p)
    have hz : cost 0 = 0 := by simp [cost]
    have h' : (∑ i ∈ range (n j), cost (r j p i)) ≤
        cost (if p ∈ A then x * b else 0) + k * cost (κ p) + E := by
      refine h.trans (add_le_add_right ?_ _)
      unfold E
      gcongr
      split <;> simp
    simpa only [apply_ite cost, hz] using h'
  calc
    _ ≤ ∑ _j ∈ range m, ∑ p : ι,
          ((if p ∈ A then cost (x * b) else 0) + k * cost (κ p) + E) :=
      sum_le_sum fun j hj ↦ sum_le_sum fun p _ ↦ hcost j hj p
    _ = m * (A.card * cost (x * b) + k * ∑ p : ι, cost (κ p) + Fintype.card ι * E) := by
      simp [sum_add_distrib, ← mul_sum, mul_add]
    _ = _ := mul_add _ _ _

/-- Assume `x ≤ x₁`, `x ≤ b`, `4 ≤ b` and `0 ≤ C ≤ 23 log b`. Under the row inequalities,
if each lift `j < m` has slack budget `n j * g² ≤ b`, the excess over the reference cost is
at most `78 m f b log b` for `m` lifts and `f` places. No separate row or chain cap is needed. -/
theorem _root_.Finset.sum_row_size_sum_le_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (κ : ι → ℕ) (n : ℕ → ℕ) (r : ℕ → ι → ℕ → ℕ) {x x₁ b m k g : ℕ} {C : ℝ}
    (hx₁ : x ≤ x₁) (hxb : x ≤ b) (hb : 4 ≤ b)
    (hC : 0 ≤ C) (hCb : C ≤ 23 * Real.log (b : ℝ))
    (hg : ∀ j < m, n j * g ^ 2 ≤ b)
    (hrow : ∀ j < m, ∀ p i, i < n j →
      r j p i ≤ (if i = 0 then if p ∈ A then x * b else 0 else if i < k then κ p else 0) +
        ((if i = 0 then b + x * b / x₁ else 0) + g ^ 2)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    (∑ j ∈ range m, ∑ p : ι, ∑ i ∈ range (n j), cost (r j p i)) ≤
      m * (A.card * cost (x * b) + k * ∑ p : ι, cost (κ p)) +
        m * (Fintype.card ι * (78 * Real.log (b : ℝ) * b)) := by
  have hlog : Real.log ((x * b + 2 * (3 * b) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (b : ℝ) := by
    have h : (4 : ℝ) ≤ b := by exact_mod_cast hb
    have hx : (x : ℝ) ≤ b := by exact_mod_cast hxb
    calc
      _ ≤ Real.log ((b : ℝ) ^ 3) := by
        apply Real.log_le_log (by positivity)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (b : ℝ))]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hdiv : x * b / x₁ ≤ b := Nat.div_le_of_le_mul (by
    simpa [mul_comm] using Nat.mul_le_mul_right b hx₁)
  have hS (j : ℕ) (hj : j < m) : b + x * b / x₁ + n j * g ^ 2 ≤ 3 * b := by
    have := hg j hj
    omega
  refine (Finset.sum_row_size_sum_le_add_linear_error A κ n r hC hS hrow).trans
    (add_le_add_right ?_ _)
  rw [Nat.cast_mul (3 : ℕ), Nat.cast_ofNat, ← mul_assoc _ (3 : ℝ) (b : ℝ)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith only [hlog, hCb]

/-- For `m ≤ x` and `13 ≤ log b`, the linear error in the row costs fits in half the
error unit `f x b (log b)³`, where `f` is the number of places. -/
theorem _root_.Finset.sum_row_size_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (κ : ι → ℕ) (n : ℕ → ℕ) (r : ℕ → ι → ℕ → ℕ) {x x₁ b m k g : ℕ} {C : ℝ}
    (hm : m ≤ x) (hx₁ : x ≤ x₁) (hxb : x ≤ b) (hb : 13 ≤ Real.log (b : ℝ))
    (hC : 0 ≤ C) (hCb : C ≤ 23 * Real.log (b : ℝ))
    (hg : ∀ j < m, n j * g ^ 2 ≤ b)
    (hrow : ∀ j < m, ∀ p i, i < n j →
      r j p i ≤ (if i = 0 then if p ∈ A then x * b else 0 else if i < k then κ p else 0) +
        ((if i = 0 then b + x * b / x₁ else 0) + g ^ 2)) :
    let cost := fun l : ℕ ↦ Real.log (l.factorial : ℝ) + l * C
    (∑ j ∈ range m, ∑ p : ι, ∑ i ∈ range (n j), cost (r j p i)) ≤
      m * (A.card * cost (x * b) + k * ∑ p : ι, cost (κ p)) +
        Fintype.card ι * (x * b : ℕ) * Real.log (b : ℝ) ^ 3 / 2 := by
  have hb₀ : 0 < b := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    norm_num at hb
  have hb₄ : 4 ≤ b := by
    have h : (14 : ℝ) ≤ b := by linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hb₀)]
    exact_mod_cast (by linarith : (4 : ℝ) ≤ b)
  refine (Finset.sum_row_size_sum_le_log A κ n r hx₁ hxb hb₄ hC hCb hg hrow).trans
    (add_le_add_right ?_ _)
  set L := Real.log (b : ℝ)
  have h : 78 * L ≤ L ^ 3 / 2 := by
    have hs : 156 ≤ L ^ 2 := by nlinarith only [hb, sq_nonneg (L - 13)]
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ L)]
  rw [Nat.cast_mul x]
  calc
    _ ≤ x * (Fintype.card ι * (L ^ 3 / 2 * b)) := by gcongr
    _ = _ := by ring

end TauCeti
