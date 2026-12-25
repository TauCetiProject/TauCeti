/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Multiset.Powerset

/-!
# Sub-multisets of prescribed total weight

Let the entries of a multiset `s` carry natural number weights `w x ≤ a`. If the total weight of
`s` is large compared with `N`, and `N` is divisible enough, then some sub-multiset of `s` has
total weight exactly `N`. Both conditions are needed: the weights `2, 2, 3` have total `7 ≥ 6` but
no sub-multiset of weight `6`, and weights `2` never add up to an odd number.

The quantitative form, `Multiset.exists_le_sum_map_eq_of_dvd_chain`, takes a chain of moduli
`B 0 ∣ B 1 ∣ ⋯ ∣ B a ∣ N` with `v ∣ B v` for `1 ≤ v ≤ a`, and asks the total weight to exceed `N`
by `∑_{1 ≤ v ≤ a} (B v - v)`. The proof removes the entries of the largest weight `a` in blocks of
`B a / a`, which keeps the remaining target divisible by `B (a - 1)`, and recurses on the smaller
weights. Two choices of the chain give the forms used for coefficient ideals in resolution of
singularities:

* `Multiset.exists_le_sum_map_eq_of_factorial_dvd`: an excess of `a!` suffices when `a! ∣ N`;
* `Multiset.exists_le_sum_map_eq_of_forall_dvd`: an excess of `(a - 1)·m` suffices when `m ∣ N`
  for a common multiple `m` of `1, …, a`.

Applied repeatedly, either form splits a multiset of total weight at least `j·N` into `j` parts
of weight at least `N` each, provided the excess is at most `N`. For the products of iterated
derivative ideals defining the coefficient ideals `G_j(I, a)` of an ideal `I`, this gives
`G_N(I, a)^j = G_{jN}(I, a)` for `N = a!` and for `N = r·m` with `r ≥ a - 1`, the identities of
Kollár's Claim 99.9 and Aside 99.10.

## References

* J. Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332, Claim 99.9 and
  Aside 99.10.
-/

public section

namespace Multiset

variable {α : Type*}

/-- A sub-multiset of entries of weight `b` has total weight `b` times its cardinality. -/
private theorem sum_map_eq_card_mul_of_forall_eq (w : α → ℕ) {b : ℕ} {t : Multiset α}
    (ht : ∀ x ∈ t, w x = b) : (t.map w).sum = card t * b := by
  simp [map_congr rfl ht]

/-- The inductive step of `Multiset.exists_le_sum_map_eq_of_dvd_chain`: the entries of `s₀` have
the top weight `b`, and in `s₁` every target `N'` divisible by `B'` is attained once the total
weight of `s₁` exceeds it by `E`. If `b ∣ B`, `B' ∣ B` and `B ∣ N`, then `N` is attained in
`s₀ + s₁` once the total weight exceeds it by `E + (B - b)`. -/
private theorem exists_le_add_sum_map_eq (w : α → ℕ) {b B B' E N : ℕ} {s₀ s₁ : Multiset α}
    (hs₀ : ∀ x ∈ s₀, w x = b) (hb : 0 < b) (hbB : b ∣ B) (hB' : B' ∣ B) (hN : B ∣ N)
    (h₁ : ∀ N', B' ∣ N' → N' + E ≤ (s₁.map w).sum → ∃ t ≤ s₁, (t.map w).sum = N')
    (hsum : N + E + (B - b) ≤ card s₀ * b + (s₁.map w).sum) :
    ∃ t ≤ s₀ + s₁, (t.map w).sum = N := by
  obtain ⟨m, rfl⟩ := hbB
  by_cases hc : N ≤ card s₀ * b
  · -- Enough entries of weight `b`: take `N / b` of them.
    obtain ⟨q, rfl⟩ : b ∣ N := (dvd_mul_right b m).trans hN
    obtain ⟨t, hts, htc⟩ := exists_le_card_eq (n := q) (s := s₀)
      (Nat.le_of_mul_le_mul_left (by rwa [mul_comm _ b] at hc) hb)
    refine ⟨t, hts.trans (le_add_right s₀ s₁), ?_⟩
    rw [sum_map_eq_card_mul_of_forall_eq w fun x hx ↦ hs₀ x (mem_of_le hts hx), htc, mul_comm]
  · -- Otherwise take `⌊c / m⌋ · m` of them, where `c = card s₀`, and find the rest in `s₁`: the
    -- remaining target is still divisible by `B'`.
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hc <| by
      subst h; rw [mul_zero, zero_dvd_iff] at hN; omega
    set q := card s₀ / m
    set r := card s₀ % m
    have hqr : m * q + r = card s₀ := Nat.div_add_mod _ _
    have hr : r < m := Nat.mod_lt _ hm0
    obtain ⟨u, hus, huc⟩ := exists_le_card_eq (n := q * m) (s := s₀)
      (by rw [← hqr, mul_comm]; omega)
    have hwu : (u.map w).sum = q * (b * m) := by
      rw [sum_map_eq_card_mul_of_forall_eq w fun x hx ↦ hs₀ x (mem_of_le hus hx), huc]
      ring
    -- Bounds with the products as atoms for `omega`.
    have h1 : card s₀ * b = q * (b * m) + r * b := by rw [← hqr]; ring
    have h2 : r * b + b ≤ b * m := by
      rw [← add_one_mul, mul_comm]
      exact Nat.mul_le_mul_left _ hr
    obtain ⟨t, hts, htw⟩ := h₁ (N - q * (b * m))
      (Nat.dvd_sub (hB'.trans hN) (hB'.mul_left q)) (by omega)
    refine ⟨u + t, add_le_add hus hts, ?_⟩
    rw [map_add, sum_add, hwu, htw]
    omega

/-- **Sub-multisets of exact weight.** Let the entries of `s` have weights `w x ≤ a`, and let `B`
be a chain of moduli: `v ∣ B v` for `1 ≤ v ≤ a`, `B v ∣ B (v + 1)` for `v < a`, and `B a ∣ N`.
If the total weight of `s` is at least `N + ∑_{1 ≤ v ≤ a} (B v - v)`, then some sub-multiset of
`s` has total weight exactly `N`. -/
theorem exists_le_sum_map_eq_of_dvd_chain (w : α → ℕ) (B : ℕ → ℕ) {a N : ℕ}
    (hdvd : ∀ v ∈ Finset.Icc 1 a, v ∣ B v) (hchain : ∀ v < a, B v ∣ B (v + 1)) (hN : B a ∣ N)
    {s : Multiset α} (hs : ∀ x ∈ s, w x ≤ a)
    (hsum : N + ∑ v ∈ Finset.Icc 1 a, (B v - v) ≤ (s.map w).sum) :
    ∃ t ≤ s, (t.map w).sum = N := by
  induction a generalizing N s with
  | zero =>
    -- All weights vanish, so `N = 0`.
    have h0 : (s.map w).sum = 0 := sum_eq_zero fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact Nat.le_zero.mp (hs x hx)
    exact ⟨0, zero_le s, by simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      add_zero, h0, Nat.le_zero] at hsum; simp [hsum]⟩
  | succ a ih =>
    -- Split `s` into the entries `s₀` of the largest weight `a + 1` and the others `s₁`.
    have hs₀₁ : s.filter (w · = a + 1) + s.filter (¬w · = a + 1) = s := filter_add_not _ s
    rw [← hs₀₁]
    refine exists_le_add_sum_map_eq w (E := ∑ v ∈ Finset.Icc 1 a, (B v - v))
      (fun x hx ↦ (mem_filter.mp hx).2) a.succ_pos
      (hdvd (a + 1) (by simp)) (hchain a a.lt_succ_self) hN (fun N' hN' hsum' ↦ ?_) ?_
    · refine ih (fun v hv ↦ hdvd v (by simp only [Finset.mem_Icc] at hv ⊢; omega))
        (fun v hv ↦ hchain v (by omega)) hN' (fun x hx ↦ ?_) hsum'
      have := hs x (mem_of_le (filter_le _ s) hx)
      have := (mem_filter.mp hx).2
      omega
    · rw [← sum_map_eq_card_mul_of_forall_eq w fun x hx ↦ (mem_filter.mp hx).2, ← sum_add,
        ← map_add, hs₀₁, add_assoc, ← Finset.sum_Icc_succ_top (show 1 ≤ a + 1 by omega)]
      exact hsum

/-- If `a! ∣ N` and the entries of `s` have weights at most `a`, with total weight at least
`N + a!`, then some sub-multiset of `s` has total weight exactly `N`. -/
theorem exists_le_sum_map_eq_of_factorial_dvd (w : α → ℕ) {a N : ℕ} (hN : a.factorial ∣ N)
    {s : Multiset α} (hs : ∀ x ∈ s, w x ≤ a)
    (hsum : N + a.factorial ≤ (s.map w).sum) :
    ∃ t ≤ s, (t.map w).sum = N := by
  -- The chain `B v = v!` for `v ≤ 3` and `B v = v!/2` for `v ≥ 4`, whose excess is at most `a!`.
  set B : ℕ → ℕ := fun v ↦ if v < 4 then v.factorial else v.factorial / 2
  have two_dvd (v : ℕ) (hv : 2 ≤ v) : 2 ∣ v.factorial := Nat.dvd_factorial two_pos hv
  have hfac (v : ℕ) : (v + 1).factorial = (v + 1) * v.factorial := Nat.factorial_succ v
  have hdvd : ∀ v ∈ Finset.Icc 1 a, v ∣ B v := by
    intro v hv
    simp only [Finset.mem_Icc] at hv
    simp only [B]
    split_ifs with h
    · exact Nat.dvd_factorial (by omega) le_rfl
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ v by omega)
      rw [hfac, Nat.mul_div_assoc _ (two_dvd v (by omega))]
      exact dvd_mul_right _ _
  have hchain : ∀ v, B v ∣ B (v + 1) := by
    intro v
    simp only [B]
    split_ifs with h₁ h₂ h₂
    · exact Nat.factorial_dvd_factorial (by omega)
    · obtain rfl : v = 3 := by omega
      simp [Nat.factorial]
    · omega
    · rw [hfac, Nat.mul_div_assoc _ (two_dvd v (by omega))]
      exact dvd_mul_left _ _
  have hBa : B a ∣ a.factorial := by
    simp only [B]
    split_ifs
    · exact dvd_rfl
    · exact Nat.div_dvd_of_dvd (two_dvd a (by omega))
  have hexcess : ∀ a, ∑ v ∈ Finset.Icc 1 a, (B v - v) ≤ a.factorial := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases h : a + 1 < 4
      · have ha : a < 3 := by omega
        interval_cases a <;> simp [B, Finset.sum_Icc_succ_top, Nat.factorial]
      · have hB : B (a + 1) = (a + 1).factorial / 2 := by simp [B, h]
        have h4 : 4 * a.factorial ≤ (a + 1).factorial := by
          rw [hfac]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
  exact exists_le_sum_map_eq_of_dvd_chain w B hdvd (fun v _ ↦ hchain v) (hBa.trans hN) hs
    ((Nat.add_le_add_left (hexcess a) N).trans hsum)

/-- Let `m` be a common multiple of `1, …, a` with `m ∣ N`. If the entries of `s` have weights
at most `a`, with total weight at least `N + (a - 1)·m`, then some sub-multiset of `s` has total
weight exactly `N`. -/
theorem exists_le_sum_map_eq_of_forall_dvd (w : α → ℕ) {a m N : ℕ}
    (hm : ∀ v ∈ Finset.Icc 1 a, v ∣ m) (hN : m ∣ N) {s : Multiset α}
    (hs : ∀ x ∈ s, w x ≤ a) (hsum : N + (a - 1) * m ≤ (s.map w).sum) :
    ∃ t ≤ s, (t.map w).sum = N := by
  -- The chain `B v = 1` for `v ≤ 1` and `B v = m` for `v ≥ 2`: no excess at the weight `1`.
  set B : ℕ → ℕ := fun v ↦ if v ≤ 1 then 1 else m
  have hdvd : ∀ v ∈ Finset.Icc 1 a, v ∣ B v := by
    intro v hv
    simp only [B]
    split_ifs with h
    · rw [Nat.dvd_one]
      simp only [Finset.mem_Icc] at hv
      omega
    · exact hm v hv
  have hchain : ∀ v, B v ∣ B (v + 1) := by
    intro v
    simp only [B]
    split_ifs <;> first | exact dvd_rfl | exact one_dvd _ | omega
  have hBN : B a ∣ N := by
    simp only [B]
    split_ifs
    · exact one_dvd _
    · exact hN
  have hexcess : ∀ a, ∑ v ∈ Finset.Icc 1 a, (B v - v) ≤ (a - 1) * m := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      rcases a with _ | a
      · simp [B]
      · have hB : B (a + 2) = m := by simp [B]
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [hB, show (a + 1) * m = a * m + m by ring]
        omega
  exact exists_le_sum_map_eq_of_dvd_chain w B hdvd (fun v _ ↦ hchain v) hBN hs
    ((Nat.add_le_add_left (hexcess a) N).trans hsum)

end Multiset
