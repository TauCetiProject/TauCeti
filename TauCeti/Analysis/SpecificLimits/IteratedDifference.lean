/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Sum

/-!
# Counting functions whose `n`-th difference is eventually constant

Let `g_0, …, g_n : ℝ → ℕ`, with `g_0, …, g_{n-1}` vanishing on the negative reals and each
`g_{j+1}` the backward difference `g_{j+1}(t) = g_j(t) - g_j(t - 1)` of the previous one. If `g_n`
is monotone and `g_0(t) / tⁿ → v`, then `g_n` is eventually equal to `n! v`
(`TauCeti.eventually_natCast_eq_factorial_mul_of_tendsto_div_pow`).

This is the shape of the Hilbert functions of a graded algebra modulo successive terms of a
regular sequence of elements of degree one: `g_j(t)` is the dimension of the part of degree at
most `t` modulo the first `j` terms, and the regularity of the `(j+1)`-st term gives the
difference relation. The conclusion computes the dimension of the quotient by `n` such elements
from the leading coefficient of the Hilbert function of the algebra. The degrees may be real
numbers, as for the Newton filtration of a Laurent polynomial.

When the terms of the regular sequence are not homogeneous, only an inequality
`g_{j+1}(t) + g_j(t - d) ≤ g_j(t)` survives. It still lowers the order of growth by one at each step
(`TauCeti.isBigO_pow_of_add_le`), which is enough for finiteness of the quotient.

## Proof

Summing the difference relation, `g_j(t) = ∑_{i ≥ 0} g_{j+1}(t - i)`, so `g_0(t)` is a sum of
values of `g_n` weighted by binomial coefficients. A lower bound `c` for `g_n` on `[s, ∞)` gives
`g_0(t) ≥ c · C(⌊t - s⌋ + n, n)`, hence `c / n! ≤ v`; this bounds `g_n`, which is therefore
eventually equal to its supremum `c`. An upper bound `c` for `g_n` gives
`g_0(t) ≤ c · C(⌊t⌋ + n, n)`, hence `v ≤ c / n!`.
-/

public section

open Asymptotics Filter Topology
open scoped Nat

namespace TauCeti

variable {n : ℕ} {g : ℕ → ℝ → ℕ}

/-- If `g_j(t) = g_{j+1}(t) + g_j(t - 1)` and `g_j` vanishes on negative reals, then `g_j(t)` is
the sum of the values `g_{j+1}(t - i)`, `0 ≤ i < N`, for every `N > t`. -/
private theorem eq_sum_range_of_eq_add {j : ℕ} (h0 : ∀ t < 0, g j t = 0)
    (hdiff : ∀ t, g j t = g (j + 1) t + g j (t - 1)) (N : ℕ) (t : ℝ) (ht : t < N) :
    g j t = ∑ i ∈ Finset.range N, g (j + 1) (t - i) := by
  induction N generalizing t with
  | zero => simp [h0 t (by simpa using ht)]
  | succ N ih =>
    rw [hdiff t, ih (t - 1) (by push_cast at ht; linarith), Finset.sum_range_succ', add_comm]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, sub_sub]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (1 : ℝ)])

/-- A lower bound for `g_{n-k}` by binomial coefficients, from a lower bound `c` for `g_n` on
`[s, ∞)`. -/
private theorem mul_choose_le (h0 : ∀ j < n, ∀ t < 0, g j t = 0)
    (hdiff : ∀ j < n, ∀ t, g j t = g (j + 1) t + g j (t - 1)) {s : ℝ} (hs : 0 ≤ s) {c : ℕ}
    (hc : ∀ t, s ≤ t → c ≤ g n t) :
    ∀ k ≤ n, ∀ (N : ℕ) (t : ℝ), s + N ≤ t → c * (N + k).choose k ≤ g (n - k) t := by
  intro k
  induction k with
  | zero =>
    intro _ N t ht
    simpa using hc t (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  | succ k ih =>
    intro hk N t ht
    have hN : N ≤ ⌊t⌋₊ := Nat.le_floor (by linarith)
    rw [eq_sum_range_of_eq_add (h0 _ (by omega)) (hdiff _ (by omega)) (⌊t⌋₊ + 1) t
      (by push_cast; exact Nat.lt_floor_add_one t), show n - (k + 1) + 1 = n - k by omega,
      ← Nat.sum_range_sub_add_choose, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ih (by omega) (N - i) (t - i) ?_)
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]
    linarith

/-- An upper bound for `g_{n-k}` by binomial coefficients, from an upper bound `c` for `g_n`. -/
private theorem le_mul_choose (h0 : ∀ j < n, ∀ t < 0, g j t = 0)
    (hdiff : ∀ j < n, ∀ t, g j t = g (j + 1) t + g j (t - 1)) {c : ℕ} (hc : ∀ t, g n t ≤ c) :
    ∀ k ≤ n, ∀ (N : ℕ) (t : ℝ), t < N + 1 → g (n - k) t ≤ c * (N + k).choose k := by
  intro k
  induction k with
  | zero => intro _ N t _; simpa using hc t
  | succ k ih =>
    intro hk N t ht
    rw [eq_sum_range_of_eq_add (h0 _ (by omega)) (hdiff _ (by omega)) (N + 1) t
      (by exact_mod_cast ht),
      show n - (k + 1) + 1 = n - k by omega, ← Nat.sum_range_sub_add_choose, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ih (by omega) (N - i) (t - i) ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]
    linarith

/-- `c (t + a)ⁿ / (n! tⁿ) → c / n!` as `t → ∞`. -/
private theorem tendsto_mul_add_pow_div_pow (c a : ℝ) :
    Tendsto (fun t : ℝ ↦ c * (t + a) ^ n / n ! / t ^ n) atTop (𝓝 (c / n !)) := by
  have h : Tendsto (fun t : ℝ ↦ c / n ! * (1 + a * t⁻¹) ^ n) atTop
      (𝓝 (c / n ! * (1 + a * 0) ^ n)) :=
    (((tendsto_inv_atTop_zero.const_mul a).const_add 1).pow n).const_mul _
  rw [mul_zero, add_zero, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [show 1 + a * t⁻¹ = (t + a) / t by field_simp, div_pow]
  field_simp

/-- A lower bound `c` for `g_n` on `[s, ∞)` gives `c / n! ≤ v`. -/
private theorem div_factorial_le_of_le (h0 : ∀ j < n, ∀ t < 0, g j t = 0)
    (hdiff : ∀ j < n, ∀ t, g j t = g (j + 1) t + g j (t - 1)) {v : ℝ}
    (hlim : Tendsto (fun t ↦ (g 0 t : ℝ) / t ^ n) atTop (𝓝 v)) {s : ℝ} (hs : 0 ≤ s) {c : ℕ}
    (hc : ∀ t, s ≤ t → c ≤ g n t) : (c : ℝ) / n ! ≤ v := by
  refine le_of_tendsto_of_tendsto (tendsto_mul_add_pow_div_pow (c : ℝ) (-s)) hlim ?_
  filter_upwards [eventually_ge_atTop s, eventually_gt_atTop 0] with t hst ht
  gcongr
  set N := ⌊t - s⌋₊
  have key := mul_choose_le h0 hdiff hs hc n le_rfl N t
    (by linarith [Nat.floor_le (sub_nonneg.2 hst)])
  rw [Nat.sub_self] at key
  calc (c : ℝ) * (t + -s) ^ n / n ! ≤ c * (((N + n + 1 - n : ℕ) : ℝ) ^ n / n !) := by
        rw [mul_div_assoc, show N + n + 1 - n = N + 1 by omega]
        gcongr
        · linarith
        · push_cast
          linarith [Nat.lt_floor_add_one (t - s)]
    _ ≤ c * ((N + n).choose n : ℝ) := by gcongr; exact Nat.pow_le_choose n (N + n)
    _ ≤ g 0 t := by exact_mod_cast key

/-- An upper bound `c` for `g_n` gives `v ≤ c / n!`. -/
private theorem le_div_factorial_of_le (h0 : ∀ j < n, ∀ t < 0, g j t = 0)
    (hdiff : ∀ j < n, ∀ t, g j t = g (j + 1) t + g j (t - 1)) {v : ℝ}
    (hlim : Tendsto (fun t ↦ (g 0 t : ℝ) / t ^ n) atTop (𝓝 v)) {c : ℕ} (hc : ∀ t, g n t ≤ c) :
    v ≤ (c : ℝ) / n ! := by
  refine le_of_tendsto_of_tendsto hlim (tendsto_mul_add_pow_div_pow (c : ℝ) n) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  gcongr
  set N := ⌊t⌋₊
  have key := le_mul_choose h0 hdiff hc n le_rfl N t (Nat.lt_floor_add_one t)
  rw [Nat.sub_self] at key
  calc (g 0 t : ℝ) ≤ c * ((N + n).choose n : ℝ) := by exact_mod_cast key
    _ ≤ c * (((N + n : ℕ) : ℝ) ^ n / n !) := by gcongr; exact Nat.choose_le_pow_div n (N + n)
    _ ≤ c * (t + n) ^ n / n ! := by
        rw [mul_div_assoc]
        gcongr
        push_cast
        linarith [Nat.floor_le ht.le]

/-- **Counting functions with an eventually constant `n`-th difference.** Let
`g_0, …, g_n : ℝ → ℕ` satisfy `g_j(t) = g_{j+1}(t) + g_j(t - 1)` and vanish on the negative reals
for `j < n`, so that `g_{j+1}` is the backward difference of `g_j`. If `g_n` is monotone and
`g_0(t) / tⁿ → v`, then `g_n(t) = n! v` for all large `t`. -/
theorem eventually_natCast_eq_factorial_mul_of_tendsto_div_pow
    (h0 : ∀ j < n, ∀ t < 0, g j t = 0) (hdiff : ∀ j < n, ∀ t, g j t = g (j + 1) t + g j (t - 1))
    (hmono : Monotone (g n)) {v : ℝ}
    (hlim : Tendsto (fun t ↦ (g 0 t : ℝ) / t ^ n) atTop (𝓝 v)) :
    ∀ᶠ t in atTop, (g n t : ℝ) = n ! * v := by
  have hfact : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  -- `g_n` is bounded by `n! v`, so it attains its supremum `c`
  have hbdd : BddAbove (Set.range (g n)) := by
    refine ⟨⌊n ! * v⌋₊, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine Nat.le_floor ?_
    have := div_factorial_le_of_le h0 hdiff hlim (le_max_right s 0) fun t ht ↦ hmono ht
    rw [div_le_iff₀ hfact] at this
    have h1 : (g n s : ℝ) ≤ g n (max s 0) := by exact_mod_cast hmono (le_max_left s 0)
    linarith
  obtain ⟨s₀, hs₀⟩ := Nat.sSup_mem (Set.range_nonempty (g n)) hbdd
  have hc_upper : ∀ t, g n t ≤ sSup (Set.range (g n)) := fun t ↦ le_csSup hbdd ⟨t, rfl⟩
  have hc_lower : ∀ t, max s₀ 0 ≤ t → sSup (Set.range (g n)) ≤ g n t :=
    fun t ht ↦ hs₀ ▸ hmono ((le_max_left _ _).trans ht)
  -- comparing with `g_0(t) / tⁿ → v` from both sides gives `c = n! v`
  have hv := le_antisymm (le_div_factorial_of_le h0 hdiff hlim hc_upper)
    (div_factorial_le_of_le h0 hdiff hlim (le_max_right _ _) hc_lower)
  filter_upwards [eventually_ge_atTop (max s₀ 0)] with t ht
  rw [hv, mul_div_cancel₀ _ hfact.ne', le_antisymm (hc_upper t) (hc_lower t ht)]

/-- If `g` is monotone and `g(t) + f(t - d) ≤ f(t)` with `d ≤ 0`, then `g = 0`: the inequality can
be iterated to the right of a fixed `t`. -/
private theorem eq_zero_of_add_le {f g : ℝ → ℕ} {d : ℝ} (hd : d ≤ 0) (hg : Monotone g)
    (h : ∀ t, g t + f (t - d) ≤ f t) (t : ℝ) : g t = 0 := by
  have key : ∀ (N : ℕ) (t : ℝ), N * g t ≤ f t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro t
      have h1 := Nat.mul_le_mul_left N (hg (show t ≤ t - d by linarith))
      linarith [h t, ih (t - d)]
  by_contra hne
  have := Nat.le_mul_of_pos_right (f t + 1) (Nat.pos_of_ne_zero hne)
  linarith [key (f t + 1) t]

/-- If `g` is monotone and `g(t) + f(t - d) ≤ f(t)` with `0 ≤ d`, then summing the inequality over
the `N` steps from `t` to `t + N d` gives `N g(t) ≤ f(t + N d)`. -/
private theorem mul_le_of_add_le {f g : ℝ → ℕ} {d : ℝ} (hd : 0 ≤ d) (hg : Monotone g)
    (h : ∀ t, g t + f (t - d) ≤ f t) (N : ℕ) (t : ℝ) : N * g t ≤ f (t + N * d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := h (t + (N + 1 : ℕ) * d)
    rw [show t + (N + 1 : ℕ) * d - d = t + N * d by push_cast; ring] at h1
    have h2 := hg (show t ≤ t + (N + 1 : ℕ) * d by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + 1)) hd])
    linarith

/-- **A difference inequality lowers the order of growth by one.** If `g : ℝ → ℕ` is monotone,
`g(t) + f(t - d) ≤ f(t)` for all `t`, and `f(t) = O(t^{m+1})` as `t → ∞`, then `g(t) = O(t^m)`. -/
theorem isBigO_pow_of_add_le {f g : ℝ → ℕ} {d : ℝ} {m : ℕ} (hg : Monotone g)
    (h : ∀ t, g t + f (t - d) ≤ f t)
    (hf : (fun t ↦ (f t : ℝ)) =O[atTop] fun t ↦ t ^ (m + 1)) :
    (fun t ↦ (g t : ℝ)) =O[atTop] fun t ↦ t ^ m := by
  rcases le_total d 0 with hd | hd
  · simpa [eq_zero_of_add_le hd hg h] using isBigO_zero _ _
  obtain ⟨C, hC, hfC⟩ := hf.exists_nonneg
  obtain ⟨T, hT⟩ := eventually_atTop.1 hfC.bound
  refine IsBigO.of_bound (C * (1 + 2 * d) ^ (m + 1)) ?_
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1] with t htT ht
  -- compare `f` at `t` and at `t + N d`, with `N = ⌈t⌉₊` between `t` and `2 t`
  have hN := Nat.le_ceil t
  have hN' : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht)]
  have hNd : 0 ≤ (⌈t⌉₊ : ℝ) * d := by positivity
  have hbound := hT (t + ⌈t⌉₊ * d) (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le ht)
  calc t * g t ≤ ⌈t⌉₊ * g t := by gcongr
    _ ≤ f (t + ⌈t⌉₊ * d) := by exact_mod_cast mul_le_of_add_le hd hg h ⌈t⌉₊ t
    _ ≤ C * (t + ⌈t⌉₊ * d) ^ (m + 1) := hbound
    _ ≤ C * (t + 2 * t * d) ^ (m + 1) := by gcongr
    _ = t * (C * (1 + 2 * d) ^ (m + 1) * t ^ m) := by
      rw [show t + 2 * t * d = t * (1 + 2 * d) by ring, mul_pow]
      ring

end TauCeti
