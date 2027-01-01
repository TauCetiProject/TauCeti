/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sequences controlled along multiples of the index

Suppose that a real sequence `a` grows by at most a constant factor `K ≥ 0` when its index is at
most doubled: `a n ≤ K * a m` for `m ≤ n ≤ 2 * m`. Then `a n ≤ K ^ j * a m` for `m ≤ n ≤ 2 ^ j * m`,
so `a` has at most polynomial growth. Such a factor `K ^ j` is absorbed by a doubly exponential one,
since `K ^ j * q ^ 2 ^ j → 0` for `|q| < 1`. An estimate of the form `u n ≤ B + c * u m`, with
`0 ≤ c < 1` and a smaller index `m`, then bounds `u` from above. Together these facts bound a
product `a n * I n` when `I n` decays at least exponentially in `n / m` relative to `I m`.

## Main results

* `TauCeti.le_pow_mul_of_forall_le_mul`: iteration of a bound over one doubling of the index.
* `TauCeti.tendsto_pow_mul_pow_pow_atTop_nhds_zero`: `K ^ j * q ^ b ^ j → 0` for `|q| < 1 < b`.
* `Real.summable_pow_mul_pow_pow`: these terms are summable.
* `TauCeti.bddAbove_range_of_forall_exists_le_add_mul`: a sequence whose late terms satisfy
  `u n ≤ B + c * u m` for some `m < n`, with `0 ≤ c < 1`, is bounded above.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- If `u n ≤ K * u m` whenever `N ≤ m ≤ n ≤ 2 * m`, with `K ≥ 0`, then `u n ≤ K ^ j * u m` whenever
`N ≤ m ≤ n ≤ 2 ^ j * m`. The sequence `u` may take negative values. -/
theorem le_pow_mul_of_forall_le_mul {u : ℕ → ℝ} {K : ℝ} {N : ℕ} (hK : 0 ≤ K)
    (h : ∀ m ≥ N, ∀ n ≥ m, n ≤ 2 * m → u n ≤ K * u m) (j : ℕ) {m n : ℕ} (hm : N ≤ m)
    (hmn : m ≤ n) (hn : n ≤ 2 ^ j * m) : u n ≤ K ^ j * u m := by
  induction j generalizing m n with
  | zero =>
    obtain rfl : n = m := by omega
    simp
  | succ j ih =>
    -- Pass through `2 * m` if `2 * m ≤ n`; otherwise use `h` once, and `u m ≤ K ^ j * u m`.
    rcases le_total n (2 * m) with hn2 | hn2
    · calc u n ≤ K * u m := h m hm n hmn hn2
        _ ≤ K * (K ^ j * u m) := by
          gcongr
          exact ih hm le_rfl (Nat.le_mul_of_pos_left _ (by positivity))
        _ = K ^ (j + 1) * u m := by ring
    · calc u n ≤ K ^ j * u (2 * m) := ih (by omega) hn2 (by rwa [← mul_assoc, ← pow_succ])
        _ ≤ K ^ j * (K * u m) := by gcongr; exact h m hm _ (by omega) le_rfl
        _ = K ^ (j + 1) * u m := by ring

/-- A doubly exponential decay absorbs every exponential growth: `K ^ j * q ^ b ^ j → 0` as `j → ∞`
for every real `K`, every `|q| < 1` and every natural `b > 1`. -/
theorem tendsto_pow_mul_pow_pow_atTop_nhds_zero (K : ℝ) {q : ℝ} (hq : |q| < 1) {b : ℕ}
    (hb : 1 < b) : Tendsto (fun j : ℕ ↦ K ^ j * q ^ b ^ j) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |K| (Nat.one_lt_cast.2 hb : (1 : ℝ) < b)
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := |q|) (by rwa [abs_abs])).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)
  refine squeeze_zero_norm (fun j ↦ ?_) hlim
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, Function.comp_apply, Nat.cast_pow]
  rw [pow_right_comm]
  gcongr

/-- A series with doubly exponentially decaying terms converges, also with exponentially growing
coefficients: `K ^ j * q ^ b ^ j` is summable for every real `K`, every `|q| < 1` and every natural
`b > 1`. -/
theorem _root_.Real.summable_pow_mul_pow_pow (K : ℝ) {q : ℝ} (hq : |q| < 1) {b : ℕ} (hb : 1 < b) :
    Summable fun j : ℕ ↦ K ^ j * q ^ b ^ j := by
  have h := (tendsto_pow_mul_pow_pow_atTop_nhds_zero (2 * K) hq hb).isBigO_one ℝ
  refine summable_of_isBigO_nat summable_geometric_two
    ((h.mul (Asymptotics.isBigO_refl (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop)).congr
      (fun j ↦ ?_) fun j ↦ one_mul _)
  rw [mul_right_comm, ← mul_pow]
  congr 2
  ring

/-- If, for some `0 ≤ c < 1`, every late term of a real sequence `u` satisfies `u n ≤ B + c * u m`
for some `m < n`, then `u` is bounded above. -/
theorem bddAbove_range_of_forall_exists_le_add_mul {u : ℕ → ℝ} {B c : ℝ} {N : ℕ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (h : ∀ n ≥ N, ∃ m < n, u n ≤ B + c * u m) : BddAbove (Set.range u) := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iio N).image u).bddAbove
  refine ⟨max M (B / (1 - c)), Set.forall_mem_range.2 fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with hn | hn
    · exact le_max_of_le_left (hM ⟨n, hn, rfl⟩)
    · obtain ⟨m, hm, hmn⟩ := h n hn
      set C := max M (B / (1 - c))
      have hB : B ≤ C * (1 - c) := (div_le_iff₀ (sub_pos.2 hc1)).1 (le_max_right _ _)
      calc u n ≤ B + c * u m := hmn
        _ ≤ C * (1 - c) + c * C := by gcongr; exact ih m hm
        _ = C := by ring

end TauCeti
