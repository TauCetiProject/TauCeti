/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.NumberTheory.ExponentialSum.Interval
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Intervals

/-!
# The finite van der Corput inequality

For complex (more generally `RCLike`) numbers `b n` on the integers `M < n ≤ M + N` and an integer
`H ≥ 1`, van der Corput's inequality (Weyl differencing, the *A-process*) bounds the sum `∑ b n`
by the correlations

  `C(h) = ∑_{M < n ≤ M + N - h} b (n + h) * conj (b n)`

of `b` with its shifts:

  `H² ‖∑ b n‖² ≤ (N + H - 1) (H ∑ ‖b n‖² + 2 Re ∑_{h=1}^{H-1} (H - h) C(h))`.

The second factor on the right is the sum of the squared window sums `‖∑_{m - H < n ≤ m} b n‖²`
over the `N + H - 1` window positions `M < m ≤ M + N + H - 1`, so it is nonnegative. For
`b n = e(f(n))` the correlation `C(h)` is the exponential sum of the difference `f(x + h) - f(x)`,
which is how the inequality bounds exponential sums.

## Main results

* `TauCeti.sum_norm_sq_sum_Ioc_inter_Ioc_eq`: the sum of the squared window sums equals
  `H ∑ ‖b n‖² + 2 Re ∑_{h=1}^{H-1} (H - h) C(h)`, which is therefore nonnegative
  (`TauCeti.mul_sum_norm_sq_add_two_mul_re_sum_nonneg`).
* `TauCeti.sq_mul_norm_sum_Ioc_sq_le`: the finite van der Corput inequality, and
  `TauCeti.sq_mul_norm_sum_Ioc_sq_le_sum_norm`, its form with `‖C(h)‖` in place of the real part.
* `TauCeti.norm_sum_Ioc_floor_div_sq_le`: Arias de Reyna's normalised form over the integers of a
  real interval `(X, X + Y]`, for `‖b n‖ ≤ 1` and an integer `1 ≤ H ≤ Y`,
  `(‖∑ b n‖ / Y)² ≤ 4 / H + 4 / (H Y) Re (H⁻¹ ∑_{h=1}^{H-1} (H - h) C(h))`, and
  `TauCeti.norm_sum_Ioc_floor_div_sq_le_sum_norm`, its consequence
  `(‖∑ b n‖ / Y)² ≤ 4 / H + 4 / (H Y) ∑_{h=1}^{H-1} ‖C(h)‖`.
* `TauCeti.sum_Ioc_expTwoPiI_mul_conj_eq_intervalExpSum`: for `b n = e(f(n))` the correlation
  `C(r)` is the exponential sum of the difference `f(x + r) - f(x)`.
* `TauCeti.norm_intervalExpSum_div_sq_le`: the normalised form for the exponential sum
  `S = ∑_{X < n ≤ X + Y} e(f(n))`, `(‖S‖ / Y)² ≤ 4 / H + 4 / (H Y) ∑_{h=1}^{H-1} ‖S_h‖` with `S_h`
  the exponential sum of `f(x + h) - f(x)` over `X < n ≤ X + Y - h`.
* `TauCeti.norm_intervalExpSum_sq_le`: the A-process for the exponential sum
  `S = ∑_{a < n ≤ a + N} e(f(n))`,
  `‖S‖² ≤ (N - 1 + q) (N / q + (2 / q) ∑_{r=1}^{q-1} (1 - r / q) ‖S_r‖)` with `S_r` the
  exponential sum of `f(x + r) - f(x)` over `a < n ≤ a + N - r`.

## Implementation notes

Extending `b` by zero, `H ∑ b n` is the sum of the window sums, and Cauchy–Schwarz over the window
positions reduces the inequality to the window identity. Expanding the squared window sums, the
diagonal gives `H ∑ ‖b n‖²`, and the lag `h ≥ 1` occurs `H - h` times together with its conjugate.

## References

* S. W. Graham and G. Kolesnik, *Van der Corput's method of exponential sums*, London Mathematical
  Society Lecture Note Series 126, Cambridge University Press (1991), Chapter 2.
* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094
  (2024), Lemma 6.
* A. Yang, *Explicit bounds on ζ(s) in the critical strip and a zero-free region*, J. Math. Anal.
  Appl. (2024), Lemma 2.3.
-/

public section

open Finset RCLike
open scoped ComplexConjugate

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `n` in the interval `M < n ≤ M + N` and `j < H`, the integer `n + j` lies in the interval
`M < m ≤ M + N + H - 1` of window positions. -/
private theorem add_mem_Ioc_of_mem_Ioc {M n : ℤ} {N H j : ℕ} (hn : n ∈ Ioc M (M + N))
    (hj : j < H) : n + j ∈ Ioc M (M + N + H - 1) := by
  simp only [mem_Ioc] at hn ⊢
  omega

/-- Summing a product of two shifted zero extensions over the window positions picks out the pairs
`(n, n')` with `n - n' = k - j`. -/
private theorem sum_ite_mul_conj_ite_eq (b : ℤ → 𝕜) (M : ℤ) (N : ℕ) {H j : ℕ} (hj : j < H)
    (k : ℕ) :
    ∑ m ∈ Ioc M (M + N + H - 1), (if m - j ∈ Ioc M (M + N) then b (m - j) else 0) *
        conj (if m - k ∈ Ioc M (M + N) then b (m - k) else 0) =
      ∑ n ∈ Ioc M (M + N), ∑ n' ∈ Ioc M (M + N),
        if n = n' + ((k : ℤ) - j) then b n * conj (b n') else 0 := by
  simp_rw [← sum_ite_eq' (Ioc M (M + N)) _ b, map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' _ ↦ ?_
  have hmem := add_mem_Ioc_of_mem_Ioc hn hj
  calc _ = ∑ m ∈ Ioc M (M + N + H - 1),
        if m = n + j then (if n = n' + ((k : ℤ) - j) then b n * conj (b n') else 0) else 0 := by
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [apply_ite (starRingEnd 𝕜), map_zero]
        split_ifs <;> first | rfl | (exfalso; omega) | simp
    _ = _ := by simp [sum_ite_eq', hmem]

/-- Each shift by `j < H` of the zero extension of `b` off `M < n ≤ M + N` has the same sum over
the window positions as `b`. -/
private theorem sum_ite_sub_mem_Ioc_eq (b : ℤ → 𝕜) (M : ℤ) (N : ℕ) {H j : ℕ} (hj : j < H) :
    ∑ m ∈ Ioc M (M + N + H - 1), (if m - j ∈ Ioc M (M + N) then b (m - j) else 0) =
      ∑ n ∈ Ioc M (M + N), b n := by
  simp_rw [← sum_ite_eq' (Ioc M (M + N)) _ b]
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  calc _ = ∑ m ∈ Ioc M (M + N + H - 1), if m = n + j then b n else 0 :=
        sum_congr rfl fun m _ ↦ by split_ifs <;> first | rfl | (exfalso; omega)
    _ = b n := by simp [sum_ite_eq', add_mem_Ioc_of_mem_Ioc hn hj]

/-- **The window identity.** Extending `b` by zero off `M < n ≤ M + N`, the squared window sums
`‖∑_{m - H < n ≤ m} b n‖²` over the window positions `M < m ≤ M + N + H - 1` add up to
`H ∑ ‖b n‖² + 2 Re ∑_{h=1}^{H-1} (H - h) C(h)`, where
`C(h) = ∑_{M < n ≤ M + N - h} b (n + h) * conj (b n)`. -/
theorem sum_norm_sq_sum_Ioc_inter_Ioc_eq (b : ℤ → 𝕜) (M : ℤ) (N H : ℕ) :
    ∑ m ∈ Ioc M (M + N + H - 1), ‖∑ n ∈ Ioc M (M + N) ∩ Ioc (m - H) m, b n‖ ^ 2 =
      H * ∑ n ∈ Ioc M (M + N), ‖b n‖ ^ 2 +
        2 * re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
          ∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n)) := by
  set I := Ioc M (M + N)
  set c : ℤ → 𝕜 := fun x ↦ if x ∈ I then b x else 0
  -- The correlation of `b` at an integer lag `d`.
  set A : ℤ → 𝕜 := fun d ↦ ∑ n ∈ I, ∑ n' ∈ I, if n = n' + d then b n * conj (b n') else 0
  have hwin (m : ℤ) : ∑ n ∈ I ∩ Ioc (m - H) m, b n = ∑ j ∈ range H, c (m - j) :=
    sum_inter_Ioc_eq_sum_range I b m H
  have hA (d : ℤ) : A (-d) = conj (A d) := by
    simp only [A, map_sum, apply_ite (starRingEnd 𝕜), map_mul, conj_conj, map_zero]
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun n' _ ↦ ?_
    split_ifs <;> first | rfl | (exfalso; omega) | ring
  have hA0 : A 0 = ∑ n ∈ I, (‖b n‖ ^ 2 : 𝕜) := by
    simp only [A, add_zero, sum_ite_eq, ← mul_conj]
    exact sum_congr rfl fun n hn ↦ by simp [hn]
  have hAh (h : ℕ) : A h = ∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n) := by
    simp only [A]
    rw [sum_comm]
    simp only [sum_ite_eq']
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [I, mem_filter, mem_Ioc]
    omega
  have hcorr (j k : ℕ) (hj : j < H) :
      ∑ m ∈ Ioc M (M + N + H - 1), c (m - j) * conj (c (m - k)) = A ((k : ℤ) - j) :=
    sum_ite_mul_conj_ite_eq b M N hj k
  have key : ((∑ m ∈ Ioc M (M + N + H - 1), ‖∑ n ∈ I ∩ Ioc (m - H) m, b n‖ ^ 2 : ℝ) : 𝕜) =
      ∑ j ∈ range H, ∑ k ∈ range H, A ((k : ℤ) - j) := by
    push_cast
    simp_rw [← mul_conj, hwin, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ hcorr j k (mem_range.mp hj)
  -- Each lag `h ≥ 1` occurs together with its conjugate, giving twice the real part.
  have hfold : ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) =
      2 * (re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) * A h) : 𝕜) := by
    rw [← add_conj, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h hh ↦ ?_
    rw [hA, nsmul_eq_mul, Nat.cast_sub (mem_Ico.mp hh).2.le, map_mul, map_sub, map_natCast,
      map_natCast]
    ring
  rw [sum_range_sum_range_int_sub_eq, hA0, hfold] at key
  simp_rw [hAh] at key
  refine ofReal_injective (key.trans ?_)
  push_cast
  rw [nsmul_eq_mul]

/-- The second factor of the finite van der Corput inequality is nonnegative: it is the sum of the
squared window sums (`TauCeti.sum_norm_sq_sum_Ioc_inter_Ioc_eq`). -/
theorem mul_sum_norm_sq_add_two_mul_re_sum_nonneg (b : ℤ → 𝕜) (M : ℤ) (N H : ℕ) :
    0 ≤ H * ∑ n ∈ Ioc M (M + N), ‖b n‖ ^ 2 +
        2 * re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
          ∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n)) := by
  rw [← sum_norm_sq_sum_Ioc_inter_Ioc_eq]
  positivity

/-- **The finite van der Corput inequality.** For `b n` on the integers `M < n ≤ M + N` and
`C(h) = ∑_{M < n ≤ M + N - h} b (n + h) * conj (b n)`,
`H² ‖∑ b n‖² ≤ (N + H - 1) (H ∑ ‖b n‖² + 2 Re ∑_{h=1}^{H-1} (H - h) C(h))`. -/
theorem sq_mul_norm_sum_Ioc_sq_le (b : ℤ → 𝕜) (M : ℤ) (N H : ℕ) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc M (M + N), b n‖ ^ 2 ≤
      (N + H - 1 : ℝ) * (H * ∑ n ∈ Ioc M (M + N), ‖b n‖ ^ 2 +
        2 * re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
          ∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n))) := by
  set J := Ioc M (M + N + H - 1)
  set B := H * ∑ n ∈ Ioc M (M + N), ‖b n‖ ^ 2 + 2 * re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
    ∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n))
  -- `H ∑ b n` is the sum of the window sums over the `N + H - 1` window positions.
  have hsum : (H : 𝕜) * ∑ n ∈ Ioc M (M + N), b n =
      ∑ m ∈ J, ∑ n ∈ Ioc M (M + N) ∩ Ioc (m - H) m, b n := by
    simp_rw [sum_inter_Ioc_eq_sum_range (Ioc M (M + N)) b _ H]
    rw [sum_comm]
    trans ∑ _j ∈ range H, ∑ n ∈ Ioc M (M + N), b n
    · simp
    · exact sum_congr rfl fun j hj ↦ (sum_ite_sub_mem_Ioc_eq b M N (mem_range.mp hj)).symm
  have hcard : (#J : ℝ) * B ≤ (N + H - 1 : ℝ) * B := by
    rcases Nat.eq_zero_or_pos (N + H) with h | h
    · obtain ⟨rfl, rfl⟩ : N = 0 ∧ H = 0 := by omega
      simp [B]
    · have hJ : (#J : ℤ) = N + H - 1 := by
        rw [Int.card_Ioc, Int.toNat_of_nonneg (by omega)]
        ring
      have hJ' : (#J : ℝ) = N + H - 1 := by exact_mod_cast hJ
      rw [hJ']
  calc (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc M (M + N), b n‖ ^ 2
      = ‖∑ m ∈ J, ∑ n ∈ Ioc M (M + N) ∩ Ioc (m - H) m, b n‖ ^ 2 := by
        rw [← hsum, norm_mul, RCLike.norm_natCast, mul_pow]
    _ ≤ (∑ m ∈ J, ‖∑ n ∈ Ioc M (M + N) ∩ Ioc (m - H) m, b n‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ #J * ∑ m ∈ J, ‖∑ n ∈ Ioc M (M + N) ∩ Ioc (m - H) m, b n‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = #J * B := by rw [sum_norm_sq_sum_Ioc_inter_Ioc_eq]
    _ ≤ (N + H - 1 : ℝ) * B := hcard

/-- The weighted lag sum of the finite van der Corput inequality has real part at most the
weighted sum of the norms of the lags. -/
private theorem re_sum_Ico_mul_le (H : ℕ) (z : ℕ → 𝕜) :
    re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) * z h) ≤ ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖z h‖ := by
  refine (re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun h hh ↦ ?_))
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Ico.mp hh).2.le
  rw [norm_mul, show (H : 𝕜) - h = ((H - h : ℝ) : 𝕜) by push_cast; ring, norm_ofReal,
    abs_of_nonneg (sub_nonneg.mpr hhH)]

/-- **The finite van der Corput inequality with absolute values.** For `b n` on the integers
`M < n ≤ M + N` and `C(h) = ∑_{M < n ≤ M + N - h} b (n + h) * conj (b n)`,
`H² ‖∑ b n‖² ≤ (N + H - 1) (H ∑ ‖b n‖² + 2 ∑_{h=1}^{H-1} (H - h) ‖C(h)‖)`. -/
theorem sq_mul_norm_sum_Ioc_sq_le_sum_norm (b : ℤ → 𝕜) (M : ℤ) (N H : ℕ) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc M (M + N), b n‖ ^ 2 ≤
      (N + H - 1 : ℝ) * (H * ∑ n ∈ Ioc M (M + N), ‖b n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
          ‖∑ n ∈ Ioc M (M + N - h), b (n + h) * conj (b n)‖) := by
  refine (sq_mul_norm_sum_Ioc_sq_le b M N H).trans ?_
  rcases Nat.eq_zero_or_pos (N + H) with h | h
  · obtain ⟨rfl, rfl⟩ : N = 0 ∧ H = 0 := by omega
    simp
  · have hNH : (0 : ℝ) ≤ N + H - 1 := by
      rw [sub_nonneg]
      exact_mod_cast h
    gcongr
    exact re_sum_Ico_mul_le H _

/-- **Arias de Reyna's normalised van der Corput inequality.** Let `X` be real, `1 ≤ H ≤ Y` with
`H` an integer, and `‖b n‖ ≤ 1` on the integers `X < n ≤ X + Y`. With
`C(h) = ∑_{X < n, n + h ≤ X + Y} b (n + h) * conj (b n)`,
`(‖∑_{X < n ≤ X + Y} b n‖ / Y)² ≤ 4 / H + 4 / (H Y) Re (H⁻¹ ∑_{h=1}^{H-1} (H - h) C(h))`.
The real part of the weighted lag sum may be negative, and is kept with its sign. -/
theorem norm_sum_Ioc_floor_div_sq_le (b : ℤ → 𝕜) (X Y : ℝ) {H : ℕ} (hH : 0 < H)
    (hHY : (H : ℝ) ≤ Y) (hb : ∀ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, ‖b n‖ ≤ 1) :
    (‖∑ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, b n‖ / Y) ^ 2 ≤
      4 / H + 4 / (H * Y) * (re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
        ∑ n ∈ Ioc ⌊X⌋ (⌊X + Y⌋ - h), b (n + h) * conj (b n)) / H) := by
  set N := (⌊X + Y⌋ - ⌊X⌋).toNat
  set S := re (∑ h ∈ Ico 1 H, ((H : 𝕜) - h) *
    ∑ n ∈ Ioc ⌊X⌋ (⌊X + Y⌋ - h), b (n + h) * conj (b n))
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hY : 1 ≤ Y := hH₁.trans hHY
  have hfloor : ⌊X⌋ ≤ ⌊X + Y⌋ := Int.floor_mono (by linarith)
  have hK : ⌊X⌋ + (N : ℤ) = ⌊X + Y⌋ := by
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  -- The interval `(X, X + Y]` contains `N < Y + 1` integers.
  have hN : (N : ℝ) < Y + 1 := by
    have hNZ : ((N : ℤ) : ℝ) = (⌊X + Y⌋ : ℝ) - ⌊X⌋ := by
      rw [← hK]
      push_cast
      ring
    rw [← Int.cast_natCast, hNZ]
    linarith [Int.floor_le (X + Y), Int.lt_floor_add_one X]
  have hcore := sq_mul_norm_sum_Ioc_sq_le b ⌊X⌋ N H
  have hB := mul_sum_norm_sq_add_two_mul_re_sum_nonneg b ⌊X⌋ N H
  rw [hK] at hcore hB
  have hsq : ∑ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, ‖b n‖ ^ 2 ≤ N := by
    calc _ ≤ ∑ _n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, (1 : ℝ) :=
          sum_le_sum fun n hn ↦ pow_le_one₀ (norm_nonneg _) (hb n hn)
      _ = N := by simp [N, Int.card_Ioc]
  -- Enlarge `N + H - 1` to `2 Y` (the second factor is nonnegative), then `∑ ‖b n‖² ≤ N ≤ 2 Y`.
  have hmain : (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, b n‖ ^ 2 ≤ 4 * H * Y ^ 2 + 4 * Y * S := by
    calc _ ≤ _ := hcore
      _ ≤ 2 * Y * (H * ∑ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, ‖b n‖ ^ 2 + 2 * S) :=
          mul_le_mul_of_nonneg_right (by linarith) hB
      _ ≤ 2 * Y * (H * (2 * Y) + 2 * S) := by gcongr; linarith
      _ = 4 * H * Y ^ 2 + 4 * Y * S := by ring
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hrhs : (4 / H + 4 / (H * Y) * (S / H)) * Y ^ 2 = (4 * H * Y ^ 2 + 4 * Y * S) / H ^ 2 := by
    field_simp
  rw [hrhs, le_div_iff₀ (by positivity)]
  linarith

/-- **The normalised van der Corput inequality.** Let `X` be real, `1 ≤ H ≤ Y` with `H` an
integer, and `‖b n‖ ≤ 1` on the integers `X < n ≤ X + Y`. Then
`(‖∑_{X < n ≤ X + Y} b n‖ / Y)² ≤ 4 / H + 4 / (H Y) ∑_{h=1}^{H-1} ‖C(h)‖`, where
`C(h) = ∑_{X < n, n + h ≤ X + Y} b (n + h) * conj (b n)`. -/
theorem norm_sum_Ioc_floor_div_sq_le_sum_norm (b : ℤ → 𝕜) (X Y : ℝ) {H : ℕ} (hH : 0 < H)
    (hHY : (H : ℝ) ≤ Y) (hb : ∀ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, ‖b n‖ ≤ 1) :
    (‖∑ n ∈ Ioc ⌊X⌋ ⌊X + Y⌋, b n‖ / Y) ^ 2 ≤
      4 / H + 4 / (H * Y) *
        ∑ h ∈ Ico 1 H, ‖∑ n ∈ Ioc ⌊X⌋ (⌊X + Y⌋ - h), b (n + h) * conj (b n)‖ := by
  refine (norm_sum_Ioc_floor_div_sq_le b X Y hH hHY hb).trans ?_
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hYpos : (0 : ℝ) < Y := hHpos.trans_le hHY
  gcongr
  rw [div_le_iff₀ hHpos, sum_mul]
  refine (re_sum_Ico_mul_le H _).trans (sum_le_sum fun h _ ↦ ?_)
  rw [mul_comm]
  gcongr
  linarith [(h.cast_nonneg : (0 : ℝ) ≤ h)]

/-- The correlation `∑_{a < n ≤ K - r} e(f(n + r)) conj (e(f(n)))` of `e(f(n))` with its shift by
`r` is the exponential sum of the difference `f(x + r) - f(x)` over `a < n ≤ K - r`. -/
theorem sum_Ioc_expTwoPiI_mul_conj_eq_intervalExpSum (f : ℝ → ℝ) (a K : ℤ) (r : ℕ) :
    ∑ n ∈ Ioc a (K - r), expTwoPiI (f ((n + r : ℤ) : ℝ)) * conj (expTwoPiI (f n)) =
      intervalExpSum (fun x ↦ f (x + r) - f x) (a + 1) (K - r) := by
  have hfloor : ⌊(K : ℝ) - r⌋ = K - r := by
    exact_mod_cast Int.floor_intCast (R := ℝ) (K - r)
  rw [intervalExpSum_intCast_add_one, hfloor]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [conj_expTwoPiI, ← expTwoPiI_add, ← sub_eq_add_neg, Int.cast_add, Int.cast_natCast]

/-- **The normalised van der Corput inequality for an exponential sum.** For a real phase `f`,
real `X` and an integer `1 ≤ H ≤ Y`, the sum `S = ∑_{X < n ≤ X + Y} e(f(n))` satisfies
`(‖S‖ / Y)² ≤ 4 / H + 4 / (H Y) ∑_{h=1}^{H-1} ‖S_h‖`, where
`S_h = ∑_{X < n ≤ X + Y - h} e(f(n + h) - f(n))` is the exponential sum of the difference
`f(x + h) - f(x)`. -/
theorem norm_intervalExpSum_div_sq_le (f : ℝ → ℝ) (X Y : ℝ) {H : ℕ} (hH : 0 < H)
    (hHY : (H : ℝ) ≤ Y) :
    (‖intervalExpSum f (⌊X⌋ + 1) (X + Y)‖ / Y) ^ 2 ≤
      4 / H + 4 / (H * Y) * ∑ h ∈ Ico 1 H,
        ‖intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h)‖ := by
  have hvdc := norm_sum_Ioc_floor_div_sq_le_sum_norm (fun n : ℤ ↦ expTwoPiI (f n)) X Y hH hHY
    fun n _ ↦ by simp [norm_expTwoPiI]
  -- the interval `X < n ≤ X + Y - h` has the integer upper end `⌊X + Y⌋ - h`
  have hend (h : ℕ) : intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h) =
      intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) ((⌊X + Y⌋ : ℝ) - h) := by
    rw [intervalExpSum_def, intervalExpSum_def, Int.floor_sub_natCast, Int.floor_sub_natCast,
      Int.floor_intCast]
  simp only [sum_Ioc_expTwoPiI_mul_conj_eq_intervalExpSum] at hvdc
  simpa only [intervalExpSum_intCast_add_one, hend] using hvdc

/-- **The A-process.** For a real phase `f`, an integer `a` and an integer `q ≥ 1`, the exponential
sum `S = ∑_{a < n ≤ a + N} e(f(n))` satisfies
`‖S‖² ≤ (N - 1 + q) (N / q + (2 / q) ∑_{r=1}^{q-1} (1 - r / q) ‖S_r‖)`, where
`S_r = ∑_{a < n ≤ a + N - r} e(f(n + r) - f(n))` is the exponential sum of the difference
`f(x + r) - f(x)`. -/
theorem norm_intervalExpSum_sq_le (f : ℝ → ℝ) (a : ℤ) (N : ℕ) {q : ℕ} (hq : 0 < q) :
    ‖intervalExpSum f (a + 1) (a + N)‖ ^ 2 ≤
      (N - 1 + q : ℝ) * (N / q + 2 / q * ∑ r ∈ Ico 1 q, (1 - r / q : ℝ) *
        ‖intervalExpSum (fun x ↦ f (x + r) - f x) (a + 1) (a + N - r)‖) := by
  have hcore := sq_mul_norm_sum_Ioc_sq_le_sum_norm (fun n : ℤ ↦ expTwoPiI (f n)) a N q
  simp only [norm_expTwoPiI, one_pow, sum_const, Int.card_Ioc, add_sub_cancel_left,
    Int.toNat_natCast, nsmul_eq_mul, mul_one, sum_Ioc_expTwoPiI_mul_conj_eq_intervalExpSum]
    at hcore
  push_cast at hcore
  have hlhs : intervalExpSum f (a + 1) (a + N) = ∑ n ∈ Ioc a (a + N), expTwoPiI (f n) := by
    rw [intervalExpSum_intCast_add_one, ← Int.cast_natCast, ← Int.cast_add, Int.floor_intCast]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  -- Multiply through by `q²`, which turns the weights `1 - r / q` into `q - r`.
  have hlag : (q : ℝ) * ∑ r ∈ Ico 1 q, (1 - r / q : ℝ) *
      ‖intervalExpSum (fun x ↦ f (x + r) - f x) (a + 1) (a + N - r)‖ =
      ∑ r ∈ Ico 1 q, ((q : ℝ) - r) *
        ‖intervalExpSum (fun x ↦ f (x + r) - f x) (a + 1) (a + N - r)‖ := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ ↦ by field_simp
  rw [hlhs, ← mul_le_mul_iff_of_pos_left (pow_pos hqpos 2)]
  refine hcore.trans (le_of_eq ?_)
  rw [← hlag]
  field_simp
  ring

/-- Van der Corput's weighted estimate indexed from zero, with the overlap
of the original range and its translate expressed by natural subtraction. This is the range
form of `TauCeti.sq_mul_norm_sum_Ioc_sq_le_sum_norm`. -/
theorem sq_mul_norm_sum_range_sq_le_sum_norm (b : ℕ → 𝕜) {N H : ℕ} :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, b n‖ ^ 2 ≤
      (N + H - 1 : ℝ) * (H * ∑ n ∈ range N, ‖b n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
          ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖) := by
  let c (n : ℤ) := b (n - 1).toNat
  have ha := sq_mul_norm_sum_Ioc_sq_le_sum_norm c 0 N H
  have hcorr (h : ℕ) :
      ∑ n ∈ Ioc (0 : ℤ) (↑N - h), c (n + h) * conj (c n) =
        ∑ n ∈ range (N - h), b (n + h) * conj (b n) := by
    by_cases hle : h ≤ N
    · rw [← Int.natCast_sub hle, sum_Ioc_zero_natCast_eq_sum_range]
      refine sum_congr rfl fun n _ ↦ ?_
      have he : (((n : ℤ) + 1 + h) - 1).toNat = n + h := by omega
      simp only [c, he, add_sub_cancel_right, Int.toNat_natCast]
    · have hneg : (N : ℤ) - h ≤ 0 := by omega
      rw [Ioc_eq_empty_of_le hneg, Nat.sub_eq_zero_of_le (by omega : N ≤ h)]
      simp
  simp only [zero_add, sum_Ioc_zero_natCast_eq_sum_range] at ha
  have he : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
      ‖∑ n ∈ Ioc (0 : ℤ) (↑N - h), c (n + h) * conj (c n)‖ =
      ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
        ‖∑ n ∈ range (N - h), b (n + h) * conj (b n)‖ :=
    sum_congr rfl fun h _ ↦ by rw [hcorr h]
  rw [he] at ha
  simpa [c] using ha

end TauCeti
