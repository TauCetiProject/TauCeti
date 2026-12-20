/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Discrepancy
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Nets
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.NumericalAnalysis.QuasiMonteCarlo.NetDiscrepancy

/-!
# The star discrepancy of `(t, s)`-sequences

The first `n` points of a `(t, s)`-sequence in base `b` have star discrepancy
`O((log n)^s / n)`. More precisely, if `n < b ^ M`, that is, if `n` has at most `M` digits in base
`b`, then

  `D*(x₀, …, x_{n-1}) ≤ (b - 1) b^{t+s} M^s / n`.

The points with indices `0 ≤ i < n` split along the base-`b` digits of `n` into at most `b - 1`
blocks of `b ^ m` consecutive points for each `m < M`, each starting at a multiple of `b ^ m`. The
number of points minus the expected number, in an anchored box, is additive over these blocks. A
block with `m > t` is a `(t, m, s)`-net, and by `TauCeti.IsNet.starDiscrepancy_le` it contributes at
most `(m + 1)^{s-1} b^{t+s-1}`. A block with `m ≤ t` contributes at most its size `b ^ m ≤ b ^ t`.

## Main results

* `TauCeti.IsTSSequence.starDiscrepancy_le`: `D* ≤ (b - 1) b^{t+s} M^s / n` for `0 < n < b ^ M`.
* `TauCeti.starDiscrepancy_tsSequence_le`: for `b ≥ 2` there is `C` with `D* ≤ C (log n)^s / n` for
  the first `n ≥ 2` points of every `(t, s)`-sequence in base `b`.

## References

* R. E. Caflisch, *Monte Carlo and quasi-Monte Carlo methods*, Acta Numerica 7 (1998), 1–49,
  p. 30.
* J. Dick, F. Y. Kuo, I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Definition 2.12, p. 146.
-/

public section

open Finset TauCeti.NumericalAnalysis

namespace TauCeti

variable {b t s n : ℕ}

/-- A sum over `q` consecutive blocks of length `B` and a remainder of length `r` is bounded by
`q` times a common bound for the blocks plus the modulus of the remainder. -/
private theorem abs_sum_range_mul_add_le {f : ℕ → ℝ} {β : ℝ} {A B q : ℕ} (r : ℕ)
    (h : ∀ j < q, |∑ i ∈ range B, f (A + j * B + i)| ≤ β) :
    |∑ i ∈ range (q * B + r), f (A + i)| ≤ q * β + |∑ i ∈ range r, f (A + q * B + i)| := by
  rw [sum_range_add, mul_comm q B, sum_range_mul_eq_sum_sum]
  simp only [← add_assoc, mul_comm B]
  refine (abs_add_le _ _).trans (add_le_add_left ((abs_sum_le_sum_abs _ _).trans ?_) _)
  simpa using sum_le_card_nsmul _ _ β fun j hj ↦ h j (mem_range.1 hj)

/-- **Splitting along the digits.** If the sums of `f` over the blocks `ℓ b^m ≤ i < (ℓ + 1) b^m`
are bounded by `β m`, then the sum over the first `n < b^M` indices of such a block for `m = M` is
bounded by `(b - 1) ∑_{m < M} β m`. -/
private theorem abs_sum_range_le_of_blocks {f : ℕ → ℝ} {β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m)
    (h : ∀ m ℓ, |∑ i ∈ range (b ^ m), f (ℓ * b ^ m + i)| ≤ β m) (M : ℕ) :
    ∀ ℓ n, n < b ^ M →
      |∑ i ∈ range n, f (ℓ * b ^ M + i)| ≤ ((b - 1 : ℕ) : ℝ) * ∑ m ∈ range M, β m := by
  induction M with
  | zero =>
    intro ℓ n hn
    simp [show n = 0 by simpa using hn]
  | succ M ih =>
    intro ℓ n hn
    have hpos : 0 < b ^ M := Nat.pos_of_ne_zero fun h0 ↦ by simp [pow_succ, h0] at hn
    have hq : n / b ^ M ≤ b - 1 :=
      Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hpos).2 (by rwa [pow_succ'] at hn))
    have hstart (j : ℕ) : ℓ * b ^ (M + 1) + j * b ^ M = (ℓ * b + j) * b ^ M := by ring
    have hsplit := abs_sum_range_mul_add_le (f := f) (β := β M) (A := ℓ * b ^ (M + 1))
      (B := b ^ M) (q := n / b ^ M) (n % b ^ M) fun j _ ↦ by rw [hstart]; exact h M _
    rw [Nat.div_add_mod', hstart] at hsplit
    have hrest := ih (ℓ * b + n / b ^ M) (n % b ^ M) (Nat.mod_lt _ hpos)
    have hq' : ((n / b ^ M : ℕ) : ℝ) * β M ≤ ((b - 1 : ℕ) : ℝ) * β M := by
      gcongr
      exact hβ M
    rw [sum_range_succ, mul_add]
    linarith

open Classical in
/-- `n` times the local discrepancy is the sum over the points of the indicator of the box minus
its volume. -/
private theorem natCast_mul_localDiscrepancy (P : Fin n → Fin s → ℝ) (y : Fin s → ℝ) :
    n * localDiscrepancy P y = ∑ i, ((if P i ∈ Set.Icc 0 y then 1 else 0) - ∏ j, y j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [localDiscrepancy_eq_card_div_sub_prod, mul_sub, mul_div_cancel₀ _ hn', sum_sub_distrib,
      sum_boole]
    simp

/-- A block of `b ^ m` points of a `(t, s)`-sequence starting at a multiple of `b ^ m` has local
discrepancy at most `(m + 1)^{s-1} b^{t+s} / b ^ m`. -/
private theorem IsTSSequence.abs_mul_localDiscrepancy_block_le {x : ℕ → Fin s → ℝ} (hb : 0 < b)
    (hx : IsTSSequence b t s x) {y : Fin s → ℝ} (hy : y ∈ Set.Icc 0 1) (m ℓ : ℕ) :
    |((b ^ m : ℕ) : ℝ) * localDiscrepancy (fun i : Fin (b ^ m) ↦ x (ℓ * b ^ m + i)) y| ≤
      (m + 1) ^ (s - 1) * b ^ (t + s) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  rw [abs_mul, Nat.abs_cast, Nat.cast_pow]
  rcases le_or_gt m t with hm | hm
  · calc
      _ ≤ (b : ℝ) ^ m * 1 := by gcongr; exact abs_localDiscrepancy_le_one _ hy
      _ ≤ 1 * (b : ℝ) ^ (t + s) := by
        rw [mul_one, one_mul]
        exact pow_le_pow_right₀ hb1 (by omega)
      _ ≤ _ := by
        gcongr
        exact one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  · have hnet := (ofReal_abs_localDiscrepancy_le_starDiscrepancy _ hy).trans
      (((isTSSequence_iff.1 hx).2 m hm ℓ).starDiscrepancy_le hb)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hpos, mul_comm] at hnet
    refine hnet.trans ?_
    gcongr
    exact Nat.sub_le _ _

/-- The number of points minus the expected number, for the first `n < b ^ M` points of a
`(t, s)`-sequence in dimension `s ≥ 1`. -/
private theorem IsTSSequence.abs_mul_localDiscrepancy_le {x : ℕ → Fin s → ℝ} (hb : 0 < b)
    (hs : s ≠ 0) (hx : IsTSSequence b t s x) {y : Fin s → ℝ} (hy : y ∈ Set.Icc 0 1) {M : ℕ}
    (hM : n < b ^ M) :
    |n * localDiscrepancy (fun i : Fin n ↦ x i) y| ≤
      ((b - 1 : ℕ) : ℝ) * (b ^ (t + s) * M ^ s) := by
  classical
  let f : ℕ → ℝ := fun i ↦ (if x i ∈ Set.Icc 0 y then 1 else 0) - ∏ j, y j
  have hf (N A : ℕ) : N * localDiscrepancy (fun i : Fin N ↦ x (A + i)) y =
      ∑ i ∈ range N, f (A + i) := by
    rw [natCast_mul_localDiscrepancy, ← Fin.sum_univ_eq_sum_range fun i ↦ f (A + i)]
  have h := abs_sum_range_le_of_blocks (b := b) (f := f)
    (β := fun m ↦ ((m : ℝ) + 1) ^ (s - 1) * b ^ (t + s)) (fun m ↦ by positivity)
    (fun m ℓ ↦ by rw [← hf]; exact hx.abs_mul_localDiscrepancy_block_le hb hy m ℓ) M 0 n hM
  rw [← hf] at h
  simp only [zero_mul, zero_add] at h
  refine h.trans ?_
  gcongr
  calc
    _ ≤ ∑ _m ∈ range M, (M : ℝ) ^ (s - 1) * b ^ (t + s) := by
      refine sum_le_sum fun m hm ↦ ?_
      gcongr
      exact_mod_cast mem_range.1 hm
    _ = b ^ (t + s) * M ^ s := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_pow_sub_one hs, mul_comm]

/-- **Discrepancy of `(t, s)`-sequences, explicit form.** If `0 < n < b ^ M`, the first `n` points
of a `(t, s)`-sequence in base `b` have star discrepancy at most `(b - 1) b^{t+s} M^s / n`. -/
theorem IsTSSequence.starDiscrepancy_le {x : ℕ → Fin s → ℝ} (hx : IsTSSequence b t s x)
    (hn : 0 < n) {M : ℕ} (hM : n < b ^ M) :
    starDiscrepancy (fun i : Fin n ↦ x i) ≤
      ENNReal.ofReal (((b : ℝ) - 1) * b ^ (t + s) * M ^ s / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · cases M <;> simp at hM
      omega
    · exact hb
  have hb1 : (0 : ℝ) ≤ b - 1 := by
    rw [sub_nonneg]
    exact_mod_cast hb
  refine NumericalAnalysis.starDiscrepancy_le _ fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne s 0 with rfl | hs
  · -- In dimension `0` the discrepancy vanishes.
    have h0 : localDiscrepancy (fun i : Fin n ↦ x i) y = 0 := by
      rw [localDiscrepancy_eq_card_div_sub_prod, filter_true_of_mem fun i _ ↦ by
        simp [Subsingleton.elim (x i) 0, Subsingleton.elim y 0]]
      simp [hn'.ne']
    rw [h0, abs_zero]
    positivity
  · have h := hx.abs_mul_localDiscrepancy_le hb hs hy hM
    rw [abs_mul, Nat.abs_cast, Nat.cast_sub hb, Nat.cast_one, ← mul_assoc] at h
    rwa [le_div_iff₀ hn', mul_comm]

/-- **Discrepancy of `(t, s)`-sequences.** For a base `b ≥ 2` and `t, s` there is `C` such that the
first `n ≥ 2` points of every `(t, s)`-sequence in base `b` have star discrepancy at most
`C (log n)^s / n`. -/
theorem starDiscrepancy_tsSequence_le {b : ℕ} (hb : 2 ≤ b) (t s : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ → Fin s → ℝ, IsTSSequence b t s x → ∀ n : ℕ, 2 ≤ n →
      starDiscrepancy (fun i : Fin n ↦ x i) ≤ ENNReal.ofReal (C * Real.log n ^ s / n) := by
  refine ⟨((b : ℝ) - 1) * b ^ (t + s) * (2 / Real.log 2) ^ s, fun x hx n hn ↦
    (hx.starDiscrepancy_le (by omega) (Nat.lt_pow_succ_log_self hb n)).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb1 : (0 : ℝ) ≤ b - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn'
  -- `n` has at most `log n / log 2 + 1 ≤ 2 log n / log 2` digits.
  have hdigits : ((Nat.log b n + 1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * Real.log n := by
    have h1 : (Nat.log b n : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      calc (2 : ℝ) ^ Nat.log b n ≤ (b : ℝ) ^ Nat.log b n := by gcongr
        _ ≤ n := by exact_mod_cast Nat.pow_log_le_self b (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    push_cast
    linarith
  rw [mul_assoc _ ((2 / Real.log 2) ^ s), ← mul_pow]
  gcongr

end TauCeti
