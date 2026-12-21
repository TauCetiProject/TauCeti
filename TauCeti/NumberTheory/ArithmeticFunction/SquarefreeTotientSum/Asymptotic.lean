/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Kernel
public import TauCeti.NumberTheory.Harmonic.Remainder
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.NumberTheory.ArithmeticFunction.Defs
import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import TauCeti.NumberTheory.ArithmeticFunction.EulerProduct
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# An explicit asymptotic for the squarefree reciprocal-totient sum

Write `S(u) = ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`, the diagonal sum of the large sieve. This file proves
Büthe's explicit asymptotic

`S(u) = log u + γ + ∑_p log p / (p (p - 1)) + O*(58 / √u)`,

which he states for `u ≥ 10⁹`, for every real `u > 0`. As a consequence `S(u) ≥ log u + 1.07`
for `u ≥ 10⁹`, so Montgomery and Vaughan's lower bound `S(u) ≥ log u + 1.07` for every `u ≥ 6`,
which their weighted large sieve uses to prove the Brun–Titchmarsh inequality with constant `2`,
is equivalent to its finite range `6 ≤ u < 10⁹` (`TauCeti.MVDiagonalFiniteRange`).

The exact form `TauCeti.sum_Icc_moebius_sq_div_totient_eq` expresses the error as
`∑_d h(d) R₁(u / d)`, where `h` is the multiplicative kernel `TauCeti.squarefreeTotientKernel`
and `R₁` the harmonic remainder `TauCeti.harmonicRemainder`. With `g(n) = μ(n)² / (n φ(n))`, the
kernel satisfies `|h(n)| ≤ ∑_{a b² = n} g(a) g(b)`, so the error is at most a double sum over
`a` and `b`. For fixed `a`, write `v = u / a`; the bounds `|R₁(y)| ≤ 6 / (11 y)` for `y ≥ 1` and
`|R₁(y)| ≤ 0.9105 y^{-1/3}` for `y > 0` bound the sum over `b` by
`(6/11 + 4 · 0.9105) (∑_k g(k)) / √v`, after `g(b) ≤ b⁻² ∑_{k ∣ b} μ(k)² / φ(k)`. The sum over `a`
then carries the weight `√a`, and the two series `∑ g(k) ≤ 2.045` and `∑ g(a) √a ≤ 5.97` are
bounded by their Euler products, evaluated at the primes up to `17` and estimated beyond.

## Main results

* `TauCeti.sum_Icc_moebius_sq_div_totient_eq_add_tsum`: the exact form
  `S(u) = log u + γ + ∑_p log p / (p (p - 1)) + ∑_d h(d) R₁(u / d)`.
* `TauCeti.abs_sum_Icc_moebius_sq_div_totient_sub_le`: the explicit asymptotic above.
* `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`: `log u + 1.07 ≤ S(u)` for `u ≥ 10⁹`.
* `TauCeti.MVDiagonalFiniteRange`: the finite-range proposition `log u + 1.07 ≤ S(u)` for
  `6 ≤ u < 10⁹`, and `TauCeti.mvDiagonalFiniteRange_iff`, its equivalence with the bound for
  every `u ≥ 6`.

## References

* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), Lemma 4.5.
* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Lemma 7.
-/

public section

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Nat

namespace TauCeti

/-! ### The error as a series of harmonic remainders -/

/-- The series `∑_d h(d) R₁(u / d)` converges absolutely, since
`|R₁(u / d)| ≤ 0.9105 (d / u)^{1/3}` and `∑ |h(d)| d^{1/3}` converges. -/
private theorem summable_abs_squarefreeTotientKernel_mul_abs_harmonicRemainder {u : ℝ}
    (hu : 0 < u) :
    Summable fun d : ℕ ↦ |squarefreeTotientKernel d| * |harmonicRemainder (u / d)| := by
  refine ((summable_abs_squarefreeTotientKernel_mul_rpow (σ := 1 / 3) (by norm_num)).mul_left
    (0.9105 * u ^ (-(1 / 3 : ℝ)))).of_nonneg_of_le (fun d ↦ by positivity) fun d ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hR := abs_harmonicRemainder_le_rpow (div_pos hu hd₀)
  rw [div_rpow hu.le hd₀.le, rpow_neg hd₀.le, div_inv_eq_mul] at hR
  calc |squarefreeTotientKernel d| * |harmonicRemainder (u / d)|
      ≤ |squarefreeTotientKernel d| * (0.9105 * (u ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hR (abs_nonneg _)
    _ = 0.9105 * u ^ (-(1 / 3 : ℝ)) * (|squarefreeTotientKernel d| * (d : ℝ) ^ (1 / 3 : ℝ)) := by
        ring

/-- **The exact form of the diagonal sum through harmonic remainders.** For every real `u > 0`,
`∑_{1 ≤ q ≤ u} μ(q)² / φ(q) = log u + γ + ∑_p log p / (p (p - 1)) + ∑_d h(d) R₁(u / d)`, where
`h` is `TauCeti.squarefreeTotientKernel` and `R₁` is `TauCeti.harmonicRemainder`. -/
theorem sum_Icc_moebius_sq_div_totient_eq_add_tsum {u : ℝ} (hu : 0 < u) :
    ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q =
      log u + eulerMascheroniConstant + ∑' p : Nat.Primes, log p / ((p : ℝ) * (p - 1)) +
        ∑' d : ℕ, squarefreeTotientKernel d * harmonicRemainder (u / d) := by
  set N := ⌊u⌋₊
  have hs : Summable fun d : ℕ ↦ squarefreeTotientKernel d * harmonicRemainder (u / d) :=
    Summable.of_norm (by simpa only [norm_mul, Real.norm_eq_abs] using
      summable_abs_squarefreeTotientKernel_mul_abs_harmonicRemainder hu)
  rw [sum_Icc_moebius_sq_div_totient_eq hu, ← hs.sum_add_tsum_nat_add (N + 1), range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), Nat.cast_zero, ArithmeticFunction.map_zero,
    zero_mul, zero_add, Nat.succ_eq_add_one, zero_add, Finset.Ico_add_one_right_eq_Icc]
  -- Beyond `N = ⌊u⌋`, the harmonic sum is empty and `R₁(u / d) = log (d / u) - γ`.
  have htail (n : ℕ) : squarefreeTotientKernel (n + (N + 1)) *
      (log (((n + (N + 1) : ℕ) : ℝ) / u) - eulerMascheroniConstant) =
        squarefreeTotientKernel (n + (N + 1)) *
          harmonicRemainder (u / ((n + (N + 1) : ℕ) : ℝ)) := by
    have hlt : u < ((n + (N + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one u
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [harmonicRemainder_of_lt_one ((div_lt_one (hu.trans hlt)).2 hlt), ← log_inv, inv_div]
  rw [tsum_congr htail]
  simp only [harmonicRemainder_def]
  ring

/-! ### A multiplicative majorant of the kernel -/

/-- The multiplicative function `g(n) = μ(n)² / (n φ(n))`, which majorizes the kernel through
`|h(n)| ≤ ∑_{d² ∣ n} g(n / d²) g(d)`. -/
private noncomputable def kernelMajorant : ArithmeticFunction ℝ :=
  (moebiusSqDivTotient ℝ).pmul (invId ℝ)

private theorem kernelMajorant_apply (n : ℕ) :
    kernelMajorant n = (μ n : ℝ) ^ 2 / φ n / n := by
  rw [kernelMajorant, pmul_apply, moebiusSqDivTotient_apply, invId_apply, div_eq_mul_inv _ (n : ℝ)]

private theorem isMultiplicative_kernelMajorant : kernelMajorant.IsMultiplicative :=
  isMultiplicative_moebiusSqDivTotient.pmul isMultiplicative_invId

private theorem kernelMajorant_nonneg (n : ℕ) : 0 ≤ kernelMajorant n := by
  rw [kernelMajorant_apply]
  positivity

private theorem kernelMajorant_apply_prime {p : ℕ} (hp : p.Prime) :
    kernelMajorant p = 1 / ((p : ℝ) * (p - 1)) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.one_lt.ne')
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [kernelMajorant_apply, moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le]
  push_cast
  field_simp

private theorem kernelMajorant_eq_zero_of_not_squarefree {n : ℕ} (hn : ¬Squarefree n) :
    kernelMajorant n = 0 := by
  rw [kernelMajorant_apply, moebius_eq_zero_of_not_squarefree hn]
  simp

/-- The kernel is majorized by the convolution of `g` with its dilation by squares:
`|h(n)| ≤ (g * g_□)(n)`. Both sides are multiplicative, and at a prime power the right side
contains the term `g(p) = |h(p)| = |h(p²)|`. -/
private theorem abs_squarefreeTotientKernel_le (n : ℕ) :
    |squarefreeTotientKernel n| ≤ (kernelMajorant * kernelMajorant.dilateSq) n := by
  have hg := isMultiplicative_kernelMajorant
  refine isMultiplicative_squarefreeTotientKernel.abs_apply_le_of_prime_pow
    (hg.mul hg.dilateSq) (fun p k hp hk ↦ ?_) n
  have hterm (i j : ℕ) : 0 ≤ kernelMajorant (p ^ i) * kernelMajorant.dilateSq (p ^ j) :=
    mul_nonneg (kernelMajorant_nonneg _) (by
      rw [dilateSq_apply]
      split_ifs
      exacts [kernelMajorant_nonneg _, le_rfl])
  have hpos : 0 < 1 / ((p : ℝ) * (p - 1)) := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact one_div_pos.2 (by nlinarith)
  rw [mul_apply_prime_pow _ _ hp]
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · -- the term `g(p) g_□(1)`
    refine le_trans ?_ (single_le_sum (fun ij _ ↦ hterm ij.1 ij.2)
      (mem_antidiagonal.2 rfl : ((1, 0) : ℕ × ℕ) ∈ antidiagonal 1))
    simp only [pow_one, pow_zero]
    rw [squarefreeTotientKernel_apply_prime hp, abs_of_pos hpos, dilateSq_apply_one, hg.map_one,
      mul_one, kernelMajorant_apply_prime hp]
  · -- the term `g(1) g_□(p²)`
    refine le_trans ?_ (single_le_sum (fun ij _ ↦ hterm ij.1 ij.2)
      (mem_antidiagonal.2 rfl : ((0, 2) : ℕ × ℕ) ∈ antidiagonal 2))
    simp only [pow_zero]
    rw [squarefreeTotientKernel_apply_prime_sq hp, abs_neg, abs_of_pos hpos, hg.map_one, one_mul,
      dilateSq_apply_sq, kernelMajorant_apply_prime hp]
  · rw [squarefreeTotientKernel_apply_prime_pow_of_three_le hp hk3, abs_zero]
    exact sum_nonneg fun ij _ ↦ hterm ij.1 ij.2

/-! ### The sum over the square part -/

/-- `∑_{m < j ≤ J} j^{-4/3} ≤ 3 m^{-1/3}` for every natural `m ≠ 0`. -/
private theorem sum_Ioc_rpow_neg_four_thirds_le {m : ℕ} (hm : m ≠ 0) (J : ℕ) :
    ∑ j ∈ Ioc m J, (j : ℝ) ^ (-(4 / 3) : ℝ) ≤ 3 * (m : ℝ) ^ (-(1 / 3) : ℝ) := by
  have h := sum_Ioc_rpow_le_of_lt_neg_one (α := -(4 / 3)) (by norm_num) hm J
  rw [show -(4 / 3 : ℝ) + 1 = -(1 / 3) by norm_num] at h
  exact h.trans_eq (by ring)

/-- `⌊t⌋^{-1/3} ≤ (4/3) t^{-1/3}` for every real `t ≥ 1`, since `t ≤ 2 ⌊t⌋` and
`2^{1/3} ≤ 4/3`. -/
private theorem natFloor_rpow_neg_one_third_le {t : ℝ} (ht1 : 1 ≤ t) :
    (⌊t⌋₊ : ℝ) ^ (-(1 / 3) : ℝ) ≤ 4 / 3 * t ^ (-(1 / 3) : ℝ) := by
  have ht : 0 < t := by linarith
  have hm : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.one_le_floor_iff t |>.2 ht1
  have htm : t ≤ 2 * ⌊t⌋₊ := by linarith [Nat.lt_floor_add_one t]
  have hcube : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 4 / 3 := by
    have h3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3 : ℝ),
      sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ) - 4 / 3)]
  have h1 : (2 * ⌊t⌋₊ : ℝ) ^ (-(1 / 3) : ℝ) ≤ t ^ (-(1 / 3) : ℝ) :=
    rpow_le_rpow_of_nonpos ht htm (by norm_num)
  rw [mul_rpow (by norm_num) (by linarith), rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    inv_mul_le_iff₀ (rpow_pos_of_pos (by norm_num) _)] at h1
  nlinarith [rpow_nonneg ht.le (-(1 / 3) : ℝ)]

/-- `∑_{t < j ≤ J} j^{-4/3} ≤ 4 t^{-1/3}` for every real `t > 0`. -/
private theorem sum_Ioc_filter_lt_rpow_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ∑ j ∈ (Ioc 0 J).filter (fun j : ℕ ↦ t < j), (j : ℝ) ^ (-(4 / 3) : ℝ) ≤
      4 * t ^ (-(1 / 3) : ℝ) := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- every `j ≥ 1` counts, and `t^{-1/3} ≥ 1`
    have hone : 1 ≤ t ^ (-(1 / 3) : ℝ) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by norm_num)
    have hsub : (Ioc 0 J).filter (fun j : ℕ ↦ t < j) ⊆ insert 1 (Ioc 1 J) := fun j hj ↦ by
      rw [mem_filter, mem_Ioc] at hj
      rw [mem_insert, mem_Ioc]
      omega
    calc ∑ j ∈ (Ioc 0 J).filter (fun j : ℕ ↦ t < j), (j : ℝ) ^ (-(4 / 3) : ℝ)
        ≤ ∑ j ∈ insert 1 (Ioc 1 J), (j : ℝ) ^ (-(4 / 3) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ rpow_nonneg (Nat.cast_nonneg j) _
      _ = 1 + ∑ j ∈ Ioc 1 J, (j : ℝ) ^ (-(4 / 3) : ℝ) := by
          rw [sum_insert (by simp), Nat.cast_one, one_rpow]
      _ ≤ 1 + 3 * ((1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := by
          gcongr
          exact sum_Ioc_rpow_neg_four_thirds_le one_ne_zero J
      _ ≤ 4 * t ^ (-(1 / 3) : ℝ) := by
          rw [Nat.cast_one, one_rpow]
          linarith
  · -- the terms have `j > ⌊t⌋ ≥ 1`
    have hsub : (Ioc 0 J).filter (fun j : ℕ ↦ t < j) ⊆ Ioc ⌊t⌋₊ J := fun j hj ↦ by
      rw [mem_filter, mem_Ioc] at hj
      exact mem_Ioc.2 ⟨Nat.floor_lt ht.le |>.2 hj.2, hj.1.2⟩
    calc ∑ j ∈ (Ioc 0 J).filter (fun j : ℕ ↦ t < j), (j : ℝ) ^ (-(4 / 3) : ℝ)
        ≤ ∑ j ∈ Ioc ⌊t⌋₊ J, (j : ℝ) ^ (-(4 / 3) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ rpow_nonneg (Nat.cast_nonneg j) _
      _ ≤ 3 * (⌊t⌋₊ : ℝ) ^ (-(1 / 3) : ℝ) :=
          sum_Ioc_rpow_neg_four_thirds_le
            (Nat.one_le_iff_ne_zero.1 (Nat.one_le_floor_iff t |>.2 ht1)) J
      _ ≤ 4 * t ^ (-(1 / 3) : ℝ) := by linarith [natFloor_rpow_neg_one_third_le ht1]

/-- The terms `j ≤ t` of the weighted sum of harmonic remainders: each is at most
`6 / (11 t²)` by `|R₁(y)| ≤ 6 / (11 y)`, and there are at most `t` of them. -/
private theorem sum_Ioc_filter_le_abs_harmonicRemainder_div_sq_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ∑ j ∈ (Ioc 0 J).filter (fun j : ℕ ↦ ¬t < j), |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2 ≤
      6 / 11 / t := by
  set H := (Ioc 0 J).filter (fun j : ℕ ↦ ¬t < j)
  have hterm : ∀ j ∈ H, |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2 ≤ 6 / (11 * t ^ 2) := by
    intro j hj
    rw [mem_filter, mem_Ioc, not_lt] at hj
    have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj.1.1
    have h := abs_harmonicRemainder_le (one_le_pow₀ ((one_le_div hj₀).2 hj.2) : 1 ≤ (t / j) ^ 2)
    rw [div_le_iff₀ (by positivity)]
    calc |harmonicRemainder ((t / j) ^ 2)| ≤ 6 / (11 * (t / j) ^ 2) := h
      _ = 6 / (11 * t ^ 2) * (j : ℝ) ^ 2 := by field_simp
  have hcard : ((H.card : ℕ) : ℝ) ≤ t := by
    have hsub : H ⊆ Ioc 0 ⌊t⌋₊ := fun j hj ↦ by
      rw [mem_filter, mem_Ioc, not_lt] at hj
      exact mem_Ioc.2 ⟨hj.1.1, Nat.le_floor hj.2⟩
    calc ((H.card : ℕ) : ℝ) ≤ (Ioc 0 ⌊t⌋₊).card := by exact_mod_cast card_le_card hsub
      _ = ⌊t⌋₊ := by rw [Nat.card_Ioc, Nat.sub_zero]
      _ ≤ t := Nat.floor_le ht.le
  calc ∑ j ∈ H, |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2
      ≤ H.card * (6 / (11 * t ^ 2)) := by simpa using sum_le_card_nsmul _ _ _ hterm
    _ ≤ t * (6 / (11 * t ^ 2)) := by gcongr
    _ = 6 / 11 / t := by field_simp

/-- The terms `j > t` of the weighted sum of harmonic remainders: by
`|R₁(y)| ≤ 0.9105 y^{-1/3}`, each is at most `0.9105 t^{-2/3} j^{-4/3}`, and
`∑_{j > t} j^{-4/3} ≤ 4 t^{-1/3}`. -/
private theorem sum_Ioc_filter_lt_abs_harmonicRemainder_div_sq_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ∑ j ∈ (Ioc 0 J).filter (fun j : ℕ ↦ t < j), |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2 ≤
      4 * 0.9105 / t := by
  set T := (Ioc 0 J).filter (fun j : ℕ ↦ t < j)
  have hterm : ∀ j ∈ T, |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2 ≤
      0.9105 * t ^ (-(2 / 3) : ℝ) * (j : ℝ) ^ (-(4 / 3) : ℝ) := by
    intro j hj
    rw [mem_filter, mem_Ioc] at hj
    have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj.1.1
    have h := abs_harmonicRemainder_le_rpow (pow_pos (div_pos ht hj₀) 2)
    -- `((t / j)²)^{-1/3} / j² = t^{-2/3} j^{-4/3}`
    have hpow : ((t / j) ^ 2) ^ (-(1 / 3) : ℝ) / (j : ℝ) ^ 2 =
        t ^ (-(2 / 3) : ℝ) * (j : ℝ) ^ (-(4 / 3) : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul (div_pos ht hj₀).le, div_rpow ht.le hj₀.le,
        ← rpow_natCast (j : ℝ) 2, div_div, ← rpow_add hj₀, div_eq_mul_inv, ← rpow_neg hj₀.le]
      norm_num
    calc |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2
        ≤ 0.9105 * ((t / j) ^ 2) ^ (-(1 / 3) : ℝ) / (j : ℝ) ^ 2 := by gcongr
      _ = 0.9105 * t ^ (-(2 / 3) : ℝ) * (j : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [mul_div_assoc, hpow, mul_assoc]
  calc ∑ j ∈ T, |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2
      ≤ ∑ j ∈ T, 0.9105 * t ^ (-(2 / 3) : ℝ) * (j : ℝ) ^ (-(4 / 3) : ℝ) := sum_le_sum hterm
    _ = 0.9105 * t ^ (-(2 / 3) : ℝ) * ∑ j ∈ T, (j : ℝ) ^ (-(4 / 3) : ℝ) := by rw [← mul_sum]
    _ ≤ 0.9105 * t ^ (-(2 / 3) : ℝ) * (4 * t ^ (-(1 / 3) : ℝ)) := by
        gcongr
        exact sum_Ioc_filter_lt_rpow_le ht J
    _ = 4 * 0.9105 * (t ^ (-(2 / 3) : ℝ) * t ^ (-(1 / 3) : ℝ)) := by ring
    _ = 4 * 0.9105 / t := by
        rw [← rpow_add ht, show -(2 / 3 : ℝ) + -(1 / 3) = -1 by norm_num, rpow_neg_one,
          div_eq_mul_inv]

/-- **The weighted sum of harmonic remainders over the square part.** For every real `t > 0`,
`∑_{1 ≤ j ≤ J} |R₁((t / j)²)| / j² ≤ (6/11 + 4 · 0.9105) / t`: the terms with `j ≤ t` use
`|R₁(y)| ≤ 6 / (11 y)` and those with `j > t` use `|R₁(y)| ≤ 0.9105 y^{-1/3}`. -/
private theorem sum_Ioc_abs_harmonicRemainder_div_sq_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ∑ j ∈ Ioc 0 J, |harmonicRemainder ((t / j) ^ 2)| / (j : ℝ) ^ 2 ≤
      (6 / 11 + 4 * 0.9105) / t := by
  rw [← sum_filter_not_add_sum_filter (Ioc 0 J) (fun j : ℕ ↦ t < j), add_div]
  exact add_le_add (sum_Ioc_filter_le_abs_harmonicRemainder_div_sq_le ht J)
    (sum_Ioc_filter_lt_abs_harmonicRemainder_div_sq_le ht J)

/-- `g(b) = μ(b)² / (b φ(b)) ≤ b⁻² ∑_{k ∣ b} μ(k)² / φ(k) = 1 / (b φ(b))`. -/
private theorem kernelMajorant_le_mul_zeta_div_sq (b : ℕ) :
    kernelMajorant b ≤ (moebiusSqDivTotient ℝ * (ζ : ArithmeticFunction ℝ)) b / (b : ℝ) ^ 2 := by
  have hμ : (μ b : ℝ) ^ 2 ≤ 1 := by
    have h : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    nlinarith [abs_nonneg (μ b : ℝ), sq_abs (μ b : ℝ)]
  rw [coe_mul_zeta_apply]
  simp only [moebiusSqDivTotient_apply]
  rw [← Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient (K := ℝ) b, kernelMajorant_apply,
    show (b : ℝ) / φ b / (b : ℝ) ^ 2 = 1 / φ b / b by field_simp]
  gcongr

/-- **The sum over the square part.** For every real `v > 0`,
`∑_{1 ≤ b ≤ B} g(b) |R₁(v / b²)| ≤ (6/11 + 4 · 0.9105) (∑_{1 ≤ k ≤ B} g(k)) / √v`. Since
`g(b) ≤ b⁻² ∑_{k ∣ b} μ(k)² / φ(k)`, the sum is at most
`∑_k (μ(k)² / (φ(k) k²)) ∑_j |R₁((√v / k / j)²)| / j²`. -/
private theorem sum_Ioc_kernelMajorant_mul_abs_harmonicRemainder_le {v : ℝ} (hv : 0 < v)
    (B : ℕ) :
    ∑ b ∈ Ioc 0 B, kernelMajorant b * |harmonicRemainder (v / (b : ℝ) ^ 2)| ≤
      (6 / 11 + 4 * 0.9105) * (∑ k ∈ Ioc 0 B, kernelMajorant k) / √v := by
  have hsv : 0 < √v := sqrt_pos.2 hv
  calc ∑ b ∈ Ioc 0 B, kernelMajorant b * |harmonicRemainder (v / (b : ℝ) ^ 2)|
      ≤ ∑ b ∈ Ioc 0 B, (moebiusSqDivTotient ℝ * (ζ : ArithmeticFunction ℝ)) b •
          (|harmonicRemainder (v / (b : ℝ) ^ 2)| / (b : ℝ) ^ 2) := sum_le_sum fun b _ ↦ by
        rw [smul_eq_mul, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (kernelMajorant_le_mul_zeta_div_sq b) (abs_nonneg _)
    _ = ∑ k ∈ Ioc 0 B, moebiusSqDivTotient ℝ k • ∑ j ∈ Ioc 0 (B / k),
          (ζ : ArithmeticFunction ℝ) j • (|harmonicRemainder (v / ((k * j : ℕ) : ℝ) ^ 2)| /
            ((k * j : ℕ) : ℝ) ^ 2) :=
        sum_Ioc_mul_smul_eq_sum_sum _ _ (fun b : ℕ ↦ |harmonicRemainder (v / (b : ℝ) ^ 2)| /
          (b : ℝ) ^ 2) B
    _ ≤ ∑ k ∈ Ioc 0 B, moebiusSqDivTotient ℝ k *
          ((6 / 11 + 4 * 0.9105) * k / √v / (k : ℝ) ^ 2) := sum_le_sum fun k hk ↦ by
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (moebiusSqDivTotient_nonneg k)
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (mem_Ioc.1 hk).1
        have ht : 0 < √v / k := div_pos hsv hk0
        calc ∑ j ∈ Ioc 0 (B / k), (ζ : ArithmeticFunction ℝ) j •
              (|harmonicRemainder (v / ((k * j : ℕ) : ℝ) ^ 2)| / ((k * j : ℕ) : ℝ) ^ 2)
            = (∑ j ∈ Ioc 0 (B / k), |harmonicRemainder ((√v / k / j) ^ 2)| / (j : ℝ) ^ 2) /
                (k : ℝ) ^ 2 := by
              rw [sum_div]
              refine sum_congr rfl fun j hj ↦ ?_
              have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (mem_Ioc.1 hj).1
              rw [natCoe_apply, zeta_apply_ne (mem_Ioc.1 hj).1.ne', Nat.cast_one, one_smul,
                show v / ((k * j : ℕ) : ℝ) ^ 2 = (√v / k / j) ^ 2 by
                  rw [div_pow, div_pow, sq_sqrt hv.le]
                  push_cast
                  ring]
              push_cast
              field_simp
          _ ≤ (6 / 11 + 4 * 0.9105) / (√v / k) / (k : ℝ) ^ 2 := by
              gcongr
              exact sum_Ioc_abs_harmonicRemainder_div_sq_le ht _
          _ = (6 / 11 + 4 * 0.9105) * k / √v / (k : ℝ) ^ 2 := by rw [div_div_eq_mul_div]
    _ = (6 / 11 + 4 * 0.9105) * (∑ k ∈ Ioc 0 B, kernelMajorant k) / √v := by
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun k hk ↦ ?_
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mem_Ioc.1 hk).1.ne'
        rw [kernelMajorant_apply, moebiusSqDivTotient_apply]
        field_simp

/-! ### Euler-product bounds -/

/-- A nonnegative multiplicative function `F`, supported on the squarefree integers, with
`F(p) ≤ (18/17) p^{-α}` at the primes `p > 17` for some `α > 1`, has partial sums at most
`∏_{p ≤ 17} (1 + F(p)) / (1 - y)` whenever `(18/17) 17^{1-α} / (α - 1) ≤ y < 1`: by
`∑_{n > 17} n^{-α} ≤ 17^{1-α} / (α - 1)`, the primes beyond `17` contribute a factor at most
`exp y ≤ 1 / (1 - y)`. -/
private theorem sum_Ioc_le_prod_primesLE_seventeen_div {F : ArithmeticFunction ℝ}
    (hF : F.IsMultiplicative) (hF₀ : ∀ n, 0 ≤ F n) (hsq : ∀ n, ¬Squarefree n → F n = 0)
    {α y : ℝ} (hα : 1 < α) (hy : 18 / 17 * (17 : ℝ) ^ (1 - α) / (α - 1) ≤ y) (hy1 : y < 1)
    (htail : ∀ p : ℕ, p.Prime → 17 < p → F p ≤ 18 / 17 * (p : ℝ) ^ (-α)) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤ (∏ p ∈ Nat.primesLE 17, (1 + F p)) / (1 - y) := by
  have hone (p : ℕ) : 0 ≤ 1 + F p := add_nonneg zero_le_one (hF₀ p)
  have hy0 : 0 ≤ y := le_trans (by have := sub_pos.2 hα; positivity) hy
  have hsum : ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬p ≤ 17), F p ≤ y :=
    calc ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬p ≤ 17), F p
        ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬p ≤ 17), 18 / 17 * (p : ℝ) ^ (-α) :=
          sum_le_sum fun p hp ↦ by
            rw [mem_filter] at hp
            exact htail p (Nat.prime_of_mem_primesLE hp.1) (by omega)
      _ ≤ ∑ n ∈ Ioc 17 N, 18 / 17 * (n : ℝ) ^ (-α) := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun n _ _ ↦ by positivity
          rw [mem_filter] at hp
          exact mem_Ioc.2 ⟨by omega, Nat.le_of_mem_primesLE hp.1⟩
      _ = 18 / 17 * ∑ n ∈ Ioc 17 N, (n : ℝ) ^ (-α) := by rw [mul_sum]
      _ ≤ 18 / 17 * (((17 : ℕ) : ℝ) ^ (-α + 1) / -(-α + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_Ioc_rpow_le_of_lt_neg_one (by linarith) (by norm_num) N) (by norm_num)
      _ = 18 / 17 * (17 : ℝ) ^ (1 - α) / (α - 1) := by
          rw [show -α + 1 = 1 - α by ring, show -(1 - α) = α - 1 by ring, Nat.cast_ofNat,
            mul_div_assoc]
      _ ≤ y := hy
  calc ∑ n ∈ Ioc 0 N, F n ≤ ∏ p ∈ Nat.primesLE N, (1 + F p) :=
        hF.sum_Ioc_le_prod_primesLE_one_add hF₀ hsq N
    _ = (∏ p ∈ (Nat.primesLE N).filter (fun p ↦ p ≤ 17), (1 + F p)) *
          ∏ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬p ≤ 17), (1 + F p) :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ (∏ p ∈ Nat.primesLE 17, (1 + F p)) * (1 / (1 - y)) := by
        refine mul_le_mul ?_ ((prod_one_add_le_exp_sum _ hF₀).trans
          ((exp_le_exp.2 hsum).trans (exp_bound_div_one_sub_of_interval hy0 hy1)))
          (prod_nonneg fun p _ ↦ hone p) (prod_nonneg fun p _ ↦ hone p)
        refine prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ ?_) (fun p _ ↦ hone p)
          fun p _ _ ↦ le_add_of_nonneg_right (hF₀ p)
        rw [mem_filter] at hp
        exact Nat.mem_primesLE.2 ⟨hp.2, Nat.prime_of_mem_primesLE hp.1⟩
    _ = _ := mul_one_div _ _

private theorem primesLE_seventeen : Nat.primesLE 17 = {2, 3, 5, 7, 11, 13, 17} := by
  decide

/-- `∑_{1 ≤ k ≤ K} μ(k)² / (k φ(k)) ≤ 2.045`. -/
private theorem sum_Ioc_kernelMajorant_le (K : ℕ) : ∑ k ∈ Ioc 0 K, kernelMajorant k ≤ 2.045 := by
  refine (sum_Ioc_le_prod_primesLE_seventeen_div isMultiplicative_kernelMajorant
    kernelMajorant_nonneg (fun n hn ↦ kernelMajorant_eq_zero_of_not_squarefree hn) (α := 2)
    (y := 18 / 289) (by norm_num) ?_ (by norm_num) (fun p hp hp17 ↦ ?_) K).trans ?_
  · rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
    norm_num
  · have hp18 : (18 : ℝ) ≤ p := by exact_mod_cast hp17
    rw [kernelMajorant_apply_prime hp, rpow_neg (Nat.cast_nonneg _), rpow_two,
      div_le_iff₀ (by nlinarith)]
    rw [show 18 / 17 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) * (p - 1)) = 18 / 17 * (1 - 1 / p) by
      field_simp]
    have : 1 / (p : ℝ) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hp18
    linarith
  · rw [prod_congr rfl fun p hp ↦ by
      rw [kernelMajorant_apply_prime (Nat.prime_of_mem_primesLE hp)], primesLE_seventeen]
    norm_num

/-- The multiplicative function `n ↦ g(n) √n = μ(n)² / (√n φ(n))`. -/
private noncomputable def sqrtKernelMajorant : ArithmeticFunction ℝ :=
  ⟨fun n ↦ kernelMajorant n * √n, by simp⟩

private theorem sqrtKernelMajorant_apply (n : ℕ) :
    sqrtKernelMajorant n = kernelMajorant n * √n := (rfl)

private theorem isMultiplicative_sqrtKernelMajorant : sqrtKernelMajorant.IsMultiplicative :=
  ⟨by simp [sqrtKernelMajorant_apply, isMultiplicative_kernelMajorant.map_one], fun {m n} h ↦ by
    simp only [sqrtKernelMajorant_apply, isMultiplicative_kernelMajorant.map_mul_of_coprime h,
      Nat.cast_mul, sqrt_mul (Nat.cast_nonneg m)]
    ring⟩

/-- `∑_{1 ≤ a ≤ A} μ(a)² √a / (a φ(a)) ≤ 5.97`. -/
private theorem sum_Ioc_sqrtKernelMajorant_le (A : ℕ) :
    ∑ a ∈ Ioc 0 A, sqrtKernelMajorant a ≤ 5.97 := by
  have hsqrt (p : ℕ) : √(p : ℝ) ≤ (p + 4) / 4 :=
    sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg ((p : ℝ) - 4)]⟩
  refine (sum_Ioc_le_prod_primesLE_seventeen_div isMultiplicative_sqrtKernelMajorant
    (fun n ↦ mul_nonneg (kernelMajorant_nonneg n) (sqrt_nonneg _))
    (fun n hn ↦ by rw [sqrtKernelMajorant_apply, kernelMajorant_eq_zero_of_not_squarefree hn,
      zero_mul])
    (α := 3 / 2) (y := 0.5137) (by norm_num) ?_ (by norm_num) (fun p hp hp17 ↦ ?_) A).trans ?_
  · have h17 : (4.123 : ℝ) ≤ √17 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, rpow_neg (by norm_num), ← sqrt_eq_rpow]
    calc 18 / 17 * (√17)⁻¹ / (3 / 2 - 1) ≤ 18 / 17 * (4.123 : ℝ)⁻¹ / (3 / 2 - 1) := by
          gcongr
      _ ≤ 0.5137 := by norm_num
  · have hp18 : (18 : ℝ) ≤ p := by exact_mod_cast hp17
    have hs : √(p : ℝ) * √(p : ℝ) = p := mul_self_sqrt (Nat.cast_nonneg _)
    rw [sqrtKernelMajorant_apply, kernelMajorant_apply_prime hp, rpow_neg (Nat.cast_nonneg _),
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by linarith), rpow_one,
      ← sqrt_eq_rpow]
    have key : √(p : ℝ) / ((p : ℝ) * (p - 1)) ≤ 18 / (17 * ((p : ℝ) * √(p : ℝ))) := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      calc √(p : ℝ) * (17 * ((p : ℝ) * √(p : ℝ))) = 17 * p * (√(p : ℝ) * √(p : ℝ)) := by ring
        _ = 17 * p * p := by rw [hs]
        _ ≤ 18 * ((p : ℝ) * (p - 1)) := by nlinarith
    calc 1 / ((p : ℝ) * (p - 1)) * √(p : ℝ) = √(p : ℝ) / ((p : ℝ) * (p - 1)) := by ring
      _ ≤ 18 / (17 * ((p : ℝ) * √(p : ℝ))) := key
      _ = 18 / 17 * ((p : ℝ) * √(p : ℝ))⁻¹ := by ring
  · calc (∏ p ∈ Nat.primesLE 17, (1 + sqrtKernelMajorant p)) / (1 - 0.5137)
        ≤ (∏ p ∈ Nat.primesLE 17, (1 + 1 / ((p : ℝ) * (p - 1)) * ((p + 4) / 4))) /
            (1 - 0.5137) := by
          gcongr with p hp
          · exact fun p _ ↦ add_nonneg zero_le_one
              (mul_nonneg (kernelMajorant_nonneg p) (sqrt_nonneg _))
          · rw [sqrtKernelMajorant_apply, kernelMajorant_apply_prime (Nat.prime_of_mem_primesLE hp)]
            have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
            have : 0 < (p : ℝ) * (p - 1) := by nlinarith
            gcongr
            exact hsqrt p
      _ ≤ 5.97 := by
          rw [primesLE_seventeen]
          norm_num

/-! ### The explicit asymptotic -/

/-- The partial sums of `∑_d |h(d)| |R₁(u / d)|` are at most `58 / √u`. The kernel bound
`|h| ≤ g * g_□` turns the sum into a double sum over `d = a b²`; for fixed `a`, the sum over `b`
is at most `(6/11 + 4 · 0.9105) · 2.045 · √a / √u`, and the sum over `a` of `g(a) √a` is at most
`5.97`. -/
private theorem sum_Ioc_abs_squarefreeTotientKernel_mul_abs_harmonicRemainder_le {u : ℝ}
    (hu : 0 < u) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, |squarefreeTotientKernel d| * |harmonicRemainder (u / d)| ≤ 58 / √u := by
  calc ∑ d ∈ Ioc 0 N, |squarefreeTotientKernel d| * |harmonicRemainder (u / d)|
      ≤ ∑ d ∈ Ioc 0 N, (kernelMajorant * kernelMajorant.dilateSq) d •
          |harmonicRemainder (u / d)| :=
        sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_right (abs_squarefreeTotientKernel_le d) (abs_nonneg _)
    _ = ∑ a ∈ Ioc 0 N, kernelMajorant a • ∑ ℓ ∈ Ioc 0 (N / a),
          kernelMajorant.dilateSq ℓ • |harmonicRemainder (u / ((a * ℓ : ℕ) : ℝ))| :=
        sum_Ioc_mul_smul_eq_sum_sum _ _ (fun d : ℕ ↦ |harmonicRemainder (u / d)|) N
    _ = ∑ a ∈ Ioc 0 N, kernelMajorant a * ∑ b ∈ Ioc 0 (N / a).sqrt,
          kernelMajorant b * |harmonicRemainder (u / a / (b : ℝ) ^ 2)| := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [smul_eq_mul, sum_Ioc_dilateSq_smul]
        congr 1
        refine sum_congr rfl fun b _ ↦ ?_
        rw [smul_eq_mul, Nat.cast_mul, Nat.cast_pow, div_div]
    _ ≤ ∑ a ∈ Ioc 0 N, kernelMajorant a * ((6 / 11 + 4 * 0.9105) * 2.045 / √(u / a)) := by
        refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (kernelMajorant_nonneg a)
        have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (mem_Ioc.1 ha).1
        refine (sum_Ioc_kernelMajorant_mul_abs_harmonicRemainder_le (div_pos hu ha0) _).trans ?_
        have : 0 < √(u / a) := sqrt_pos.2 (div_pos hu ha0)
        gcongr
        exact sum_Ioc_kernelMajorant_le _
    _ = (6 / 11 + 4 * 0.9105) * 2.045 / √u * ∑ a ∈ Ioc 0 N, sqrtKernelMajorant a := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sqrtKernelMajorant_apply, sqrt_div hu.le, div_div_eq_mul_div]
        ring
    _ ≤ (6 / 11 + 4 * 0.9105) * 2.045 / √u * 5.97 := by
        gcongr
        exact sum_Ioc_sqrtKernelMajorant_le N
    _ ≤ 58 / √u := by
        rw [div_mul_eq_mul_div]
        gcongr
        norm_num

/-- **Büthe's explicit asymptotic for the diagonal sum.** For every real `u > 0`,
`∑_{1 ≤ q ≤ u} μ(q)² / φ(q) = log u + γ + ∑_p log p / (p (p - 1)) + O*(58 / √u)`. -/
theorem abs_sum_Icc_moebius_sq_div_totient_sub_le {u : ℝ} (hu : 0 < u) :
    |∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q -
        (log u + eulerMascheroniConstant + ∑' p : Nat.Primes, log p / ((p : ℝ) * (p - 1)))| ≤
      58 / √u := by
  have hs := summable_abs_squarefreeTotientKernel_mul_abs_harmonicRemainder hu
  rw [sum_Icc_moebius_sq_div_totient_eq_add_tsum hu, add_sub_cancel_left]
  have hnorm : Summable fun d : ℕ ↦ ‖squarefreeTotientKernel d * harmonicRemainder (u / d)‖ := by
    simpa only [norm_mul, Real.norm_eq_abs] using hs
  calc |∑' d : ℕ, squarefreeTotientKernel d * harmonicRemainder (u / d)|
      ≤ ∑' d : ℕ, ‖squarefreeTotientKernel d * harmonicRemainder (u / d)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = ∑' d : ℕ, |squarefreeTotientKernel d| * |harmonicRemainder (u / d)| := by
        simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ 58 / √u := hs.tsum_le_of_sum_range_le fun n ↦ by
        rw [← sum_erase (f := fun d : ℕ ↦ |squarefreeTotientKernel d| *
          |harmonicRemainder (u / d)|) (range n) (a := 0) (by simp)]
        refine (sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d _ _ ↦ by positivity).trans
          (sum_Ioc_abs_squarefreeTotientKernel_mul_abs_harmonicRemainder_le hu n)
        rw [mem_erase, mem_range] at hd
        exact mem_Ioc.2 ⟨Nat.pos_of_ne_zero hd.1, hd.2.le⟩

/-- **The diagonal bound from `10⁹` on.** For every real `u ≥ 10⁹`,
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`: in the explicit asymptotic, `γ > 0.577`, the primes
`2` and `3` give `∑_p log p / (p (p - 1)) > 0.513`, and `58 / √u < 0.002`. -/
theorem log_add_le_sum_Icc_moebius_sq_div_totient {u : ℝ} (hu : 10 ^ 9 ≤ u) :
    log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have h := (abs_le.1 (abs_sum_Icc_moebius_sq_div_totient_sub_le hu0)).1
  have hγ := eulerMascheroniConstant_gt_d5
  -- the error term
  have hsqrt : (31622 : ℝ) ≤ √u :=
    (le_sqrt (by norm_num) hu0.le).2 (le_trans (by norm_num) hu)
  have herr : 58 / √u ≤ 58 / 31622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt
  -- the prime series, through its terms at `2` and `3`
  have hc : Summable fun p : Nat.Primes ↦ Real.log p / ((p : ℝ) * (p - 1)) := by
    have hg := vonMangoldt.hasSum_prime_log_div_rpow_mul_sub_one (σ := 1) (by norm_num)
    simp only [rpow_one] at hg
    exact hg.summable
  have hc₀ (p : Nat.Primes) : 0 ≤ Real.log p / ((p : ℝ) * (p - 1)) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    exact div_nonneg (log_nonneg hp.le) (mul_nonneg (by linarith) (by linarith))
  have h23 := (sum_pair (f := fun p : Nat.Primes ↦ Real.log p / ((p : ℝ) * (p - 1)))
    (a := ⟨2, Nat.prime_two⟩) (b := ⟨3, Nat.prime_three⟩)
    fun h ↦ by simpa using congrArg Subtype.val h).symm.le.trans
      (hc.sum_le_tsum _ fun p _ ↦ hc₀ p)
  have hlog2 := log_two_gt_d9
  have hlog3 : 1 < Real.log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_one_lt_d9.trans (by norm_num)
  norm_num at h23
  linarith

/-- **Montgomery and Vaughan's diagonal bound on its finite range**: for every real `u` with
`6 ≤ u < 10⁹`, `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`. From `10⁹` on, the bound holds
unconditionally (`TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`). -/
def MVDiagonalFiniteRange : Prop :=
  ∀ u : ℝ, 6 ≤ u → u < 10 ^ 9 → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q

/-- `TauCeti.MVDiagonalFiniteRange` is equivalent to Montgomery and Vaughan's bound
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real `u ≥ 6`, since the range from `10⁹` on
is `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`. -/
theorem mvDiagonalFiniteRange_iff :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu _ ↦ h u hu⟩
  rcases lt_or_ge u (10 ^ 9) with hlt | hge
  · exact h u hu hlt
  · exact log_add_le_sum_Icc_moebius_sq_div_totient hge

end TauCeti
