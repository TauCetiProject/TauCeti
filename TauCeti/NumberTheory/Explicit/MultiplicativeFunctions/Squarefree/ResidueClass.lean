/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.PSeries.Tail
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.EulerProduct.Zeta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Squarefree integers in residue classes

For a modulus `q ≥ 1` and a residue `a` coprime to `q`, the squarefree `n` with `1 ≤ n ≤ x` and
`n ≡ a (mod q)` number
`(6 / π²) q⁻¹ ∏_{p ∣ q} (1 - p⁻²)⁻¹ x + O(√x)`,
with the explicit error bound `2√x + 5/3`, uniform in `q`, `a` and `x ≥ 0`
(`TauCeti.abs_card_squarefree_modEq_sub_le`). For `q = 1` this is the count of all squarefree
`n ≤ x`, whose remainder `TauCeti.squarefreeRemainder` obeys the same bound. Applied to the odd
classes modulo `8`, and through `n = 2m` to the even squarefree `n`, it gives the densities of
the squarefree integers in each class modulo `8`, as needed for families of quadratic twists
cut out by a condition at the prime `2`.

The proof is the classical one ([Nun15], (1.1)). Writing the indicator of the squarefree integers
as `μ(n)² = ∑_{d² ∣ n} μ(d)` gives, for any condition `P` on `n`,
`#{n ≤ N : n squarefree, P n} = ∑_{d ≤ √N} μ(d) #{n ≤ N : d² ∣ n, P n}`
(`TauCeti.card_filter_squarefree_and_eq_sum_moebius_mul_card`). For the condition
`n ≡ a (mod q)` the inner set is empty unless `d` is coprime to `q`, and is then a single
residue class modulo `d² q`, with `x / (d² q)` members up to an error less than one. The
resulting main term `(x / q) ∑_{d ≤ √x, (d, q) = 1} μ(d) / d²` differs from its completed series
by at most `x / (q (⌊√x⌋ + 1/2))`; the bookkeeping of the two errors is that of
`TauCeti.abs_squarefreeRemainder_le`. The complete series is
`∑_{(d, q) = 1} μ(d) / d² = L(χ₀, 2)⁻¹ = (6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`, where `χ₀` is the
trivial Dirichlet character modulo `q` (`TauCeti.tsum_moebius_div_sq_coprime`).

## Main results

* `TauCeti.summable_moebius_div_sq_coprime` and `TauCeti.tsum_moebius_div_sq_coprime`: the
  series `∑_{(d, q) = 1} μ(d) / d²` converges absolutely to `(6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`.
* `TauCeti.card_filter_squarefree_and_eq_sum_moebius_mul_card`: the Möbius expansion of the
  number of squarefree `n ≤ N` satisfying a condition `P`.
* `TauCeti.abs_card_squarefree_modEq_sub_le`: the squarefree integers in a coprime residue
  class, with the explicit error bound `2√x + 5/3`.

## References

* [Nun15] R. M. Nunes, *Squarefree numbers in arithmetic progressions*, J. Number Theory 153
  (2015); arXiv:1402.0684.
-/

public section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-! ### The Möbius series over the integers coprime to the modulus -/

/-- The series `∑_{(d, q) = 1} μ(d) / d²` over the `d` coprime to `q` is summable. -/
theorem summable_moebius_div_sq_coprime (q : ℕ) :
    Summable fun d : ℕ ↦ if d.Coprime q then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 :=
  (summable_abs_iff.2 summable_moebius_div_sq).of_norm_bounded fun d ↦ by
    split_ifs <;> simp only [Real.norm_eq_abs, abs_zero, abs_nonneg, le_refl]

/-- **The density of the squarefree integers coprime to `q`.** For `q ≠ 0`,
`∑_{(d, q) = 1} μ(d) / d² = (6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`: the series is `1 / L(χ₀, 2)` for the
trivial Dirichlet character `χ₀` modulo `q`, and `L(χ₀, 2) = ζ(2) ∏_{p ∣ q} (1 - p⁻²)`. -/
theorem tsum_moebius_div_sq_coprime {q : ℕ} (hq : q ≠ 0) :
    ∑' d : ℕ, (if d.Coprime q then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      6 / π ^ 2 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have : NeZero q := ⟨hq⟩
  set S := ∑' d : ℕ, (if d.Coprime q then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)
  set P := ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ q) hre
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hre, ← DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num), riemannZeta_two] at h
  -- The trivial character is the indicator of the integers coprime to `q`.
  have hL : LSeries ((fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) * fun n ↦ (μ n : ℂ)) 2 = S := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, DirichletCharacter.one_natCast]
      split_ifs <;> simp
  have hP : ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 : ℂ))) = P := by
    simp only [P, Complex.ofReal_prod]
    refine prod_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_neg, Complex.cpow_ofNat]
    push_cast
    ring
  rw [hP, hL] at h
  have hreal : P * (π ^ 2 / 6) * S = 1 := by exact_mod_cast h
  rw [eq_inv_of_mul_eq_one_right hreal, prod_inv_distrib, mul_inv, inv_div]
  ring

/-! ### The Möbius expansion of a squarefree count -/

/-- For `1 ≤ n ≤ N`, the `d` with `d² ∣ n` among the divisors of `n` are those among
`1 ≤ d ≤ √N`. -/
private theorem divisors_filter_sq_dvd_eq {N n : ℕ} (hn : n ∈ Icc 1 N) :
    {d ∈ n.divisors | d ^ 2 ∣ n} = {d ∈ Icc 1 N.sqrt | d ^ 2 ∣ n} := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.1 hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn1
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc, and_congr_left_iff]
  intro hd
  have hdd : d ∣ n := (dvd_pow_self d two_ne_zero).trans hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.1 hdd)
  refine ⟨fun _ ↦ ⟨Nat.one_le_iff_ne_zero.2 hd0, Nat.le_sqrt'.2 ?_⟩, fun _ ↦ ⟨hdd, hn0⟩⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hnN

/-- **The Möbius expansion of a squarefree count.** For any condition `P`, the number of
squarefree `n` with `1 ≤ n ≤ N` satisfying `P` is `∑_{d ≤ √N} μ(d) #{n ≤ N : d² ∣ n, P n}`, by
the identity `μ(n)² = ∑_{d² ∣ n} μ(d)`. -/
theorem card_filter_squarefree_and_eq_sum_moebius_mul_card (P : ℕ → Prop) [DecidablePred P]
    (N : ℕ) :
    (#{n ∈ Icc 1 N | Squarefree n ∧ P n} : ℤ) =
      ∑ d ∈ Icc 1 N.sqrt, μ d * #{n ∈ Icc 1 N | d ^ 2 ∣ n ∧ P n} := by
  have hterm (n : ℕ) (hn : n ∈ Icc 1 N) :
      (if Squarefree n ∧ P n then 1 else 0 : ℤ) =
        ∑ d ∈ Icc 1 N.sqrt, if d ^ 2 ∣ n ∧ P n then μ d else 0 := by
    by_cases hP : P n
    · have h := ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius (R := ℤ) n
      simp only [Int.cast_id, ArithmeticFunction.moebius_sq, divisors_filter_sq_dvd_eq hn,
        sum_filter] at h
      simpa only [hP, and_true] using h.symm
    · simp [hP]
  rw [natCast_card_filter, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-! ### Squarefree integers in a residue class -/

/-- The `n ≤ x` with `d² ∣ n` and `n ≡ a (mod q)`, for `a` coprime to `q`: if `d` is coprime to
`q` they form one residue class modulo `d² q` and number `x / (d² q)` up to an error less than
one, and otherwise there are none. -/
private theorem abs_card_sq_dvd_and_modEq_sub_lt {q a d : ℕ} (hq : q ≠ 0) (ha : a.Coprime q)
    (hd : d ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    |(#{n ∈ Icc 1 ⌊x⌋₊ | d ^ 2 ∣ n ∧ n ≡ a [MOD q]} : ℝ) -
      (if d.Coprime q then x / q * (1 / (d : ℝ) ^ 2) else 0)| < 1 := by
  split_ifs with hdq
  · have hco : (d ^ 2).Coprime q := hdq.pow_left 2
    obtain ⟨c, hc0, hca⟩ := Nat.chineseRemainder hco 0 a
    have hset : {n ∈ Icc 1 ⌊x⌋₊ | d ^ 2 ∣ n ∧ n ≡ a [MOD q]} =
        {n ∈ Ioc 0 ⌊x⌋₊ | n ≡ c [MOD d ^ 2 * q]} := by
      ext n
      rw [mem_filter, mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul hco,
        ← Nat.modEq_zero_iff_dvd, ← Icc_add_one_left_eq_Ioc, zero_add]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h.1.trans hc0.symm, h.2.trans hca.symm⟩,
        fun h ↦ ⟨h.1.trans hc0, h.2.trans hca⟩⟩
    have h := Nat.abs_card_Ioc_natFloor_filter_modEq_sub_div_lt hx
      (r := d ^ 2 * q) (by positivity) c
    rw [hset]
    convert h using 3
    push_cast
    field_simp
  · have hempty : {n ∈ Icc 1 ⌊x⌋₊ | d ^ 2 ∣ n ∧ n ≡ a [MOD q]} = ∅ := by
      refine filter_eq_empty_iff.2 fun n _ ⟨hdn, hn⟩ ↦ hdq ?_
      have hnq : n.Coprime q := by
        rw [Nat.Coprime, hn.gcd_eq]
        exact ha
      exact hnq.coprime_dvd_left ((dvd_pow_self d two_ne_zero).trans hdn)
    simp [hempty]

/-- With `T = ⌊√x⌋`, the error terms `T` and `x / (T + 1/2)` sum to at most `2√x + 5/3`. -/
private theorem natSqrt_add_mul_one_div_le {x : ℝ} (hx : 0 ≤ x) :
    (⌊x⌋₊.sqrt : ℝ) + x * (1 / ((⌊x⌋₊.sqrt : ℝ) + 1 / 2)) ≤ 2 * √x + 5 / 3 := by
  set T := ⌊x⌋₊.sqrt
  have hTx : ⌊√x⌋₊ = T := Real.nat_floor_real_sqrt_eq_nat_sqrt_floor x
  have hTle : (T : ℝ) ≤ √x := hTx ▸ Nat.floor_le (Real.sqrt_nonneg x)
  have hTlt : √x < T + 1 := hTx ▸ Nat.lt_floor_add_one √x
  have hxlt : x < ((T : ℝ) + 1) ^ 2 := by
    rw [← Real.sq_sqrt hx]
    gcongr
  have hsx := Real.sq_sqrt hx
  rw [mul_one_div]
  rcases Nat.eq_zero_or_pos T with hT | hT
  · -- For `x < 1` the bound is `2x ≤ 2√x`.
    rw [hT, Nat.cast_zero, zero_add, zero_add]
    rw [hT, Nat.cast_zero, zero_add] at hTlt
    nlinarith [Real.sqrt_nonneg x]
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hxT : x / ((T : ℝ) + 1 / 2) ≤ T + 5 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The tail `∑_{d > T, (d, q) = 1} μ(d) / d²` is at most `1 / (T + 1/2)` in absolute value. -/
private theorem abs_tsum_moebius_div_sq_coprime_tail_le (q T : ℕ) :
    |∑' k : ℕ, (if (k + (T + 1)).Coprime q then
        (μ (k + (T + 1)) : ℝ) / ((k + (T + 1) : ℕ) : ℝ) ^ 2 else 0)| ≤ 1 / ((T : ℝ) + 1 / 2) := by
  have hs : Summable fun k : ℕ ↦ 1 / ((k + (T + 1) : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff (T + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hs.hasSum fun k ↦ ?_).trans (tsum_one_div_natCast_add_sq_le T)
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 2)]
    gcongr
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · rw [norm_zero]
    positivity

/-- Modulo zero a residue class has at most one element. -/
private theorem card_filter_and_modEq_zero_le_one (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (a : ℕ) : #{n ∈ s | P n ∧ n ≡ a [MOD 0]} ≤ 1 :=
  card_le_one.2 fun m hm n hn ↦ by
    simp only [mem_filter, Nat.modEq_zero_iff] at hm hn
    rw [hm.2.2, hn.2.2]

/-- The main term `(6 / π²) q⁻¹ ∏_{p ∣ q} (1 - p⁻²)⁻¹ x`, split as the part of its series with
`d ≤ T` plus `x / q` times the tail. -/
private theorem mainTerm_eq_sum_add {q : ℕ} (hq : q ≠ 0) (x : ℝ) (T : ℕ) :
    6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x =
      ∑ d ∈ Icc 1 T, (μ d : ℝ) * (if d.Coprime q then x / q * (1 / (d : ℝ) ^ 2) else 0) +
        x / q * ∑' k : ℕ, (if (k + (T + 1)).Coprime q then
          (μ (k + (T + 1)) : ℝ) / ((k + (T + 1) : ℕ) : ℝ) ^ 2 else 0) := by
  have hsplit := (summable_moebius_div_sq_coprime q).sum_Icc_add_tsum_nat_add (by simp) T
  rw [tsum_moebius_div_sq_coprime hq] at hsplit
  rw [show 6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x =
      x / q * (6 / π ^ 2 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) by ring,
    ← hsplit, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

/-- **Squarefree integers in a residue class.** For `a` coprime to `q` and real `x ≥ 0`, the
number of squarefree `n` with `1 ≤ n ≤ x` and `n ≡ a (mod q)` differs from
`(6 / π²) q⁻¹ ∏_{p ∣ q} (1 - p⁻²)⁻¹ x` by at most `2√x + 5/3`, uniformly in `q` and `a`.
For `x ≥ 1` the error is at most `(11/3)√x`. (Modulo `q = 0` the class is `{a}` and the
main term is zero.) -/
theorem abs_card_squarefree_modEq_sub_le {q a : ℕ} (ha : a.Coprime q) {x : ℝ} (hx : 0 ≤ x) :
    |(#{n ∈ Icc 1 ⌊x⌋₊ | Squarefree n ∧ n ≡ a [MOD q]} : ℝ) -
        6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x| ≤
      2 * √x + 5 / 3 := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- Modulo zero the residue class of `a` is `{a}` and the main term vanishes.
    have hle : (#{n ∈ Icc 1 ⌊x⌋₊ | Squarefree n ∧ n ≡ a [MOD 0]} : ℝ) ≤ 1 := by
      exact_mod_cast card_filter_and_modEq_zero_le_one _ _ a
    rw [Nat.cast_zero, div_zero, zero_mul, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg x]
  set T := ⌊x⌋₊.sqrt
  set g : ℕ → ℝ := fun d ↦ if d.Coprime q then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  set count : ℕ → ℝ := fun d ↦ #{n ∈ Icc 1 ⌊x⌋₊ | d ^ 2 ∣ n ∧ n ≡ a [MOD q]}
  set main : ℕ → ℝ := fun d ↦ if d.Coprime q then x / q * (1 / (d : ℝ) ^ 2) else 0
  -- The Möbius expansion of the count.
  have hexp : (#{n ∈ Icc 1 ⌊x⌋₊ | Squarefree n ∧ n ≡ a [MOD q]} : ℝ) =
      ∑ d ∈ Icc 1 T, (μ d : ℝ) * count d := by
    have h := congrArg (Int.cast : ℤ → ℝ)
      (card_filter_squarefree_and_eq_sum_moebius_mul_card (· ≡ a [MOD q]) ⌊x⌋₊)
    push_cast at h
    exact h
  -- The main term, through the series `∑_{(d, q) = 1} μ(d) / d²` split after `d = T`.
  set tail := ∑' k : ℕ, g (k + (T + 1))
  have hmain : 6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x =
      ∑ d ∈ Icc 1 T, (μ d : ℝ) * main d + x / q * tail := mainTerm_eq_sum_add hq x T
  -- Each residue class count is within one of its main term.
  have herr : |∑ d ∈ Icc 1 T, (μ d : ℝ) * (count d - main d)| ≤ T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 T, |(μ d : ℝ) * (count d - main d)|
        ≤ ∑ _d ∈ Icc 1 T, (1 : ℝ) := sum_le_sum fun d hd ↦
          (ArithmeticFunction.abs_moebius_mul_le d _).trans
            (abs_card_sq_dvd_and_modEq_sub_lt hq ha
              (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hd).1) hx).le
      _ = T := by simp
  -- The tail of the series is at most `1 / (T + 1/2)`.
  have htail : |tail| ≤ 1 / ((T : ℝ) + 1 / 2) := abs_tsum_moebius_div_sq_coprime_tail_le q T
  have hxq : x / q ≤ x := div_le_self hx (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hq))
  rw [hexp, hmain]
  calc |∑ d ∈ Icc 1 T, (μ d : ℝ) * count d - (∑ d ∈ Icc 1 T, (μ d : ℝ) * main d + x / q * tail)|
      = |∑ d ∈ Icc 1 T, (μ d : ℝ) * (count d - main d) - x / q * tail| := by
        simp only [mul_sub, sum_sub_distrib, sub_sub]
    _ ≤ |∑ d ∈ Icc 1 T, (μ d : ℝ) * (count d - main d)| + x / q * |tail| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / q)]
    _ ≤ T + x * (1 / ((T : ℝ) + 1 / 2)) := by
        gcongr
    _ ≤ 2 * √x + 5 / 3 := natSqrt_add_mul_one_div_le hx

end TauCeti
