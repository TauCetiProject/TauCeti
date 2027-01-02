/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Squarefree.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.PSeries.Tail
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Basic
import TauCeti.NumberTheory.EulerProduct.Zeta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Squarefree integers in residue classes

For a modulus `q ≥ 1` and a residue `a` coprime to `q`, the squarefree `n` with `1 ≤ n ≤ x` and
`n ≡ a (mod q)` number
`(6 / π²) q⁻¹ ∏_{p ∣ q} (1 - p⁻²)⁻¹ x + O(√x)`,
with the explicit error bound `2√x + 5/3`, uniform in `q`, `a` and `x ≥ 0`
(`TauCeti.abs_card_squarefree_modEq_sub_le`). For `q = 1` this is the count of all squarefree
`n ≤ x`, so the remainder `TauCeti.squarefreeRemainder` obeys the same bound
(`TauCeti.abs_squarefreeRemainder_le`). Applied to the odd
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
by at most `x / (q (⌊√x⌋ + 1/2))` (`TauCeti.abs_tsum_nat_add_le_of_abs_le_one_div_sq`), and the
two errors add up to at most `2√x + 5/3` (`Real.nat_sqrt_floor_add_div_le_two_mul_sqrt_add`). The
complete series is
`∑_{(d, q) = 1} μ(d) / d² = L(χ₀, 2)⁻¹ = (6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`, where `χ₀` is the
trivial Dirichlet character modulo `q` (`TauCeti.tsum_moebius_div_sq_coprime`).

## Main results

* `TauCeti.summable_moebius_div_sq_coprime` and `TauCeti.tsum_moebius_div_sq_coprime`: the
  series `∑_{(d, q) = 1} μ(d) / d²` converges absolutely to `(6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`.
* `TauCeti.abs_card_squarefree_modEq_sub_le`: the squarefree integers in a coprime residue
  class, with the explicit error bound `2√x + 5/3`.
* `TauCeti.abs_squarefreeRemainder_le`: its case `q = 1`, the explicit bound
  `|Q(x) - 6x/π²| ≤ 2√x + 5/3` for the squarefree remainder.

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

/-- **The Möbius series over the integers coprime to `q`.** For `q ≠ 0`,
`∑_{(d, q) = 1} μ(d) / d² = (6 / π²) ∏_{p ∣ q} (1 - p⁻²)⁻¹`; divided by `q`, this is the density
of the squarefree integers in each residue class `a` modulo `q` with `a` coprime to `q`. The
series is `1 / L(χ₀, 2)` for the trivial Dirichlet character `χ₀` modulo `q`, and
`L(χ₀, 2) = ζ(2) ∏_{p ∣ q} (1 - p⁻²)`. -/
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

/-! ### Squarefree integers in a residue class -/

/-- The `n ≤ x` with `d² ∣ n` and `n ≡ a (mod q)`, for `a` coprime to `q`: if `d` is coprime to
`q` they form one residue class modulo `d² q` and number `x / (d² q)` up to an error less than
one, and otherwise there are none. (For `d = 0` both the count and the main term are
zero.) -/
private theorem abs_card_sq_dvd_and_modEq_sub_lt {q a d : ℕ} (hq : q ≠ 0) (ha : a.Coprime q)
    {x : ℝ} (hx : 0 ≤ x) :
    |(#{n ∈ Icc 1 ⌊x⌋₊ | d ^ 2 ∣ n ∧ n ≡ a [MOD q]} : ℝ) -
      (if d.Coprime q then x / q * (1 / (d : ℝ) ^ 2) else 0)| < 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  split_ifs with hdq
  · have hco : (d ^ 2).Coprime q := hdq.pow_left 2
    have h := Nat.abs_card_Ioc_floor_filter_modEq_sub_div_lt hx
      (r := d ^ 2 * q) (by positivity) (Nat.chineseRemainder hco 0 a)
    rw [Nat.filter_dvd_and_modEq_eq_filter_modEq_mul hco,
      show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_add_one_left_eq_Ioc 0 _]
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

/-- The main term `(6 / π²) q⁻¹ ∏_{p ∣ q} (1 - p⁻²)⁻¹ x`, split as the part of its series with
`d ≤ T` plus `x / q` times the tail. (For `q = 0` both sides are zero.) -/
private theorem mainTerm_eq_sum_add (q : ℕ) (x : ℝ) (T : ℕ) :
    6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x =
      ∑ d ∈ Icc 1 T, (μ d : ℝ) * (if d.Coprime q then x / q * (1 / (d : ℝ) ^ 2) else 0) +
        x / q * ∑' k : ℕ, (if (k + (T + 1)).Coprime q then
          (μ (k + (T + 1)) : ℝ) / ((k + (T + 1) : ℕ) : ℝ) ^ 2 else 0) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hsplit := (summable_moebius_div_sq_coprime q).sum_Icc_add_tsum_nat_add (by simp) T
  rw [tsum_moebius_div_sq_coprime hq] at hsplit
  rw [show 6 / π ^ 2 / q * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * x =
      x / q * (6 / π ^ 2 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) by ring,
    ← hsplit, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

/-- Modulo `0` the residue class of `a` is `{a}`, so it contains at most one squarefree
`n ≤ x`. -/
private theorem card_squarefree_modEq_zero_le_one (a : ℕ) (x : ℝ) :
    (#{n ∈ Icc 1 ⌊x⌋₊ | Squarefree n ∧ n ≡ a [MOD 0]} : ℝ) ≤ 1 := by
  have hsub : {n ∈ Icc 1 ⌊x⌋₊ | Squarefree n ∧ n ≡ a [MOD 0]} ⊆
      {n ∈ Icc 1 ⌊x⌋₊ | n ≡ a [MOD 0]} :=
    monotone_filter_right _ fun _ _ h ↦ h.2
  exact_mod_cast (card_le_card hsub).trans (Nat.card_filter_modEq_zero_le_one _ a)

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
  · -- Modulo zero the main term vanishes.
    rw [Nat.cast_zero, div_zero, zero_mul, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg x, card_squarefree_modEq_zero_le_one a x]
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
      ∑ d ∈ Icc 1 T, (μ d : ℝ) * main d + x / q * tail := mainTerm_eq_sum_add q x T
  -- Each residue class count is within one of its main term.
  have herr : |∑ d ∈ Icc 1 T, (μ d : ℝ) * (count d - main d)| ≤ T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 T, |(μ d : ℝ) * (count d - main d)|
        ≤ ∑ _d ∈ Icc 1 T, (1 : ℝ) := sum_le_sum fun d _ ↦
          (ArithmeticFunction.abs_moebius_mul_le d _).trans
            (abs_card_sq_dvd_and_modEq_sub_lt hq ha hx).le
      _ = T := by simp
  -- The tail of the series is at most `1 / (T + 1/2)`.
  have htail : |tail| ≤ 1 / ((T : ℝ) + 1 / 2) :=
    abs_tsum_nat_add_le_of_abs_le_one_div_sq fun n _ ↦ by
      simp only [g]
      split_ifs
      · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ 2)]
        gcongr
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      · rw [abs_zero]
        positivity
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
    _ ≤ 2 * √x + 5 / 3 := by
        rw [mul_one_div]
        exact Real.nat_sqrt_floor_add_div_le_two_mul_sqrt_add x

/-- **An explicit bound for the squarefree remainder.** For every real `x ≥ 0`,
`|Q(x) - 6x/π²| ≤ 2√x + 5/3`: the case `q = a = 1` of
`TauCeti.abs_card_squarefree_modEq_sub_le`. -/
theorem abs_squarefreeRemainder_le {x : ℝ} (hx : 0 ≤ x) :
    |squarefreeRemainder x| ≤ 2 * √x + 5 / 3 := by
  have h := abs_card_squarefree_modEq_sub_le (Nat.coprime_one_right 1) hx
  simp only [Nat.modEq_one, and_true, Nat.primeFactors_one, prod_empty, Nat.cast_one, div_one,
    mul_one] at h
  rwa [squarefreeRemainder_def, squarefreeCount_eq_card, ← div_mul_eq_mul_div]

end TauCeti
