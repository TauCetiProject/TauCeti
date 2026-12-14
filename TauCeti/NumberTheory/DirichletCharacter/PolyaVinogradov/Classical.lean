/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Int.Interval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.InducedSum

/-!
# The classical explicit Pólya–Vinogradov inequality

This module establishes the Gauss-sum expansion and the classical explicit Pólya–Vinogradov
inequality with leading constant `2 / π` for interval sums of complex Dirichlet characters,
following Pomerance (2011), Lemma 4 and displays (4)–(10), and Montgomery–Vaughan (2007), §9.4.

For a primitive character `χ : DirichletCharacter ℂ q` of level `q ≥ 2`, the Gauss-sum inversion
formula expresses every interval sum `S_χ(M, N) = ∑_{M < n ≤ M + N} χ n` as

`S_χ(M, N) = τ(χ⁻¹)⁻¹ ∑_{b = 1}^{q - 1} χ⁻¹(b) ∑_{M < n ≤ M + N} e(b n / q)`,

where `τ(χ⁻¹) = gaussSum χ⁻¹ ZMod.stdAddChar` has modulus `√q`. Evaluating each inner geometric
sum gives `‖∑_{M < n ≤ M + N} e(b n / q)‖ = |sin (π b N / q)| / sin (π b / q)`, which is at most
`min(N, (sin (π b / q))⁻¹)`, yielding the frequency-by-frequency bound

`‖S_χ(M, N)‖ ≤ q ^ (-1 / 2) ∑_{b = 1}^{q - 1} min(N, (sin (π b / q))⁻¹)`.

Combining this bound with the cosecant-sum estimate
`∑_{b = 1}^{q - 1} (sin (π b / q))⁻¹ < (2 q / π) log (4 q / π)`
(`Real.sum_inv_sin_pi_mul_div_lt`) proves the sharp classical bound
`M_χ < (2 / π) √q log (4 q / π)` together with Pomerance's form
`M_χ < (2 / π) √q (log q + log (4 / π) + π ^ 2 / (12 q ^ 2))` and the simplified consequence
`M_χ < √q log q`. Reduction to the conductor
(`maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter`) extends both forms to arbitrary
nonprincipal characters at the cost of `2 ^ ω(r)`, where
`r = radical q / gcd (radical q) χ.conductor`.

## Main results

* `DirichletCharacter.intervalSum_eq_inv_gaussSum_mul_sum`: the Gauss-sum expansion of
  `χ.intervalSum M N` for a primitive character of level `q ≥ 2`.
* `DirichletCharacter.norm_intervalSum_le_inv_sqrt_mul_sum_min`: the `min(N, (sin (π b / q))⁻¹)`
  bound for `‖χ.intervalSum M N‖`.
* `DirichletCharacter.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log`,
  `DirichletCharacter.norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log`: the sharp classical
  explicit Pólya–Vinogradov bound `(2 / π) √q log (4 q / π)`.
* `DirichletCharacter.maxIntervalSum_lt_classical`,
  `DirichletCharacter.polya_vinogradov_classical`: the classical explicit Pólya–Vinogradov bound
  `(2 / π) √q (log q + log (4 / π) + π ^ 2 / (12 q ^ 2))`.
* `DirichletCharacter.maxIntervalSum_lt_sqrt_mul_log`,
  `DirichletCharacter.norm_intervalSum_lt_sqrt_mul_log`: the simplified bound `√q log q` for
  primitive characters of level `q ≥ 2`.
* `DirichletCharacter.maxIntervalSum_lt_two_pow_cardDistinctFactors_mul`,
  `DirichletCharacter.norm_intervalSum_lt_two_pow_cardDistinctFactors_mul`,
  `DirichletCharacter.maxIntervalSum_lt_two_pow_cardDistinctFactors_mul_classical`,
  `DirichletCharacter.norm_intervalSum_lt_two_pow_cardDistinctFactors_mul_classical`: extensions to
  every nonprincipal character via its primitive character.

## References

* C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), 531–542,
  Lemma 4 and displays (4)–(10).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press (2007), §9.4.
-/

public section

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.omega Real

namespace DirichletCharacter

/-- The norm of `ZMod.stdAddChar (b : ZMod q) ^ k - 1` is `2 |sin (π b k / q)|`. -/
private lemma norm_stdAddChar_pow_sub_one {q : ℕ} [NeZero q] (b k : ℕ) :
    ‖(ZMod.stdAddChar (b : ZMod q)) ^ k - 1‖ = 2 * |Real.sin (π * b * k / q)| := by
  have hchar : (ZMod.stdAddChar (b : ZMod q)) ^ k =
      Complex.exp (Complex.I * ((2 * (π * b * k / q) : ℝ) : ℂ)) := by
    rw [show (b : ZMod q) = ((b : ℤ) : ZMod q) by simp, ZMod.stdAddChar_coe,
      ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The exact sine-ratio modulus of an interval sum of the standard additive character at a
nonzero frequency `0 < b < q`. -/
private lemma norm_sum_Ioc_stdAddChar_eq {q : ℕ} [NeZero q] {b : ℕ} (hb0 : 0 < b) (hbq : b < q)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q))‖ =
      |Real.sin (π * b * N / q)| / Real.sin (π * b / q) := by
  have hbq_ne : (b : ZMod q) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbq, ZMod.val_zero] at hval
    omega
  have hz : ZMod.stdAddChar (b : ZMod q) ≠ 1 := by
    intro h
    exact hbq_ne (ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using h))
  have hgeom : ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q)) =
      ZMod.stdAddChar ((b : ZMod q) * ((M : ZMod q) + 1)) *
        ∑ k ∈ range N, (ZMod.stdAddChar (b : ZMod q)) ^ k := by
    rw [Int.Ioc_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, sum_map, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      Int.cast_add, Int.cast_one, Int.cast_natCast, mul_add, AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, mul_comm] using
      (ZMod.stdAddChar (N := q)).map_nsmul_eq_pow k (b : ZMod q)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsin_pos : 0 < Real.sin (π * b / q) := by
    refine Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hb0)) hqpos) ?_
    rw [div_lt_iff₀ hqpos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hbq) Real.pi_pos
  rw [hgeom, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, geom_sum_eq hz, norm_div,
    norm_stdAddChar_pow_sub_one b N]
  have hden : ‖ZMod.stdAddChar (b : ZMod q) - 1‖ = 2 * Real.sin (π * b / q) := by
    simpa only [pow_one, Nat.cast_one, mul_one, abs_of_pos hsin_pos] using
      norm_stdAddChar_pow_sub_one (q := q) b 1
  rw [hden, mul_div_mul_left _ _ two_ne_zero]

/-- For a nonzero frequency `0 < b < q`, an interval sum of `ZMod.stdAddChar` of length `N` has
modulus at most `min N (sin (π b / q))⁻¹`. -/
private lemma norm_sum_Ioc_stdAddChar_le_min {q : ℕ} [NeZero q] {b : ℕ} (hb0 : 0 < b)
    (hbq : b < q) (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q))‖ ≤
      min (N : ℝ) (Real.sin (π * b / q))⁻¹ := by
  refine le_min ?_ ?_
  · refine (norm_sum_le _ _).trans_eq ?_
    calc
      ∑ n ∈ Ioc M (M + N), ‖ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q))‖
          = ∑ _n ∈ Ioc M (M + N), (1 : ℝ) := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      _ = (N : ℝ) := by
        simp [Int.card_Ioc]
  · rw [norm_sum_Ioc_stdAddChar_eq hb0 hbq M N, div_eq_mul_inv]
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hsin_pos : 0 < Real.sin (π * b / q) := by
      refine Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hb0)) hqpos) ?_
      rw [div_lt_iff₀ hqpos]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hbq) Real.pi_pos
    exact mul_le_of_le_one_left (inv_nonneg.mpr hsin_pos.le) (Real.abs_sin_le_one _)

/-- **Gauss-sum expansion of a character interval sum.** For a primitive complex Dirichlet
character `χ` modulo `q ≥ 2` and any `M ∈ ℤ`, `N ∈ ℕ`,
`S_χ(M, N) = τ(χ⁻¹)⁻¹ ∑_{b = 1}^{q - 1} χ⁻¹(b) ∑_{M < n ≤ M + N} e(b n / q)`. -/
theorem intervalSum_eq_inv_gaussSum_mul_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    χ.intervalSum M N = (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ *
      ∑ b ∈ Ico 1 q, χ⁻¹ (b : ZMod q) *
        ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q)) := by
  have hshift (n : ZMod q) :
      χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ b : ZMod q, χ⁻¹ b * ZMod.stdAddChar (b * n) := by
    have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv n
    rw [inv_inv, gaussSum] at h
    simpa only [AddChar.mulShift_apply, mul_comm n] using h.symm
  have hmul : χ.intervalSum M N * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ b : ZMod q, χ⁻¹ b *
        ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar (b * (n : ZMod q)) := by
    rw [intervalSum_def, sum_mul]
    simp_rw [hshift]
    rw [sum_comm]
    simp_rw [mul_sum]
  have hsum_Ico :
      ∑ b : ZMod q, χ⁻¹ b * ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar (b * (n : ZMod q)) =
        ∑ b ∈ Ico 1 q, χ⁻¹ (b : ZMod q) *
          ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q)) := by
    have hval := ZMod.sum_val_eq_sum_range (n := q) (fun b : ℕ ↦
      χ⁻¹ (b : ZMod q) * ∑ n ∈ Ioc M (M + N), ZMod.stdAddChar ((b : ZMod q) * (n : ZMod q)))
    simp only [ZMod.natCast_zmod_val] at hval
    rw [hval, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < q)]
    simp [χ⁻¹.map_zero' (by omega : q ≠ 1)]
  have hτ : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
    gaussSum_inv_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar q)
  rw [hsum_Ico] at hmul
  rw [← hmul, mul_comm (gaussSum _ _)⁻¹, mul_inv_cancel_right₀ hτ]

/-- **Frequency-by-frequency Pólya–Vinogradov bound.** For a primitive complex Dirichlet
character `χ` modulo `q ≥ 2` and any `M ∈ ℤ`, `N ∈ ℕ`,
`‖S_χ(M, N)‖ ≤ q ^ (-1 / 2) ∑_{b = 1}^{q - 1} min(N, (sin (π b / q))⁻¹)`. -/
theorem norm_intervalSum_le_inv_sqrt_mul_sum_min {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ ≤
      (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  rw [χ.intervalSum_eq_inv_gaussSum_mul_sum hχ hq M N, norm_mul, norm_inv,
    hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  obtain ⟨hb1, hbq⟩ := mem_Ico.mp hb
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ⁻¹.norm_le_one _)).trans
    (norm_sum_Ioc_stdAddChar_le_min hb1 hbq M N)

/-- **Classical explicit Pólya–Vinogradov inequality (sharp `log (4 q / π)` form, maximal
interval sum).** For a primitive complex Dirichlet character `χ` modulo `q ≥ 2`,
`M_χ < (2 / π) √q log (4 q / π)`. -/
theorem maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ.maxIntervalSum < 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
  obtain ⟨M, -, N, -, hMN⟩ := χ.exists_norm_intervalSum_eq_maxIntervalSum
  rw [← hMN]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  calc
    ‖χ.intervalSum M N‖
        ≤ (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, min (N : ℝ) (Real.sin (π * b / q))⁻¹ :=
      χ.norm_intervalSum_le_inv_sqrt_mul_sum_min hχ hq M N
    _ ≤ (Real.sqrt q)⁻¹ * ∑ b ∈ Ico 1 q, (Real.sin (π * b / q))⁻¹ := by
      gcongr
      exact min_le_right _ _
    _ < (Real.sqrt q)⁻¹ * ((2 * q / π) * Real.log (4 * q / π)) := by
      gcongr
      exact Real.sum_inv_sin_pi_mul_div_lt (by omega)
    _ = 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
      field_simp [hsqrt.ne', Real.pi_ne_zero]
      rw [Real.sq_sqrt hqpos.le]

/-- **Classical explicit Pólya–Vinogradov inequality (sharp `log (4 q / π)` form).** For a
primitive complex Dirichlet character `χ` modulo `q ≥ 2` and all `M ∈ ℤ`, `N ∈ ℕ`,
`‖S_χ(M, N)‖ < (2 / π) √q log (4 q / π)`. -/
theorem norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < 2 / π * Real.sqrt q * Real.log (4 * q / π) := by
  have : NeZero q := ⟨by omega⟩
  have hne : χ ≠ 1 := by
    rw [ne_eq, hχ.eq_one_iff]
    omega
  exact (norm_intervalSum_le_maxIntervalSum hne M N).trans_lt
    (χ.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log hχ hq)

/-- `log (4 q / π) < log q + log (4 / π) + π ^ 2 / (12 q ^ 2)` for `q > 0`. -/
private lemma log_four_mul_div_pi_lt {q : ℕ} (hq : 0 < q) :
    Real.log (4 * q / π) < Real.log q + Real.log (4 / π) + π ^ 2 / (12 * (q : ℝ) ^ 2) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h4pi : (4 : ℝ) / π ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have hlog : Real.log (4 * q / π) = Real.log q + Real.log (4 / π) := by
    rw [show (4 : ℝ) * q / π = (q : ℝ) * (4 / π) by ring, Real.log_mul hq0 h4pi]
  rw [hlog]
  have hpos : 0 < π ^ 2 / (12 * (q : ℝ) ^ 2) := by positivity
  linarith

/-- **Classical explicit Pólya–Vinogradov inequality (maximal interval sum).** For a primitive
complex Dirichlet character `χ` modulo `q ≥ 2`,
`M_χ < (2 / π) √q (log q + log (4 / π) + π ^ 2 / (12 q ^ 2))`. -/
theorem maxIntervalSum_lt_classical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ.maxIntervalSum <
      2 / π * Real.sqrt q * (Real.log q + Real.log (4 / π) + π ^ 2 / (12 * (q : ℝ) ^ 2)) := by
  have hcoeff : 0 < 2 / π * Real.sqrt q := by
    have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    positivity
  exact (χ.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log hχ hq).trans
    (mul_lt_mul_of_pos_left (log_four_mul_div_pi_lt (by omega)) hcoeff)

/-- **Classical explicit Pólya–Vinogradov inequality.** For a primitive complex Dirichlet character
`χ` modulo `q ≥ 2` and all `M ∈ ℤ`, `N ∈ ℕ`,
`‖S_χ(M, N)‖ < (2 / π) √q (log q + log (4 / π) + π ^ 2 / (12 q ^ 2))`. -/
theorem polya_vinogradov_classical {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      2 / π * Real.sqrt q * (Real.log q + Real.log (4 / π) + π ^ 2 / (12 * (q : ℝ) ^ 2)) := by
  have : NeZero q := ⟨by omega⟩
  have hne : χ ≠ 1 := by
    rw [ne_eq, hχ.eq_one_iff]
    omega
  exact (norm_intervalSum_le_maxIntervalSum hne M N).trans_lt (χ.maxIntervalSum_lt_classical hχ hq)

/-- `(2 / π) log (4 q / π) < log q` for every integer `q ≥ 3`. -/
private lemma two_div_pi_mul_log_four_mul_div_pi_lt_log {q : ℕ} (hq : 3 ≤ q) :
    2 / π * Real.log (4 * q / π) < Real.log q := by
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_eq : Real.log (4 * q / π) = Real.log q + Real.log (4 / π) := by
    rw [show (4 : ℝ) * q / π = (q : ℝ) * (4 / π) by ring,
      Real.log_mul (by linarith) (div_ne_zero (by norm_num) Real.pi_ne_zero)]
  have h4pi : 2 * Real.log (4 / π) < Real.log 3 := by
    have hpow : 2 * Real.log (4 / π) = Real.log ((4 / π) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [hpow]
    refine Real.log_lt_log (by positivity) ?_
    have hlt : (4 : ℝ) / π < 4 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3
    have hsq : ((4 : ℝ) / π) ^ 2 < (4 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith [hsq]
  have hlogq : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) hq3
  have hlogq_pos : 0 < Real.log q := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).trans_le hlogq
  rw [hlog_eq, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  nlinarith

/-- **Simplified classical Pólya–Vinogradov inequality (maximal interval sum).** For a primitive
complex Dirichlet character `χ` modulo `q ≥ 2`, `M_χ < √q log q`. In particular this applies to
every nonprincipal character modulo a prime `p`. -/
theorem maxIntervalSum_lt_sqrt_mul_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ.maxIntervalSum < Real.sqrt q * Real.log q := by
  have hne : χ ≠ 1 := by
    rw [ne_eq, hχ.eq_one_iff]
    omega
  have hq3 : 3 ≤ q := three_le_level_of_ne_one hne
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  calc
    χ.maxIntervalSum < 2 / π * Real.sqrt q * Real.log (4 * q / π) :=
      χ.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log hχ hq
    _ = Real.sqrt q * (2 / π * Real.log (4 * q / π)) := by ring
    _ < Real.sqrt q * Real.log q :=
      mul_lt_mul_of_pos_left (two_div_pi_mul_log_four_mul_div_pi_lt_log hq3) hsqrt

/-- **Simplified classical Pólya–Vinogradov inequality.** For a primitive complex Dirichlet
character `χ` modulo `q ≥ 2` and all `M ∈ ℤ`, `N ∈ ℕ`, `‖S_χ(M, N)‖ < √q log q`. -/
theorem norm_intervalSum_lt_sqrt_mul_log {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 2 ≤ q) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ < Real.sqrt q * Real.log q := by
  have : NeZero q := ⟨by omega⟩
  have hne : χ ≠ 1 := by
    rw [ne_eq, hχ.eq_one_iff]
    omega
  exact (norm_intervalSum_le_maxIntervalSum hne M N).trans_lt
    (χ.maxIntervalSum_lt_sqrt_mul_log hχ hq)

/-- **Classical explicit Pólya–Vinogradov inequality for nonprincipal characters (sharp
`log (4 q* / π)` form).** For every nonprincipal complex Dirichlet character `χ` of nonzero level
`q`, with conductor `q*` and `r = radical q / gcd (radical q) q*`,
`M_χ < 2 ^ ω(r) * (2 / π) √q* log (4 q* / π)`. -/
theorem maxIntervalSum_lt_two_pow_cardDistinctFactors_mul {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.maxIntervalSum <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond : 2 ≤ χ.conductor := by
    have := three_le_conductor_of_ne_one hχ
    omega
  calc
    χ.maxIntervalSum
        ≤ 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
            χ.primitiveCharacter.maxIntervalSum :=
      χ.maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter hχ
    _ < 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
          (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) := by
      gcongr
      exact χ.primitiveCharacter.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log
        χ.primitiveCharacter_isPrimitive hcond

/-- **Classical explicit Pólya–Vinogradov inequality for nonprincipal characters (sharp
`log (4 q* / π)` form).** For every nonprincipal complex Dirichlet character `χ` of nonzero level
`q`, with conductor `q*` and `r = radical q / gcd (radical q) q*`, and all `M ∈ ℤ`, `N ∈ ℕ`,
`‖S_χ(M, N)‖ < 2 ^ ω(r) * (2 / π) √q* log (4 q* / π)`. -/
theorem norm_intervalSum_lt_two_pow_cardDistinctFactors_mul {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor * Real.log (4 * χ.conductor / π)) :=
  (norm_intervalSum_le_maxIntervalSum hχ M N).trans_lt
    (χ.maxIntervalSum_lt_two_pow_cardDistinctFactors_mul hχ)

/-- **Classical explicit Pólya–Vinogradov inequality for nonprincipal characters (maximal
interval sum).** For every nonprincipal complex Dirichlet character `χ` of nonzero level `q`,
with conductor `q*` and `r = radical q / gcd (radical q) q*`,
`M_χ < 2 ^ ω(r) * (2 / π) √q* (log q* + log (4 / π) + π ^ 2 / (12 q* ^ 2))`. -/
theorem maxIntervalSum_lt_two_pow_cardDistinctFactors_mul_classical {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.maxIntervalSum <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor *
          (Real.log χ.conductor + Real.log (4 / π) + π ^ 2 / (12 * (χ.conductor : ℝ) ^ 2))) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond : 2 ≤ χ.conductor := by
    have := three_le_conductor_of_ne_one hχ
    omega
  calc
    χ.maxIntervalSum
        ≤ 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
            χ.primitiveCharacter.maxIntervalSum :=
      χ.maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter hχ
    _ < 2 ^ ω (radical q / (radical q).gcd χ.conductor) *
          (2 / π * Real.sqrt χ.conductor *
            (Real.log χ.conductor + Real.log (4 / π) + π ^ 2 / (12 * (χ.conductor : ℝ) ^ 2))) := by
      gcongr
      exact χ.primitiveCharacter.maxIntervalSum_lt_classical χ.primitiveCharacter_isPrimitive hcond

/-- **Classical explicit Pólya–Vinogradov inequality for nonprincipal characters.** For every
nonprincipal complex Dirichlet character `χ` of nonzero level `q`, with conductor `q*` and
`r = radical q / gcd (radical q) q*`, and all `M ∈ ℤ`, `N ∈ ℕ`,
`‖S_χ(M, N)‖ < 2 ^ ω(r) * (2 / π) √q* (log q* + log (4 / π) + π ^ 2 / (12 q* ^ 2))`. -/
theorem norm_intervalSum_lt_two_pow_cardDistinctFactors_mul_classical {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      2 ^ ω (radical q / (radical q).gcd χ.conductor) *
        (2 / π * Real.sqrt χ.conductor *
          (Real.log χ.conductor + Real.log (4 / π) + π ^ 2 / (12 * (χ.conductor : ℝ) ^ 2))) :=
  (norm_intervalSum_le_maxIntervalSum hχ M N).trans_lt
    (χ.maxIntervalSum_lt_two_pow_cardDistinctFactors_mul_classical hχ)

end DirichletCharacter
