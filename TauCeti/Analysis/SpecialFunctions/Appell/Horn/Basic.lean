/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Topology.Algebra.Order.Field

/-!
# Horn's series `G₂` and `G₃`

Horn's double hypergeometric series (DLMF 16.14.5–16.14.6; Aomoto–Kita, §3.1.9)

```text
G₂(α, α′; β, β′; x, y) = ∑_{m,n} (α)ₘ (α′)ₙ (β)ₙ₋ₘ (β′)ₘ₋ₙ xᵐ yⁿ / (m! n!),
G₃(α, α′; x, y)        = ∑_{m,n} (α)₂ₙ₋ₘ (α′)₂ₘ₋ₙ xᵐ yⁿ / (m! n!)
```

involve the Pochhammer symbol at an integer index, `(a)ₖ = Γ(a + k) / Γ(a)` (`Complex.pochZ`),
which away from the nonpositive integers, for `k = −j < 0`, is `(−1)ʲ / (1 − a)ⱼ`. The series
are Horn's functions for nonintegral `β, β′`, resp. `α, α′`. We show that the series `G₂`
converges absolutely on the bidisc
`max(‖x‖, ‖y‖) < 1`, and the series `G₃` on `‖x‖ + ‖y‖ < 1/4`, for all parameters (at integral
ones only through the value `Γ(a + k) / Γ(a)`, which vanishes at the poles of `Γ`); both sums
are analytic there.

The proofs rest on the growth of the Pochhammer symbol, from Euler's limit formula: for every
`σ > 1`, `‖(a)ⱼ‖ ≤ C σʲ j!` and, if `a` is not a nonpositive integer, `j! ≤ C σʲ ‖(a)ⱼ‖`. For `G₂`
this bounds `(β)ₖ (β′)₋ₖ` by `C σ^(2|k|)`; for `G₃` it bounds `(α)₂ₙ₋ₘ (α′)₂ₘ₋ₙ` by
`C (4σ³)^(m+n) (m + n)!`, so that `G₃` is dominated by `∑ (m+n choose m) (4σ³‖x‖)ᵐ (4σ³‖y‖)ⁿ`.
Analyticity then follows from `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`.

Adapted from `lean-DLMF` (https://github.com/bjbraams/lean-DLMF),
`DLMF/GeneralizedHypergeometric/Appell/SeriesAndDifferentialEquations.lean`; the coefficient
recurrences are adapted from `DLMF/GeneralizedHypergeometric/Appell/HornDifferentialEquations.lean`
of the same project.

## Main definitions

* `Complex.pochZ`: the Gamma quotient `Γ(a + k) / Γ(a)` at an integer index `k`, the Pochhammer
  symbol `(a)ₖ` when neither `a` nor `a + k` is a nonpositive integer.
* `Complex.hornG3Domain`: the domain `‖x‖ + ‖y‖ < 1/4`.
* `Complex.hornG2`, `Complex.hornG3`: Horn's series.
* `Complex.hornG2Coeff`, `Complex.hornG3Coeff`: their coefficients.

The bidisc `Complex.appellBidisc` comes from `TauCeti.Analysis.SpecialFunctions.Appell.Domains`.

## Main results

* `Complex.pochZ_add_one`: the shift recurrence away from a zero shifted parameter, and
  `Complex.pochZ_add_one_of_forall_ne`: at every index, for `a` not a positive integer.
* `Complex.summable_hornG2`, `Complex.summable_hornG3`: absolute convergence.
* `Complex.hornG2_eq_tsum`, `Complex.hornG3_eq_tsum`: the series as double power series in the
  coefficients `Complex.hornG2Coeff`, `Complex.hornG3Coeff`, with
  `Complex.summable_norm_hornG2Coeff`, `Complex.summable_norm_hornG3Coeff` and the symmetries
  `Complex.hornG2Coeff_swap`, `Complex.hornG3Coeff_swap`.
* `Complex.hornG2Coeff_zero_zero`, `Complex.hornG3Coeff_zero_zero`: the constant coefficients.
* `Complex.hornG2Coeff_recurrence_left`, `Complex.hornG3Coeff_recurrence_left`: the coefficient
  recurrences in the first index, from `Γ(z + 1) = z Γ(z)`.
* `Complex.hornG2Coeff_recurrence_right`, `Complex.hornG3Coeff_recurrence_right`: the corresponding
  recurrences in the second index, by symmetry.
* `Complex.analyticOnNhd_hornG2`, `Complex.analyticOnNhd_hornG3`: analyticity.
-/

public section

noncomputable section

open Filter Topology Asymptotics
open scoped Nat

namespace Complex

/-! ### The Pochhammer symbol at an integer index -/

/-- The Gamma quotient `Γ(a + k) / Γ(a)` for every complex `a` and integer `k`. It agrees with
the integer-index Pochhammer symbol `(a)ₖ` whenever neither `a` nor `a + k` is a nonpositive
integer: then it is `a(a + 1)⋯(a + k − 1)` for `k ≥ 0` (`pochZ_natCast`) and `(−1)ⁿ / (1 − a)ₙ`
for `k = −n` (`pochZ_neg_natCast`). Elsewhere it is `0`, since Mathlib assigns `Γ = 0` at the
poles: at a nonpositive integer `a` (`pochZ_neg_natCast_left`), where `(a)ₖ` is classically
finite and in general nonzero, and at a positive integer `a` with `a + k ≤ 0`
(`pochZ_eq_zero_of_add_eq_neg_natCast`), where `(a)ₖ` classically has a pole. -/
def pochZ (a : ℂ) (k : ℤ) : ℂ := Gamma (a + k) / Gamma a

theorem pochZ_def (a : ℂ) (k : ℤ) : pochZ a k = Gamma (a + k) / Gamma a := (rfl)

/-- The shift recurrence for the integer-index Gamma quotient, valid when `a + k ≠ 0`,
including at negative integer poles. -/
theorem pochZ_add_one (a : ℂ) (k : ℤ) (h : a + k ≠ 0) :
    pochZ a (k + 1) = (a + k) * pochZ a k := by
  rw [pochZ_def, pochZ_def, Int.cast_add, Int.cast_one, ← add_assoc, Gamma_add_one _ h,
    mul_div_assoc]

/-- The integer-index Gamma quotient vanishes when its parameter is a nonpositive integer. -/
@[simp] theorem pochZ_neg_natCast_left (m : ℕ) (k : ℤ) : pochZ (-m) k = 0 := by
  simp [pochZ_def, Gamma_neg_nat_eq_zero]

/-- The integer-index Gamma quotient vanishes when its shifted parameter is a pole. -/
theorem pochZ_eq_zero_of_add_eq_neg_natCast {a : ℂ} {k : ℤ} {j : ℕ}
    (h : a + k = -j) : pochZ a k = 0 := by
  simp [pochZ_def, h, Gamma_neg_nat_eq_zero]

/-- The shift recurrence for the integer-index Gamma quotient holds for every index `k` when `a`
is not a positive integer: where `a + k = 0`, the parameter `a = -k` is a nonpositive integer
and both sides vanish. -/
theorem pochZ_add_one_of_forall_ne {a : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) (k : ℤ) :
    pochZ a (k + 1) = (a + k) * pochZ a k := by
  by_cases h : a + k = 0
  · rw [h, zero_mul]
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have ha₀ : a = -(j : ℂ) := by push_cast at h; linear_combination h
      rw [ha₀, pochZ_neg_natCast_left]
    · rcases j with _ | j
      · have ha₀ : a = -((0 : ℕ) : ℂ) := by simpa using h
        rw [ha₀, pochZ_neg_natCast_left]
      · exact absurd (by push_cast at h; linear_combination h) (ha j)
  · exact pochZ_add_one a k h

/-- At index zero the Gamma quotient is `1` away from the nonpositive integers. -/
@[simp] theorem pochZ_zero {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) : pochZ a 0 = 1 := by
  simp [pochZ_def, Gamma_ne_zero ha]

/-- At a natural index, `pochZ a n` is the Pochhammer symbol `(a)ₙ`. -/
theorem pochZ_natCast {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) :
    pochZ a n = (ascPochhammer ℂ n).eval a := by
  rw [pochZ_def, Int.cast_natCast, Gamma_add_natCast_eq_ascPochhammer_eval_mul ha,
    mul_div_cancel_right₀ _ (Gamma_ne_zero ha)]

/-- At a negative index, `(a)₋ₙ = (−1)ⁿ / (1 − a)ₙ` (Aomoto–Kita, (3.3)), for `a` not a
nonpositive integer. For a positive integer `a ≤ n` both sides are `0`. -/
theorem pochZ_neg_natCast {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) :
    pochZ a (-n) = (-1) ^ n / (ascPochhammer ℂ n).eval (1 - a) := by
  by_cases hc : ∀ m : ℕ, a - n ≠ -m
  · have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul hc n
    rw [sub_add_cancel] at hG
    have hr : (ascPochhammer ℂ n).eval (a - n) =
        (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) := by
      rw [show a - n = -(n - a) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
        descPochhammer_eval_eq_ascPochhammer, show (n : ℂ) - a - n + 1 = 1 - a by ring]
    have hne : (ascPochhammer ℂ n).eval (1 - a) ≠ 0 := fun h0 => by
      obtain ⟨k, hk, hk'⟩ := (ascPochhammer_eval_eq_zero_iff n (1 - a)).1 h0
      exact hc (n - (k + 1)) (by
        rw [Nat.cast_sub (by omega : k + 1 ≤ n)]; push_cast; linear_combination -hk')
    have hΓ := Gamma_ne_zero hc
    have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [pochZ_def, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, hG, hr,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hne) hΓ)
        hne]
    linear_combination (-(ascPochhammer ℂ n).eval (1 - a) * Gamma (a - n)) * hsq
  · -- `a - n` is a pole of `Γ`, so `a` is a positive integer `≤ n` and both sides vanish
    push Not at hc
    obtain ⟨m, hm⟩ := hc
    have hmn : m < n := by
      by_contra! h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ha j (by push_cast at hm ⊢; linear_combination hm)
    have h0 : (ascPochhammer ℂ n).eval (1 - a) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n (1 - a)).2 ⟨n - 1 - m, by omega, by
        rw [Nat.cast_sub (by omega : m ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; linear_combination -hm⟩
    rw [pochZ_eq_zero_of_add_eq_neg_natCast (by simpa [sub_eq_add_neg] using hm), h0, div_zero]

/-- For every `σ > 1`, `‖(a)₋ₙ‖ n! ≤ C σⁿ`. -/
theorem exists_norm_pochZ_neg_natCast_mul_factorial_le (a : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖pochZ a (-n)‖ * n ! ≤ C * σ ^ n := by
  by_cases ha : ∀ m : ℕ, a ≠ -m
  swap
  · -- at a pole of `Γ`, `pochZ a` is the junk value `0`
    push Not at ha
    obtain ⟨m, rfl⟩ := ha
    exact ⟨0, le_rfl, fun n => by simp⟩
  by_cases h1a : ∀ m : ℕ, 1 - a ≠ -m
  · obtain ⟨C, hC, h⟩ := exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval h1a hσ
    refine ⟨C, hC, fun n => ?_⟩
    have hne := TauCeti.ascPochhammer_eval_ne_zero h1a n
    rw [pochZ_neg_natCast ha, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
      inv_mul_le_iff₀ (norm_pos_iff.2 hne)]
    nlinarith [h n, norm_nonneg ((ascPochhammer ℂ n).eval (1 - a))]
  · -- for a positive integer `a`, only finitely many terms are nonzero
    push Not at h1a
    obtain ⟨m, hm⟩ := h1a
    refine ⟨∑ k ∈ Finset.range (m + 1), ‖pochZ a (-k)‖ * k !, by positivity, fun n => ?_⟩
    have hσn : 1 ≤ σ ^ n := one_le_pow₀ hσ.le
    rcases le_or_gt n m with hn | hn
    · exact (Finset.single_le_sum (f := fun k : ℕ => ‖pochZ a (-k)‖ * k !)
        (fun k _ => by positivity) (Finset.mem_range.2 (by omega))).trans
        (le_mul_of_one_le_right (by positivity) hσn)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have : a + ((-((m + j + 1 : ℕ) : ℤ) : ℤ) : ℂ) = -(j : ℂ) := by
        push_cast; linear_combination -hm
      rw [pochZ_eq_zero_of_add_eq_neg_natCast this, norm_zero, zero_mul]
      positivity

/-- For every `σ > 1`, `‖(a)ₙ‖ ≤ C σⁿ n!` and `‖(a)₋ₙ‖ n! ≤ C σⁿ`. -/
theorem exists_norm_pochZ_le (a : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖pochZ a n‖ ≤ C * σ ^ n * n ! ∧ ‖pochZ a (-n)‖ * n ! ≤ C * σ ^ n := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨C₂, -, h₂⟩ := exists_norm_pochZ_neg_natCast_mul_factorial_le a hσ
  have hp : ∀ n : ℕ, 0 ≤ σ ^ n := fun n => pow_nonneg (by linarith) n
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun n => ⟨?_, (h₂ n).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp n))⟩⟩
  have hb : C₁ * σ ^ n * n ! ≤ max C₁ C₂ * σ ^ n * n ! :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp n))
      (by positivity)
  by_cases ha : ∀ m : ℕ, a ≠ -m
  · rw [pochZ_natCast ha]
    exact (h₁ n).trans hb
  · -- at a pole of `Γ`, `pochZ a` is the junk value `0`
    push Not at ha
    obtain ⟨m, rfl⟩ := ha
    simpa only [pochZ_neg_natCast_left, norm_zero] using (norm_nonneg _).trans ((h₁ n).trans hb)

/-- For every `σ > 1`, `‖(b)ₖ (b′)₋ₖ‖ ≤ C σ^(2|k|)` for all `k ∈ ℤ`. -/
theorem exists_norm_pochZ_mul_pochZ_neg_le (b b' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℤ, ‖pochZ b k * pochZ b' (-k)‖ ≤ C * σ ^ (2 * k.natAbs) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_pochZ_le b hσ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_pochZ_le b' hσ
  have key : ∀ (x y : ℂ) (n : ℕ) {A B : ℝ}, 0 ≤ A → ‖x‖ ≤ A * n ! → ‖y‖ * n ! ≤ B →
      ‖x * y‖ ≤ A * B := fun x y n A B hA hx hy => by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ A * n ! * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = A * (‖y‖ * n !) := by ring
      _ ≤ A * B := mul_le_mul_of_nonneg_left hy hA
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun k => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · calc _ ≤ C₁ * σ ^ n * (C₂ * σ ^ n) := key _ _ n (by positivity) (h₁ n).1 (h₂ n).2
      _ = _ := by rw [Int.natAbs_natCast]; ring
  · rw [neg_neg, mul_comm, Int.natAbs_neg, Int.natAbs_natCast]
    calc _ ≤ C₂ * σ ^ n * (C₁ * σ ^ n) := key _ _ n (by positivity) (h₂ n).1 (h₁ n).2
      _ = _ := by ring

/-- The case `m ≤ 2n` of `exists_norm_pochZ_mul_pochZ_le`. -/
private theorem norm_pochZ_mul_pochZ_le_of_le {a a' : ℂ} {C₁ C₂ σ : ℝ} (hσ : 1 ≤ σ)
    (h₁ : ∀ n : ℕ, ‖pochZ a n‖ ≤ C₁ * σ ^ n * n ! ∧ ‖pochZ a (-n)‖ * n ! ≤ C₁ * σ ^ n)
    (h₂ : ∀ n : ℕ, ‖pochZ a' n‖ ≤ C₂ * σ ^ n * n ! ∧ ‖pochZ a' (-n)‖ * n ! ≤ C₂ * σ ^ n)
    {m n : ℕ} (hm : m ≤ 2 * n) :
    ‖pochZ a (2 * (n : ℤ) - m) * pochZ a' (2 * (m : ℤ) - n)‖ ≤
      C₁ * C₂ * (4 * σ ^ 3) ^ (m + n) * (m + n)! := by
  -- the constants are nonnegative, by the bounds at index `0`
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (h₁ 0).1
  have hC₂ : 0 ≤ C₂ := by simpa using (norm_nonneg _).trans (h₂ 0).1
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 * (n : ℤ) - m = i by omega, norm_mul]
  have h4 : (1 : ℝ) ≤ 4 ^ (m + n) := one_le_pow₀ (by norm_num)
  rcases le_or_gt n (2 * m) with hn | hn
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 * (m : ℤ) - n = l by omega]
    have hil : i + l = m + n := by omega
    have hf : (i ! : ℝ) * l ! ≤ (m + n)! := by
      rw [← hil]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add i l)
    have hs : σ ^ (i + l) ≤ (4 * σ ^ 3) ^ (m + n) := by
      rw [mul_pow, ← pow_mul, hil]
      calc σ ^ (m + n) ≤ σ ^ (3 * (m + n)) := pow_le_pow_right₀ hσ (by omega)
        _ ≤ 4 ^ (m + n) * σ ^ (3 * (m + n)) := le_mul_of_one_le_left (by positivity) h4
    calc ‖pochZ a i‖ * ‖pochZ a' l‖ ≤ (C₁ * σ ^ i * i !) * (C₂ * σ ^ l * l !) :=
          mul_le_mul (h₁ i).1 (h₂ l).1 (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * σ ^ (i + l) * (i ! * l !) := by ring
      _ ≤ C₁ * C₂ * (4 * σ ^ 3) ^ (m + n) * (m + n)! := by gcongr
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn.le
    rw [show 2 * (m : ℤ) - n = -(j : ℤ) by omega]
    have hf : (i ! : ℝ) ≤ 2 ^ i * (j ! * (m + n)!) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ i by omega)
      rw [show i - j = m + n by omega] at h
      have h2 : (i.choose j : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i j
      calc (i ! : ℝ) = i.choose j * (j ! * (m + n)!) := by rw [← h]; push_cast; ring
        _ ≤ _ := by gcongr
    have hs : σ ^ (i + j) * 2 ^ i ≤ (4 * σ ^ 3) ^ (m + n) := by
      rw [mul_pow, ← pow_mul, mul_comm ((4 : ℝ) ^ (m + n))]
      refine mul_le_mul (pow_le_pow_right₀ hσ (by omega)) ?_ (by positivity) (by positivity)
      calc (2 : ℝ) ^ i ≤ 2 ^ (2 * (m + n)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 ^ (m + n) := by rw [pow_mul]; norm_num
    have hj0 : (0 : ℝ) < j ! := by positivity
    have hy : ‖pochZ a' (-j)‖ ≤ C₂ * σ ^ j / j ! := by rw [le_div_iff₀ hj0]; exact (h₂ j).2
    calc ‖pochZ a i‖ * ‖pochZ a' (-j)‖ ≤ (C₁ * σ ^ i * i !) * (C₂ * σ ^ j / j !) :=
          mul_le_mul (h₁ i).1 hy (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * σ ^ i * (2 ^ i * (j ! * (m + n)!))) * (C₂ * σ ^ j / j !) := by gcongr
      _ = C₁ * C₂ * (σ ^ (i + j) * 2 ^ i) * (m + n)! := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr

/-- For every `σ > 1`, `‖(a)₂ₙ₋ₘ (a′)₂ₘ₋ₙ‖ ≤ C (4σ³)^(m+n) (m + n)!`. -/
theorem exists_norm_pochZ_mul_pochZ_le (a a' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ, ‖pochZ a (2 * (n : ℤ) - m) * pochZ a' (2 * (m : ℤ) - n)‖ ≤
      C * (4 * σ ^ 3) ^ (m + n) * (m + n)! := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_pochZ_le a hσ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_pochZ_le a' hσ
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun m n => ?_⟩
  rcases le_or_gt m (2 * n) with hm | hm
  · exact norm_pochZ_mul_pochZ_le_of_le hσ.le h₁ h₂ hm
  · have := norm_pochZ_mul_pochZ_le_of_le hσ.le h₂ h₁ (m := n) (n := m) (by omega)
    rwa [mul_comm (pochZ a' _), mul_comm C₂, add_comm n m] at this

/-! ### Domains -/

/-- `‖x‖ + ‖y‖ < 1/4`, a domain of absolute convergence of Horn's `G₃` in DLMF 16.14.6. -/
def hornG3Domain : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ < 1 / 4}

@[simp] theorem mem_hornG3Domain {p : ℂ × ℂ} : p ∈ hornG3Domain ↔ ‖p.1‖ + ‖p.2‖ < 1 / 4 := (Iff.rfl)

theorem isOpen_hornG3Domain : IsOpen hornG3Domain :=
  isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const

/-! ### Horn's `G₂` -/

/-- Horn's `G₂(α, α′; β, β′; x, y)` (DLMF 16.14.5), for `β, β′ ∉ ℤ`. -/
def hornG2 (a a' b b' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
    pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 /
      (p.1 ! * p.2 ! : ℂ)

theorem hornG2_def (a a' b b' x y : ℂ) :
    hornG2 a a' b b' x y = ∑' p : ℕ × ℕ, (ascPochhammer ℂ p.1).eval a *
      (ascPochhammer ℂ p.2).eval a' * pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) *
        x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ) := (rfl)

/-- DLMF 16.14.5: `G₂` converges absolutely on the bidisc. -/
theorem summable_hornG2 {a a' b b' x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖(ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
      pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 /
        (p.1 ! * p.2 ! : ℂ)‖ := by
  rw [mem_appellBidisc] at h
  obtain ⟨σ, hσ, hσt⟩ := TauCeti.exists_one_lt_pow_mul_lt (max_lt h.1 h.2) 3
  have hσx : σ ^ 3 * ‖x‖ < 1 := lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hσt
  have hσy : σ ^ 3 * ‖y‖ < 1 := lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hσt
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le a' hσ
  obtain ⟨C, hC, hC'⟩ := exists_norm_pochZ_mul_pochZ_neg_le b b' hσ
  refine TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow (C := A * B * C)
    (by positivity) hσx (by positivity) hσy fun m n => ?_
  have hk : ‖pochZ b ((n : ℤ) - m)‖ * ‖pochZ b' ((m : ℤ) - n)‖ ≤ C * σ ^ (2 * (m + n)) := by
    rw [← norm_mul, ← neg_sub (n : ℤ)]
    refine (hC' _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ.le ?_) hC)
    have := Int.natAbs_sub_le (n : ℤ) m
    simp only [Int.natAbs_natCast] at this
    omega
  have hm : ‖(ascPochhammer ℂ m).eval a‖ / m ! ≤ A * σ ^ m := by
    rw [div_le_iff₀ (by positivity)]; exact hA' m
  have hn : ‖(ascPochhammer ℂ n).eval a'‖ / n ! ≤ B * σ ^ n := by
    rw [div_le_iff₀ (by positivity)]; exact hB' n
  calc _ = ‖(ascPochhammer ℂ m).eval a‖ / m ! * (‖(ascPochhammer ℂ n).eval a'‖ / n !) *
        (‖pochZ b ((n : ℤ) - m)‖ * ‖pochZ b' ((m : ℤ) - n)‖) * ‖x‖ ^ m * ‖y‖ ^ n := by
        simp only [norm_div, norm_mul, norm_pow, norm_natCast]
        ring
    _ ≤ A * σ ^ m * (B * σ ^ n) * (C * σ ^ (2 * (m + n))) * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
    _ = A * B * C * ((σ ^ 3 * ‖x‖) ^ m * (σ ^ 3 * ‖y‖) ^ n) := by ring

/-- At the origin, `G₂ = 1`. -/
theorem hornG2_zero_zero (a a' : ℂ) {b b' : ℂ} (hb : ∀ m : ℕ, b ≠ -m)
    (hb' : ∀ m : ℕ, b' ≠ -m) : hornG2 a a' b b' 0 0 = 1 := by
  rw [hornG2_def, tsum_mul_pow_mul_pow_div_zero_zero]
  simp [pochZ_zero hb, pochZ_zero hb']

/-- `G₂` is analytic on the bidisc. -/
theorem analyticOnNhd_hornG2 (a a' b b' : ℂ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hornG2 a a' b b' p.1 p.2) appellBidisc := by
  intro q hq
  rw [mem_appellBidisc] at hq
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (max ‖q.1‖ ‖q.2‖ + 1) / 2 := ⟨_, rfl⟩
  have h₁ := le_max_left ‖q.1‖ ‖q.2‖
  have h₂ := le_max_right ‖q.1‖ ‖q.2‖
  have hmax : max ‖q.1‖ ‖q.2‖ < 1 := max_lt hq.1 hq.2
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hs := summable_hornG2 (a := a) (a' := a') (b := b) (b' := b') (x := r) (y := r)
    (by rw [mem_appellBidisc, Complex.norm_of_nonneg hr0]; constructor <;> linarith)
  simp_rw [hornG2_def]
  exact analyticOnNhd_tsum_mul_pow_mul_pow_div hs q ⟨by linarith, by linarith⟩

/-- The coefficient of `xᵐ yⁿ` in `G₂(α, α′; β, β′; x, y)`. -/
def hornG2Coeff (a a' b b' : ℂ) (p : ℕ × ℕ) : ℂ :=
  (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' * pochZ b ((p.2 : ℤ) - p.1) *
    pochZ b' ((p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ)

/-- The defining formula of `Complex.hornG2Coeff`. -/
theorem hornG2Coeff_def (a a' b b' : ℂ) (p : ℕ × ℕ) :
    hornG2Coeff a a' b b' p =
      (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' * pochZ b ((p.2 : ℤ) - p.1) *
        pochZ b' ((p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ) :=
  (rfl)

/-- The constant coefficient of `G₂` is `Γ(β) / Γ(β) · Γ(β′) / Γ(β′)`, which is `1` when neither
`β` nor `β′` is a nonpositive integer (`Complex.pochZ_zero`) and `0` otherwise. -/
@[simp] theorem hornG2Coeff_zero_zero (a a' b b' : ℂ) :
    hornG2Coeff a a' b b' (0, 0) = pochZ b 0 * pochZ b' 0 := by
  simp [hornG2Coeff_def]

/-- `G₂` as the double power series with coefficients `Complex.hornG2Coeff`. -/
theorem hornG2_eq_tsum (a a' b b' x y : ℂ) :
    hornG2 a a' b b' x y = ∑' p : ℕ × ℕ, hornG2Coeff a a' b b' p * x ^ p.1 * y ^ p.2 :=
  (hornG2_def a a' b b' x y).trans (tsum_congr fun p => by rw [hornG2Coeff_def]; ring)

/-- The double power series of `G₂` converges absolutely on the bidisc. -/
theorem summable_norm_hornG2Coeff (a a' b b' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖hornG2Coeff a a' b b' p * x ^ p.1 * y ^ p.2‖ :=
  (summable_hornG2 h).congr fun p => by rw [hornG2Coeff_def]; ring_nf

/-- The coefficients of `G₂` are symmetric under swapping the two variables together with the
two pairs of parameters. -/
theorem hornG2Coeff_swap (a a' b b' : ℂ) (m n : ℕ) :
    hornG2Coeff a a' b b' (m, n) = hornG2Coeff a' a b' b (n, m) := by
  simp only [hornG2Coeff_def]
  ring

/-- The first-index recurrence
`(m + 1)(β + n − m − 1) c_{m+1,n} = (α + m)(β′ + m − n) c_{m,n}` of the coefficients of `G₂`,
when neither `β` nor `β′` is a positive integer. -/
theorem hornG2Coeff_recurrence_left (a a' : ℂ) {b b' : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1)
    (hb' : ∀ n : ℕ, b' ≠ n + 1) (m n : ℕ) :
    (m + 1 : ℂ) * (b + n - m - 1) * hornG2Coeff a a' b b' (m + 1, n) =
      (a + m) * (b' + m - n) * hornG2Coeff a a' b b' (m, n) := by
  have h₁ := pochZ_add_one_of_forall_ne hb ((n : ℤ) - (m + 1))
  have h₂ := pochZ_add_one_of_forall_ne hb' ((m : ℤ) - n)
  have hsub : (n : ℤ) - (m + 1) + 1 = n - m := by omega
  rw [hsub] at h₁
  have hadd : (m : ℤ) - n + 1 = (m + 1 : ℕ) - n := by omega
  rw [hadd] at h₂
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [hornG2Coeff_def, h₁, h₂, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The second-index recurrence for the coefficients of `G₂`, by symmetry. -/
theorem hornG2Coeff_recurrence_right (a a' : ℂ) {b b' : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1)
    (hb' : ∀ n : ℕ, b' ≠ n + 1) (m n : ℕ) :
    (n + 1 : ℂ) * (b' + m - n - 1) * hornG2Coeff a a' b b' (m, n + 1) =
      (a' + n) * (b + n - m) * hornG2Coeff a a' b b' (m, n) := by
  rw [hornG2Coeff_swap a a' b b' m (n + 1), hornG2Coeff_swap a a' b b' m n]
  exact hornG2Coeff_recurrence_left a' a hb' hb n m

/-! ### Horn's `G₃` -/

/-- Horn's `G₃(α, α′; x, y)` (DLMF 16.14.6), for `α, α′ ∉ ℤ`. -/
def hornG3 (a a' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) *
    x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ)

theorem hornG3_def (a a' x y : ℂ) :
    hornG3 a a' x y = ∑' p : ℕ × ℕ, pochZ a (2 * (p.2 : ℤ) - p.1) *
      pochZ a' (2 * (p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ) := (rfl)

/-- DLMF 16.14.6: `G₃` converges absolutely on `‖x‖ + ‖y‖ < 1/4`. -/
theorem summable_hornG3 {a a' x y : ℂ} (h : (x, y) ∈ hornG3Domain) :
    Summable fun p : ℕ × ℕ => ‖pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) *
      x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ)‖ := by
  rw [mem_hornG3Domain] at h
  obtain ⟨σ, hσ, hσt⟩ := TauCeti.exists_one_lt_pow_mul_lt (show 4 * (‖x‖ + ‖y‖) < 1 by linarith) 3
  replace hσt : 4 * σ ^ 3 * (‖x‖ + ‖y‖) < 1 := by linarith
  obtain ⟨C, hC, hC'⟩ := exists_norm_pochZ_mul_pochZ_le a a' hσ
  refine TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow (C := C)
    (by positivity) hσt (by positivity) hσt fun m n => ?_
  have hb := TauCeti.choose_mul_pow_mul_pow_le_add_pow (u := 4 * σ ^ 3 * ‖x‖) (v := 4 * σ ^ 3 * ‖y‖)
    (by positivity) (by positivity) m n
  calc _ = ‖pochZ a (2 * (n : ℤ) - m) * pochZ a' (2 * (m : ℤ) - n)‖ * ‖x‖ ^ m * ‖y‖ ^ n /
        (m ! * n !) := by
        simp only [norm_div, norm_mul, norm_pow, norm_natCast]
    _ ≤ C * (4 * σ ^ 3) ^ (m + n) * (m + n)! * ‖x‖ ^ m * ‖y‖ ^ n / (m ! * n !) := by
        gcongr
        exact hC' m n
    _ = C * ((m + n).choose m * (4 * σ ^ 3 * ‖x‖) ^ m * (4 * σ ^ 3 * ‖y‖) ^ n) := by
        rw [Nat.cast_add_choose]; field_simp; ring
    _ ≤ C * ((4 * σ ^ 3 * ‖x‖ + 4 * σ ^ 3 * ‖y‖) ^ (m + n)) := by gcongr
    _ = _ := by ring

/-- At the origin, `G₃ = 1`. -/
theorem hornG3_zero_zero {a a' : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (ha' : ∀ m : ℕ, a' ≠ -m) :
    hornG3 a a' 0 0 = 1 := by
  rw [hornG3_def, tsum_mul_pow_mul_pow_div_zero_zero]
  simp [pochZ_zero ha, pochZ_zero ha']

/-- `G₃` is analytic on `‖x‖ + ‖y‖ < 1/4`. -/
theorem analyticOnNhd_hornG3 (a a' : ℂ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => hornG3 a a' p.1 p.2) hornG3Domain := by
  intro q hq
  rw [mem_hornG3Domain] at hq
  obtain ⟨d, hd'⟩ : ∃ d : ℝ, d = (1 / 4 - ‖q.1‖ - ‖q.2‖) / 4 := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd']; linarith
  have hr₁ : 0 ≤ ‖q.1‖ + d := by positivity
  have hr₂ : 0 ≤ ‖q.2‖ + d := by positivity
  have hs := summable_hornG3 (a := a) (a' := a') (x := (‖q.1‖ + d : ℝ)) (y := (‖q.2‖ + d : ℝ))
    (by rw [mem_hornG3Domain, Complex.norm_of_nonneg hr₁, Complex.norm_of_nonneg hr₂]
        linarith)
  simp_rw [hornG3_def]
  exact analyticOnNhd_tsum_mul_pow_mul_pow_div hs q ⟨by linarith, by linarith⟩

/-- The coefficient of `xᵐ yⁿ` in `G₃(α, α′; x, y)`. -/
def hornG3Coeff (a a' : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ)

/-- The defining formula of `Complex.hornG3Coeff`. -/
theorem hornG3Coeff_def (a a' : ℂ) (p : ℕ × ℕ) :
    hornG3Coeff a a' p =
      pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ) :=
  (rfl)

/-- The constant coefficient of `G₃` is `Γ(α) / Γ(α) · Γ(α′) / Γ(α′)`, which is `1` when neither
`α` nor `α′` is a nonpositive integer (`Complex.pochZ_zero`) and `0` otherwise. -/
@[simp] theorem hornG3Coeff_zero_zero (a a' : ℂ) :
    hornG3Coeff a a' (0, 0) = pochZ a 0 * pochZ a' 0 := by
  simp [hornG3Coeff_def]

/-- `G₃` as the double power series with coefficients `Complex.hornG3Coeff`. -/
theorem hornG3_eq_tsum (a a' x y : ℂ) :
    hornG3 a a' x y = ∑' p : ℕ × ℕ, hornG3Coeff a a' p * x ^ p.1 * y ^ p.2 :=
  (hornG3_def a a' x y).trans (tsum_congr fun p => by rw [hornG3Coeff_def]; ring)

/-- The double power series of `G₃` converges absolutely on `‖x‖ + ‖y‖ < 1/4`. -/
theorem summable_norm_hornG3Coeff (a a' : ℂ) {x y : ℂ} (h : (x, y) ∈ hornG3Domain) :
    Summable fun p : ℕ × ℕ => ‖hornG3Coeff a a' p * x ^ p.1 * y ^ p.2‖ :=
  (summable_hornG3 h).congr fun p => by rw [hornG3Coeff_def]; ring_nf

/-- The coefficients of `G₃` are symmetric under swapping the two variables together with the
two parameters. -/
theorem hornG3Coeff_swap (a a' : ℂ) (m n : ℕ) :
    hornG3Coeff a a' (m, n) = hornG3Coeff a' a (n, m) := by
  simp only [hornG3Coeff_def]
  ring

/-- The first-index recurrence
`(m + 1)(α + 2n − m − 1) c_{m+1,n} = (α′ + 2m − n)(α′ + 2m − n + 1) c_{m,n}` of the
coefficients of `G₃`, when neither `α` nor `α′` is a positive integer. -/
theorem hornG3Coeff_recurrence_left {a a' : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (ha' : ∀ n : ℕ, a' ≠ n + 1) (m n : ℕ) :
    (m + 1 : ℂ) * (a + 2 * n - m - 1) * hornG3Coeff a a' (m + 1, n) =
      (a' + 2 * m - n) * (a' + 2 * m - n + 1) * hornG3Coeff a a' (m, n) := by
  have h₁ := pochZ_add_one_of_forall_ne ha (2 * (n : ℤ) - (m + 1))
  have h₂ := pochZ_add_one_of_forall_ne ha' (2 * (m : ℤ) - n)
  have h₃ := pochZ_add_one_of_forall_ne ha' (2 * (m : ℤ) - n + 1)
  have hsub : 2 * (n : ℤ) - (m + 1) + 1 = 2 * n - m := by omega
  rw [hsub] at h₁
  have hadd : 2 * (m : ℤ) - n + 1 + 1 = 2 * (m + 1 : ℕ) - n := by omega
  rw [hadd, h₂] at h₃
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [hornG3Coeff_def, h₁, h₃, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The second-index recurrence for the coefficients of `G₃`, by symmetry. -/
theorem hornG3Coeff_recurrence_right {a a' : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (ha' : ∀ n : ℕ, a' ≠ n + 1) (m n : ℕ) :
    (n + 1 : ℂ) * (a' + 2 * m - n - 1) * hornG3Coeff a a' (m, n + 1) =
      (a + 2 * n - m) * (a + 2 * n - m + 1) * hornG3Coeff a a' (m, n) := by
  rw [hornG3Coeff_swap a a' m (n + 1), hornG3Coeff_swap a a' m n]
  exact hornG3Coeff_recurrence_left ha' ha n m

end Complex
