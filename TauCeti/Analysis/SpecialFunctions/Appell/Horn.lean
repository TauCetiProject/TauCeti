/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Horn's series `G₂` and `G₃`

Horn's double hypergeometric series (DLMF 16.14.5–16.14.6; Aomoto–Kita, §3.1.9)

```text
G₂(α, α′; β, β′; x, y) = ∑_{m,n} (α)ₘ (α′)ₙ (β)ₙ₋ₘ (β′)ₘ₋ₙ xᵐ yⁿ / (m! n!),
G₃(α, α′; x, y)        = ∑_{m,n} (α)₂ₙ₋ₘ (α′)₂ₘ₋ₙ xᵐ yⁿ / (m! n!)
```

involve the Pochhammer symbol at an integer index, `(a)ₖ = Γ(a + k) / Γ(a)` (`Complex.pochZ`),
which for `k = −j < 0` is `(−1)ʲ / (1 − a)ⱼ`. The series are Horn's functions for nonintegral
`β, β′`, resp. `α, α′`. We show that the series `G₂` converges absolutely on the bidisc
`max(‖x‖, ‖y‖) < 1`, and the series `G₃` on `‖x‖ + ‖y‖ < 1/4`, for all parameters (at integral
ones only through the value `Γ(a + k) / Γ(a)`, which vanishes at the poles of `Γ`); both sums
are analytic there.

The proofs rest on the growth of the Pochhammer symbol, from Euler's limit formula: for every
`σ > 1`, `‖(a)ⱼ‖ ≤ C σʲ j!` and, if `a` is not a nonpositive integer, `j! ≤ C σʲ ‖(a)ⱼ‖`. For `G₂`
this bounds `(β)ₖ (β′)₋ₖ` by `C σ^(2|k|)`; for `G₃` it bounds `(α)₂ₙ₋ₘ (α′)₂ₘ₋ₙ` by
`C (4σ³)^(m+n) (m + n)!`, so that `G₃` is dominated by `∑ (m+n choose m) (4σ³‖x‖)ᵐ (4σ³‖y‖)ⁿ`.
Analyticity then follows from `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`.

Adapted from `lean-DLMF` (https://github.com/bjbraams/lean-DLMF),
`DLMF/GeneralizedHypergeometric/Appell/SeriesAndDifferentialEquations.lean`.

## Main definitions

* `Complex.pochZ`: the Pochhammer symbol `Γ(a + k) / Γ(a)` at an integer index `k`.
* `Complex.appellBidisc`, `Complex.hornG3Domain`: the domains `max(‖x‖, ‖y‖) < 1` and
  `‖x‖ + ‖y‖ < 1/4`.
* `Complex.hornG2`, `Complex.hornG3`: Horn's series.

## Main results

* `Complex.exists_norm_ascPochhammer_eval_le`,
  `Complex.exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval`: subexponential bounds for
  `(a)ⱼ / j!` and its inverse.
* `Complex.summable_hornG2`, `Complex.summable_hornG3`: absolute convergence.
* `Complex.analyticOnNhd_hornG2`, `Complex.analyticOnNhd_hornG3`: analyticity.
-/

public section

noncomputable section

open Filter Topology Asymptotics
open scoped Nat

/-- A single term of the binomial expansion: `(m+n choose m) uᵐ vⁿ ≤ (u + v)^(m+n)` for
`u, v ≥ 0`. -/
theorem choose_mul_pow_mul_pow_le_add_pow {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) (m n : ℕ) :
    ((m + n).choose m : R) * u ^ m * v ^ n ≤ (u + v) ^ (m + n) := by
  rw [add_pow]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun k => u ^ k * v ^ (m + n - k) * ((m + n).choose k : R))
    (fun k _ => by positivity) (Finset.mem_range.2 (by omega : m < m + n + 1)))
  rw [Nat.add_sub_cancel_left]
  ring

namespace Complex

/-! ### Growth of the Pochhammer symbol -/

/-- If `uₙ / n^w` converges, then `‖uₙ‖ ≤ C σⁿ` for every `σ > 1`. -/
theorem exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow {u : ℕ → ℂ} {w L : ℂ}
    (h : Tendsto (fun n : ℕ => u n / (n : ℂ) ^ w) atTop (𝓝 L)) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, ∀ n, ‖u n‖ ≤ C * σ ^ n := by
  have h₁ : u =O[atTop] fun n : ℕ => (n : ℂ) ^ w := by
    refine ((h.isBigO_one ℂ).mul (isBigO_refl (fun n : ℕ => (n : ℂ) ^ w) atTop)).congr' ?_
      (Eventually.of_forall fun n => one_mul _)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [div_mul_cancel₀ _ (cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 hn)))]
  have h₂ : (fun n : ℕ => (n : ℂ) ^ w) =O[atTop] fun n : ℕ => σ ^ n := by
    have h₃ := ((isLittleO_rpow_exp_pos_mul_atTop w.re (Real.log_pos hσ)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
    refine isBigO_norm_left.1 (h₃.congr' ?_ (Eventually.of_forall fun n => ?_))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp [norm_natCast_cpow_of_pos hn]
    · simp only [Function.comp_apply]
      rw [← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
  obtain ⟨C, hC⟩ := (isBigO_cofinite_iff (f'' := u) (g'' := fun n : ℕ => σ ^ n) fun n hn =>
    absurd hn (pow_ne_zero n (by linarith))).1 (by rw [Nat.cofinite_eq_atTop]; exact h₁.trans h₂)
  exact ⟨C, fun n => by simpa [abs_of_pos (zero_lt_one.trans hσ)] using hC n⟩

/-- For every `σ > 1`, `‖(s)ₙ‖ ≤ C σⁿ n!`. -/
theorem exists_norm_ascPochhammer_eval_le (s : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval s‖ ≤ C * σ ^ n * n ! := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow
    (u := fun n => (ascPochhammer ℂ n).eval s / n !) (w := s - 1)
    ((tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial s).congr fun n => by
      rw [div_div, mul_comm (n ! : ℂ)]) hσ
  have hC' : ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval s‖ ≤ C * σ ^ n * n ! := fun n => by
    have := hC n
    rwa [norm_div, norm_natCast, div_le_iff₀ (by positivity)] at this
  exact ⟨C, zero_le_one.trans (by simpa using hC' 0), hC'⟩

/-- For every `σ > 1`, `n! ≤ C σⁿ ‖(s)ₙ‖`, if `s` is not a nonpositive integer. -/
theorem exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, (n ! : ℝ) ≤ C * σ ^ n * ‖(ascPochhammer ℂ n).eval s‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow
    (u := fun n => (n ! : ℂ) / (ascPochhammer ℂ n).eval s) (w := 1 - s)
    ((tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval s).congr fun n => by
      rw [show (1 : ℂ) - s = -(s - 1) by ring, cpow_neg, div_inv_eq_mul]; ring) hσ
  have hC' : ∀ n : ℕ, (n ! : ℝ) ≤ C * σ ^ n * ‖(ascPochhammer ℂ n).eval s‖ := fun n => by
    have hne : (ascPochhammer ℂ n).eval s ≠ 0 := fun h0 => by
      obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n s).1 h0
      exact hs k (by rw [hk, neg_neg])
    have := hC n
    rwa [norm_div, norm_natCast, div_le_iff₀ (norm_pos_iff.2 hne)] at this
  exact ⟨C, zero_le_one.trans (by simpa using hC' 0), hC'⟩

/-! ### The Pochhammer symbol at an integer index -/

/-- The Pochhammer symbol `(a)ₖ = Γ(a + k) / Γ(a)` at an integer index `k`, used where `a ∉ ℤ`. -/
@[expose] def pochZ (a : ℂ) (k : ℤ) : ℂ := Gamma (a + k) / Gamma a

theorem pochZ_def (a : ℂ) (k : ℤ) : pochZ a k = Gamma (a + k) / Gamma a := rfl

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
    rw [pochZ_def, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, hG, hr]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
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
    rw [pochZ_def, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, hm, Gamma_neg_nat_eq_zero,
      h0, zero_div, div_zero]

/-- For every `σ > 1`, `‖(a)₋ₙ‖ n! ≤ C σⁿ`. -/
theorem exists_norm_pochZ_neg_natCast_mul_factorial_le (a : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖pochZ a (-n)‖ * n ! ≤ C * σ ^ n := by
  by_cases ha : ∀ m : ℕ, a ≠ -m
  swap
  · -- at a pole of `Γ`, `pochZ a` is the junk value `0`
    push Not at ha
    obtain ⟨m, rfl⟩ := ha
    exact ⟨0, le_rfl, fun n => by simp [pochZ_def, Gamma_neg_nat_eq_zero]⟩
  by_cases h1a : ∀ m : ℕ, 1 - a ≠ -m
  · obtain ⟨C, hC, h⟩ := exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval h1a hσ
    refine ⟨C, hC, fun n => ?_⟩
    have hne : (ascPochhammer ℂ n).eval (1 - a) ≠ 0 := fun h0 => by
      obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n (1 - a)).1 h0
      exact h1a k (by rw [hk, neg_neg])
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
      rw [pochZ_def, this, Gamma_neg_nat_eq_zero, zero_div, norm_zero, zero_mul]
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
    simpa [pochZ_def, Gamma_neg_nat_eq_zero] using (norm_nonneg _).trans ((h₁ n).trans hb)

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
private theorem norm_pochZ_mul_pochZ_le_of_le {a a' : ℂ} {C₁ C₂ σ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hσ : 1 ≤ σ)
    (h₁ : ∀ n : ℕ, ‖pochZ a n‖ ≤ C₁ * σ ^ n * n ! ∧ ‖pochZ a (-n)‖ * n ! ≤ C₁ * σ ^ n)
    (h₂ : ∀ n : ℕ, ‖pochZ a' n‖ ≤ C₂ * σ ^ n * n ! ∧ ‖pochZ a' (-n)‖ * n ! ≤ C₂ * σ ^ n)
    {m n : ℕ} (hm : m ≤ 2 * n) :
    ‖pochZ a (2 * (n : ℤ) - m) * pochZ a' (2 * (m : ℤ) - n)‖ ≤
      C₁ * C₂ * (4 * σ ^ 3) ^ (m + n) * (m + n)! := by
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
  · exact norm_pochZ_mul_pochZ_le_of_le hC₁ hC₂ hσ.le h₁ h₂ hm
  · have := norm_pochZ_mul_pochZ_le_of_le hC₂ hC₁ hσ.le h₂ h₁ (m := n) (n := m) (by omega)
    rwa [mul_comm (pochZ a' _), mul_comm C₂, add_comm n m] at this

/-! ### Domains -/

/-- `max(‖x‖, ‖y‖) < 1`, the bidisc on which Appell's `F₁`, `F₃` and Horn's `G₂` converge. -/
@[expose] def appellBidisc : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

theorem mem_appellBidisc {p : ℂ × ℂ} : p ∈ appellBidisc ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := Iff.rfl

theorem isOpen_appellBidisc : IsOpen appellBidisc :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- `‖x‖ + ‖y‖ < 1/4`, the domain of convergence of Horn's `G₃` in DLMF 16.14.6. -/
@[expose] def hornG3Domain : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ < 1 / 4}

theorem mem_hornG3Domain {p : ℂ × ℂ} : p ∈ hornG3Domain ↔ ‖p.1‖ + ‖p.2‖ < 1 / 4 := Iff.rfl

theorem isOpen_hornG3Domain : IsOpen hornG3Domain :=
  isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const

/-! ### Horn's `G₂` -/

/-- Horn's `G₂(α, α′; β, β′; x, y)` (DLMF 16.14.5), for `β, β′ ∉ ℤ`. -/
@[expose] def hornG2 (a a' b b' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
    pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 /
      (p.1 ! * p.2 ! : ℂ)

theorem hornG2_def (a a' b b' x y : ℂ) :
    hornG2 a a' b b' x y = ∑' p : ℕ × ℕ, (ascPochhammer ℂ p.1).eval a *
      (ascPochhammer ℂ p.2).eval a' * pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) *
        x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ) := rfl

/-- DLMF 16.14.5: `G₂` converges absolutely on the bidisc. -/
theorem summable_hornG2 {a a' b b' x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖(ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
      pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 /
        (p.1 ! * p.2 ! : ℂ)‖ := by
  rw [mem_appellBidisc] at h
  have hev : ∀ t : ℝ, t < 1 → ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ^ 3 * t < 1 := fun t ht =>
    nhdsWithin_le_nhds ((((continuous_pow 3).mul continuous_const).tendsto' 1 t
      (by simp)).eventually (gt_mem_nhds ht))
  obtain ⟨σ, ⟨hσx, hσy⟩, hσ⟩ := ((hev _ h.1).and (hev _ h.2)).and self_mem_nhdsWithin |>.exists
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le a' hσ
  obtain ⟨C, hC, hC'⟩ := exists_norm_pochZ_mul_pochZ_neg_le b b' hσ
  have hg : Summable fun p : ℕ × ℕ => (σ ^ 3 * ‖x‖) ^ p.1 * (σ ^ 3 * ‖y‖) ^ p.2 :=
    (summable_geometric_of_lt_one (by positivity) hσx).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) hσy) (fun _ => by positivity)
      fun _ => by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_)
    (hg.mul_left (A * B * C))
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
  rw [hornG2_def, tsum_eq_single (0, 0)]
  · simp [pochZ_def, Gamma_ne_zero hb, Gamma_ne_zero hb']
  · rintro ⟨m, n⟩ hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : n ≠ 0 := fun hn => hp (by rw [hn])
      simp [zero_pow hn]
    · simp [zero_pow hm.ne']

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
  have hc := analyticOnNhd_tsum_mul_pow_mul_pow
    (c := fun p : ℕ × ℕ => (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
      pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ))
    (r₁ := r) (r₂ := r) (hs.congr fun p => by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hr0]
      ring)
  have he : (fun p : ℂ × ℂ => hornG2 a a' b b' p.1 p.2) = fun q : ℂ × ℂ =>
      ∑' p : ℕ × ℕ, (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' *
        pochZ b ((p.2 : ℤ) - p.1) * pochZ b' ((p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ) *
          q.1 ^ p.1 * q.2 ^ p.2 := by
    funext q
    rw [hornG2_def]
    exact tsum_congr fun p => by ring
  rw [he]
  exact hc q ⟨by linarith, by linarith⟩

/-! ### Horn's `G₃` -/

/-- Horn's `G₃(α, α′; x, y)` (DLMF 16.14.6), for `α, α′ ∉ ℤ`. -/
@[expose] def hornG3 (a a' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) *
    x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ)

theorem hornG3_def (a a' x y : ℂ) :
    hornG3 a a' x y = ∑' p : ℕ × ℕ, pochZ a (2 * (p.2 : ℤ) - p.1) *
      pochZ a' (2 * (p.1 : ℤ) - p.2) * x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ) := rfl

/-- DLMF 16.14.6: `G₃` converges absolutely on `‖x‖ + ‖y‖ < 1/4`. -/
theorem summable_hornG3 {a a' x y : ℂ} (h : (x, y) ∈ hornG3Domain) :
    Summable fun p : ℕ × ℕ => ‖pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) *
      x ^ p.1 * y ^ p.2 / (p.1 ! * p.2 ! : ℂ)‖ := by
  rw [mem_hornG3Domain] at h
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), 4 * σ ^ 3 * (‖x‖ + ‖y‖) < 1 :=
    nhdsWithin_le_nhds ((((continuous_const.mul (continuous_pow 3)).mul
      continuous_const).tendsto' 1 (4 * 1 ^ 3 * (‖x‖ + ‖y‖)) rfl).eventually
        (gt_mem_nhds (by linarith)))
  obtain ⟨σ, hσt, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hC'⟩ := exists_norm_pochZ_mul_pochZ_le a a' hσ
  have hg : Summable fun p : ℕ × ℕ =>
      (4 * σ ^ 3 * (‖x‖ + ‖y‖)) ^ p.1 * (4 * σ ^ 3 * (‖x‖ + ‖y‖)) ^ p.2 :=
    (summable_geometric_of_lt_one (by positivity) hσt).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) hσt) (fun _ => by positivity)
      fun _ => by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_) (hg.mul_left C)
  have hf : ((m + n)! : ℝ) = (m + n).choose m * m ! * n ! := by
    rw [Nat.choose_symm_add]; exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m n).symm
  have hb := choose_mul_pow_mul_pow_le_add_pow (u := 4 * σ ^ 3 * ‖x‖) (v := 4 * σ ^ 3 * ‖y‖)
    (by positivity) (by positivity) m n
  calc _ = ‖pochZ a (2 * (n : ℤ) - m) * pochZ a' (2 * (m : ℤ) - n)‖ * ‖x‖ ^ m * ‖y‖ ^ n /
        (m ! * n !) := by
        simp only [norm_div, norm_mul, norm_pow, norm_natCast]
    _ ≤ C * (4 * σ ^ 3) ^ (m + n) * (m + n)! * ‖x‖ ^ m * ‖y‖ ^ n / (m ! * n !) := by
        gcongr
        exact hC' m n
    _ = C * ((m + n).choose m * (4 * σ ^ 3 * ‖x‖) ^ m * (4 * σ ^ 3 * ‖y‖) ^ n) := by
        rw [hf]; field_simp; ring
    _ ≤ C * ((4 * σ ^ 3 * ‖x‖ + 4 * σ ^ 3 * ‖y‖) ^ (m + n)) := by gcongr
    _ = _ := by ring

/-- At the origin, `G₃ = 1`. -/
theorem hornG3_zero_zero {a a' : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (ha' : ∀ m : ℕ, a' ≠ -m) :
    hornG3 a a' 0 0 = 1 := by
  rw [hornG3_def, tsum_eq_single (0, 0)]
  · simp [pochZ_def, Gamma_ne_zero ha, Gamma_ne_zero ha']
  · rintro ⟨m, n⟩ hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : n ≠ 0 := fun hn => hp (by rw [hn])
      simp [zero_pow hn]
    · simp [zero_pow hm.ne']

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
  have hc := analyticOnNhd_tsum_mul_pow_mul_pow
    (c := fun p : ℕ × ℕ => pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) /
      (p.1 ! * p.2 ! : ℂ)) (r₁ := ‖q.1‖ + d) (r₂ := ‖q.2‖ + d)
    (hs.congr fun p => by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hr₁,
        Complex.norm_of_nonneg hr₂]
      ring)
  have he : (fun p : ℂ × ℂ => hornG3 a a' p.1 p.2) = fun q : ℂ × ℂ =>
      ∑' p : ℕ × ℕ, pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) /
        (p.1 ! * p.2 ! : ℂ) * q.1 ^ p.1 * q.2 ^ p.2 := by
    funext q
    rw [hornG3_def]
    exact tsum_congr fun p => by ring
  rw [he]
  exact hc q ⟨by linarith, by linarith⟩

end Complex
