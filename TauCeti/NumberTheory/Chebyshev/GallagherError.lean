/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero

/-!
# Absorbing the square-root error in relative prime counts

Partial summation above `√x` leaves an absolute error of order `√x`, from the lower endpoint
and the removal of higher prime powers. In the polynomial range `q^8 ≤ x` this error is small
relative to the logarithmic-integral main term, even with an exceptional real zero. The bound
uses the effective inverse-level gap for nonprincipal quadratic Dirichlet characters.

For the depleted main term in relative prime-counting estimates, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339, after (29).
-/

public section

open Real

namespace Chebyshev

/-- A square-root error is bounded by a constant times `exp (-√(log x))` times the
prime-counting main term, uniformly when `q^8 ≤ x` and the exceptional zero has a gap at least
`d / q`. The coefficient `a = 0` gives the estimate without an exceptional term. -/
theorem sqrt_le_exp_neg_sqrt_log_mul_exceptional_main_term {d : ℝ} (hd : 0 < d)
    {q : ℕ} (hq : 0 < q) {x β a : ℝ} (hqx : (q : ℝ) ^ 8 ≤ x)
    (hβx : 2 ≤ x ^ β) (hgap : d / q ≤ 1 - β) (ha : a ≤ 1) :
    √x ≤ (16 * exp 2 / (min 1 d * log 2)) * exp (-√(log x)) *
      ((TauCeti.Real.logIntegral x - a * TauCeti.Real.logIntegral (x ^ β)) / q.totient) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by positivity
  have hδ := (div_pos hd hq₀).le.trans hgap
  have hβ₁ : β ≤ 1 := by linarith
  have hx₂ : 2 ≤ x := hβx.trans (by
    simpa using rpow_le_rpow_of_exponent_le ((one_le_pow₀ hq₁).trans hqx) hβ₁)
  have hx₁ := one_lt_two.trans_le hx₂
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  have hd₀ : 0 < min 1 d := lt_min one_pos hd
  have h₂ : 0 < log 2 := log_pos one_lt_two
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hclipped : min 1 d * log 2 / q ≤ min 1 ((1 - β) * log x) := by
    refine le_min ((div_le_one hq₀).mpr ?_) ?_
    · exact (mul_le_of_le_one_right hd₀.le (by linarith [log_le_sub_one_of_pos two_pos])).trans
        ((min_le_left 1 d).trans hq₁)
    · rw [mul_div_right_comm]
      exact mul_le_mul ((by gcongr; exact min_le_right 1 d : min 1 d / q ≤ d / q).trans hgap)
        (log_le_log two_pos hx₂) h₂.le hδ
  have hmain := TauCeti.Real.mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hx₁ hβ₁ hβx ha
  have hscale : (q : ℝ) ^ 2 ≤ x ^ (1 / 4 : ℝ) := by
    have h := rpow_le_rpow (by positivity) hqx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← rpow_natCast (q : ℝ) 8, ← rpow_mul (by positivity)] at h
    norm_num [Real.rpow_ofNat] at h ⊢
    exact h
  have hexp : exp (√(log x)) ≤ exp 2 * x ^ (1 / 8 : ℝ) := by
    rw [rpow_def_of_pos hx₀, ← exp_add, exp_le_exp]
    nlinarith [sq_sqrt hl.le, sq_nonneg (√(log x) - 4)]
  have hlog := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1 / 8)
  have hbudget : (q : ℝ) * q.totient * log x * exp (√(log x)) ≤ 8 * exp 2 * √x := calc
    _ ≤ x ^ (1 / 4 : ℝ) * (x ^ (1 / 8 : ℝ) / (1 / 8)) * (exp 2 * x ^ (1 / 8 : ℝ)) := by
      gcongr
      exact (by gcongr; exact Nat.cast_le.mpr (Nat.totient_le q) :
        (q : ℝ) * q.totient ≤ (q : ℝ) * q).trans (by simpa only [pow_two] using hscale)
    _ = _ := by
      rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 4 + 1 / 8 + 1 / 8 by norm_num,
        rpow_add hx₀, rpow_add hx₀]
      ring
  have hscaled : √x * ((q : ℝ) * q.totient * log x * exp (√(log x))) ≤ 8 * exp 2 * x := calc
    _ ≤ √x * (8 * exp 2 * √x) := mul_le_mul_of_nonneg_left hbudget (sqrt_nonneg x)
    _ = 8 * exp 2 * (√x * √x) := by ac_rfl
    _ = _ := by rw [mul_self_sqrt hx₀.le]
  calc
    √x ≤ (16 * exp 2 / (min 1 d * log 2)) * exp (-√(log x)) *
        ((x * ((min 1 d * log 2 / q) / 2) / log x) / q.totient) := by
      rw [exp_neg]
      field_simp [hd₀.ne', h₂.ne', hq₀.ne', hφ.ne', hl.ne', (exp_pos _).ne']
      nlinarith only [hscaled]
    _ ≤ _ := by gcongr; exact (by gcongr : _ ≤ _).trans hmain

/-- With an actual quadratic real zero in `[1/2, 1)`, the square-root prime-counting error
is exponentially small relative to the depleted logarithmic-integral main term with an
absolute constant, for every residue class. -/
theorem exists_sqrt_le_exp_neg_sqrt_log_mul_exceptional_main_term :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
      ∀ {β : ℝ}, χ.LFunction β = 0 → 1 / 2 ≤ β → ∀ (b : ZMod q) {x : ℝ}, (q : ℝ) ^ 8 ≤ x →
      √x ≤ C * exp (-√(log x)) *
        ((TauCeti.Real.logIntegral x - (χ b).re * TauCeti.Real.logIntegral (x ^ β)) /
          q.totient) := by
  have hd : 0 < log goldenRatio / 512 := div_pos (log_pos one_lt_goldenRatio) (by norm_num)
  refine ⟨16 * exp 2 / (min 1 (log goldenRatio / 512) * log 2), by positivity,
    fun {q} [_] χ hquad hχ {β} hzero hβ b {x} hqx ↦ ?_⟩
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  have hpow : (3 : ℝ) ^ 8 ≤ (q : ℝ) ^ 8 := by gcongr
  have hx : 4 ≤ x := (by norm_num : (4 : ℝ) ≤ 3 ^ 8).trans (hpow.trans hqx)
  apply sqrt_le_exp_neg_sqrt_log_mul_exceptional_main_term hd (NeZero.pos q) hqx
  · calc
      2 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
      _ = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
      _ ≤ x ^ β := rpow_le_rpow_of_exponent_le (by linarith) hβ
  · simpa only [div_div] using χ.div_level_le_one_sub_of_LFunction_eq_zero hquad hχ hzero
  · exact (Complex.re_le_norm _).trans (χ.norm_le_one b)

end Chebyshev
