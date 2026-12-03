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
specializes the scalar estimate
`TauCeti.Real.sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient`
using the effective inverse-level gap for nonprincipal quadratic Dirichlet characters.

For the depleted main term in relative prime-counting estimates, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339, after (29).
-/

public section

open Real

namespace Chebyshev

/-- With an actual quadratic real zero `β ≥ 1/2`, the square-root prime-counting error is
bounded by an absolute constant times `exp (-√(log x))` times the depleted logarithmic-integral
main term, for every residue class, once `q^8 ≤ x`. -/
theorem exists_sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient :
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
  apply
    TauCeti.Real.sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient
      hd (NeZero.pos q) hqx
  · calc
      2 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
      _ = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
      _ ≤ x ^ β := rpow_le_rpow_of_exponent_le (by linarith) hβ
  · simpa only [div_div] using χ.div_level_le_one_sub_of_LFunction_eq_zero hquad hχ hzero
  · exact (Complex.re_le_norm _).trans (χ.norm_le_one b)

end Chebyshev
