/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
public import TauCeti.Analysis.Polynomial.BestApproximation
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# Rivlin's lower bound for best approximation by one Chebyshev coefficient

For `f` continuous on `[-1, 1]`, the error `Eₙ(f)` of best uniform approximation by polynomials
of degree at most `n` is bounded below by the next Chebyshev coefficient:
`(π/4) |a_{n+1}(f)| ≤ Eₙ(f)` (`TauCeti.pi_div_four_mul_abs_chebyshevCoeff_le_bestApproxError`).

The coefficient `a_{n+1}` vanishes on polynomials of degree at most `n`
(`TauCeti.chebyshevCoeff_eval_eq_zero_of_degree_le`), so `a_{n+1}(f) = a_{n+1}(f - p)` for every
such `p`, and `|a_{n+1}(g)| ≤ (2/π) ‖g‖ ∫₀^π |cos((n+1)θ)| dθ = (4/π) ‖g‖`, since
`∫₀^π |cos(kθ)| dθ = 2` for `k ≠ 0` (`TauCeti.integral_abs_cos_natCast_mul`).

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, §3.4, Theorem 3.6, (3.35).
-/

public section

open Polynomial Real MeasureTheory Set

namespace TauCeti

/-- **Rivlin's coefficient bound**: for `f` continuous on `[-1, 1]`,
`(π/4) |a_{n+1}(f)| ≤ Eₙ(f)`. -/
theorem pi_div_four_mul_abs_chebyshevCoeff_le_bestApproxError {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (n : ℕ) :
    π / 4 * |chebyshevCoeff f (n + 1)| ≤
      bestApproxError (-1) 1 n ⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
  set F : C(Icc (-1 : ℝ) 1, ℝ) := ⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩
  refine le_bestApproxError_iff.2 fun p hp ↦ ?_
  set M := ‖F - p.toContinuousMapOn (Icc (-1) 1)‖
  have hM (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |f x - p.eval x| ≤ M := by
    simpa [F] using ContinuousMap.norm_coe_le_norm (F - p.toContinuousMapOn (Icc (-1) 1)) ⟨x, hx⟩
  have hcos (θ : ℝ) : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos θ, cos_le_one θ⟩
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
      IntervalIntegrable (fun θ ↦ cos ((n + 1 : ℕ) * θ) • g (cos θ)) volume 0 π :=
    ((by fun_prop : Continuous fun θ ↦ cos ((n + 1 : ℕ) * θ)).continuousOn.smul
      (hg.comp continuous_cos.continuousOn fun θ _ ↦ hcos θ)).intervalIntegrable
  -- the coefficient `a_{n+1}` does not see `p`
  have hcoef : chebyshevCoeff f (n + 1) = chebyshevCoeff (f - fun x ↦ p.eval x) (n + 1) := by
    rw [chebyshevCoeff_sub _ (hint hf) (hint p.continuous.continuousOn),
      chebyshevCoeff_eval_eq_zero_of_degree_le (degree_le_of_natDegree_le hp), sub_zero]
  -- `|a_{n+1}(f - p)| ≤ (2/π) M ∫₀^π |cos((n+1)θ)| dθ = (4/π) M`
  have hI := intervalIntegral.norm_integral_le_of_norm_le pi_pos.le (μ := volume)
    (f := fun θ ↦ cos ((n + 1 : ℕ) * θ) • (f - fun x ↦ p.eval x) (cos θ))
    (g := fun θ ↦ |cos ((n + 1 : ℕ) * θ)| * M) (ae_of_all _ fun θ _ ↦ by
      rw [norm_smul, norm_eq_abs, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _ (hcos θ)) (abs_nonneg _))
    ((by fun_prop : Continuous fun θ ↦ |cos ((n + 1 : ℕ) * θ)| * M).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, integral_abs_cos_natCast_mul (Nat.succ_ne_zero n),
    norm_eq_abs] at hI
  rw [hcoef, chebyshevCoeff_of_ne_zero _ (Nat.succ_ne_zero n), smul_eq_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  calc π / 4 * (2 / π * _) ≤ π / 4 * (2 / π * (2 * M)) := by gcongr
    _ = M := by field_simp; ring

end TauCeti
