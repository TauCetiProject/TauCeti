/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
public import TauCeti.Analysis.Polynomial.BestApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Rivlin's lower bound for best approximation by one Chebyshev coefficient

For `f` continuous on `[-1, 1]`, the error `Eₙ(f)` of best uniform approximation by polynomials
of degree at most `n` is bounded below by the next Chebyshev coefficient:
`(π/4) |a_{n+1}(f)| ≤ Eₙ(f)` (`TauCeti.pi_div_four_mul_abs_chebyshevCoeff_le_bestApproxError`).

The coefficient `a_{n+1}` vanishes on polynomials of degree at most `n`
(`TauCeti.chebyshevCoeff_eval_eq_zero_of_degree_le`), so `a_{n+1}(f) = a_{n+1}(f - p)` for every
such `p`, and `|a_{n+1}(g)| ≤ (2/π) ‖g‖ ∫₀^π |cos((n+1)θ)| dθ = (4/π) ‖g‖`, since
`∫₀^π |cos(kθ)| dθ = 2` for `k ≠ 0` (`Real.integral_abs_cos_natCast_mul`).

## References

* T. J. Rivlin, *An Introduction to the Approximation of Functions*, Dover, 1981,
  Theorem 3.6, (3.35).
-/

public section

open Polynomial Real MeasureTheory Set

namespace Real

/-- `∫₀^π |cos θ| dθ = 2`. -/
theorem integral_abs_cos : ∫ θ in (0 : ℝ)..π, |cos θ| = 2 := by
  have h₁ : ∫ θ in (0 : ℝ)..π / 2, |cos θ| = ∫ θ in (0 : ℝ)..π / 2, cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
  have h₂ : ∫ θ in π / 2..π, |cos θ| = ∫ θ in π / 2..π, -cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [pi_pos])] at hθ
      exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, pi_pos]))
  have hc : Continuous fun θ ↦ |cos θ| := continuous_abs.comp continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
    (hc.intervalIntegrable (π / 2) π), h₁, h₂, intervalIntegral.integral_neg, integral_cos,
    integral_cos]
  norm_num

/-- `∫₀^π |cos(kθ)| dθ = 2` for every natural number `k ≠ 0`, by periodicity of `|cos|`. -/
theorem integral_abs_cos_natCast_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..π, |cos (k * θ)| = 2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hper : Function.Periodic (fun θ ↦ |cos θ|) π := fun θ ↦ by simp [cos_add_pi]
  have hc : Continuous fun θ ↦ |cos θ| := continuous_abs.comp continuous_cos
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ |cos θ|) hk', mul_zero]
  have := hper.intervalIntegral_add_zsmul_eq (k : ℤ) 0 fun _ _ ↦ hc.intervalIntegrable _ _
  simp only [zero_add, natCast_zsmul, nsmul_eq_mul] at this
  rw [this, integral_abs_cos, smul_eq_mul]
  field_simp

end Real

namespace TauCeti

/-- The Chebyshev coefficient `a_{n+1}` of a polynomial of degree at most `n` vanishes. -/
theorem chebyshevCoeff_eval_eq_zero_of_degree_le {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n) :
    chebyshevCoeff (fun x ↦ p.eval x) (n + 1) = 0 := by
  -- the projections of degree `n` and `n + 1` both reproduce `p`; compare them at `1`
  have hle : p.degree ≤ (n + 1 : ℕ) := hp.trans (by exact_mod_cast Nat.le_succ n)
  have h := congrFun (chebyshevProj_eval_of_degree_le (n + 1) hle) 1
  rw [chebyshevProj_succ, chebyshevProj_eval_of_degree_le n hp, Chebyshev.T_eval_one,
    one_smul, add_eq_left] at h
  exact h

/-- **Rivlin's coefficient bound**: for `f` continuous on `[-1, 1]`,
`(π/4) |a_{n+1}(f)| ≤ Eₙ(f)`. -/
theorem pi_div_four_mul_abs_chebyshevCoeff_le_bestApproxError {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (n : ℕ) :
    π / 4 * |chebyshevCoeff f (n + 1)| ≤
      bestApproxError (-1) 1 n ⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
  refine le_bestApproxError_iff.2 fun p hp ↦ ?_
  set M := ‖(⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ : C(Icc (-1 : ℝ) 1, ℝ)) -
    p.toContinuousMapOn (Icc (-1) 1)‖
  have hM (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |f x - p.eval x| ≤ M := by
    have := ContinuousMap.norm_coe_le_norm ((⟨(Icc (-1 : ℝ) 1).domRestrict f,
      hf.domRestrict⟩ : C(Icc (-1 : ℝ) 1, ℝ)) - p.toContinuousMapOn (Icc (-1) 1)) ⟨x, hx⟩
    simpa using this
  have hcos (θ : ℝ) : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos θ, cos_le_one θ⟩
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
      IntervalIntegrable (fun θ ↦ cos ((n + 1 : ℕ) * θ) • g (cos θ)) volume 0 π :=
    ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.smul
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
    ((continuous_abs.comp (continuous_cos.comp (continuous_const.mul
      continuous_id))).intervalIntegrable _ _ |>.mul_const M)
  rw [intervalIntegral.integral_mul_const, integral_abs_cos_natCast_mul (Nat.succ_ne_zero n),
    norm_eq_abs] at hI
  rw [hcoef, chebyshevCoeff_of_ne_zero _ (Nat.succ_ne_zero n), smul_eq_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  calc π / 4 * (2 / π * _) ≤ π / 4 * (2 / π * (2 * M)) := by gcongr
    _ = M := by field_simp; ring

end TauCeti
