/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.CosPow
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# A cosine integral for the regularized Gauss hypergeometric function

`Complex.integral_one_add_mul_cos_cpow` expresses the normalized integral
`π⁻¹ ∫₀^π (1 + r cos φ)^ν dφ` as `𝐅(-ν/2, (1 - ν)/2; 1; r²)`. We integrate the binomial
series termwise for `‖r‖ < 1` and extend to the doubly cut plane by the identity theorem.

The series argument follows B. Braams, `lean-DLMF`, file `DLMF/Legendre/Laplace.lean`.
-/

public section

open Set MeasureTheory
open scoped Real

namespace Complex

/-- After division by `π`, the integrated term at index `2m` has coefficient
`C(ν, 2m) C(2m, m) / 4ᵐ = (-ν/2)ₘ ((1 - ν)/2)ₘ / m!²`. -/
private theorem choose_two_mul_mul_centralBinom (ν : ℂ) (m : ℕ) :
    Ring.choose ν (2 * m) * (m.centralBinom / 4 ^ m) =
      (regularizedGaussHGFunSeries (-ν / 2) ((1 - ν) / 2) 1).coeff m := by
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hc : (m.centralBinom : ℂ) * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast (mul_assoc _ _ _).symm.trans h
  have hp := TauCeti.ascPochhammer_eval_two_mul (-ν / 2) m
  rw [show 2 * (-ν / 2) = -ν by ring, show -ν / 2 + 1 / 2 = (1 - ν) / 2 by ring,
    ← TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow, (even_two_mul m).neg_one_pow, mul_one,
    ← hc] at hp
  rw [coeff_regularizedGaussHGFunSeries, add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  field_simp
  rw [← neg_div]
  linear_combination hp

/-- `∫₀^π (1 + r cos φ)^ν dφ` for `‖r‖ < 1`, by termwise integration of the binomial series. -/
private theorem integral_one_add_mul_cos_cpow_of_norm_lt_one (ν : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν =
      π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2) := by
  have hle (φ : ℝ) : ‖r * Real.cos φ‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg r) (Real.abs_cos_le_one φ)
  have hint := IntervalIntegrable.hasSum_integral_pow_mul (a := 0) (b := π)
    (g := fun _ => 1) intervalIntegrable_const Real.continuous_cos.continuousOn
    (c := fun n => Ring.choose ν n * r ^ n) id (f := fun φ => (1 + r * Real.cos φ) ^ ν)
    (fun φ _ => (hasSum_ringChoose_mul_pow ν ((hle φ).trans_lt hr)).congr_fun fun n => by
      rw [id_eq, mul_pow, mul_assoc])
  simp only [id_eq, mul_one, one_mul, ← ofReal_pow, intervalIntegral.integral_ofReal] at hint
  -- the odd powers of the cosine integrate to zero
  have hodd : ∀ n ∉ range (2 * · : ℕ → ℕ),
      Ring.choose ν n * r ^ n * ((∫ φ in (0 : ℝ)..π, Real.cos φ ^ n : ℝ) : ℂ) = 0 :=
    fun n hn => by
      obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
      · exact absurd ⟨m, rfl⟩ hn
      · rw [TauCeti.integral_cos_pow_odd, ofReal_zero, mul_zero]
  have heven := ((mul_right_injective₀ two_ne_zero).hasSum_iff hodd).2 hint
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr two_ne_zero
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hr2]
  refine heven.unique (((hasSum_regularizedGaussHGFun _ _ _ hr2).mul_left (π : ℂ)).congr_fun
    fun m => ?_)
  rw [Function.comp_apply, TauCeti.integral_cos_pow_even,
    ← choose_two_mul_mul_centralBinom ν m, pow_mul]
  push_cast
  ring

/-- **The integral of a power of `1 + r cos φ`**: for `r` in the doubly cut plane
`ℂ \ ((-∞, -1] ∪ [1, ∞))`, that is `1 - r² ∈ slitPlane`, and every complex `ν`,
`∫₀^π (1 + r cos φ)^ν dφ = π 𝐅(-ν/2, (1 - ν)/2; 1; r²)`. -/
theorem integral_one_add_mul_cos_cpow (ν : ℂ) {r : ℂ} (hr : 1 - r ^ 2 ∈ slitPlane) :
    ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν =
      π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2) := by
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun r : ℂ => ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν)
    (g := fun r : ℂ => π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2))
    (DifferentiableOn.analyticOnNhd (fun s hs => ?_) (isOpen_setOf_one_sub_pow_mem_slitPlane 2))
    (fun s hs => ?_)
    (fun s hs => integral_one_add_mul_cos_cpow_of_norm_lt_one ν (mem_ball_zero_iff.1 hs)) hr
  · have h := TauCeti.hasDerivAt_intervalIntegral_smul_of_analyticAt (p := s) (x₀ := 0) (x₁ := π)
      (f := fun q : ℂ × ℂ => (1 + q.1 * cos q.2) ^ ν) (g := fun _ => 1) (fun φ _ => ?_)
      intervalIntegrable_const
    · simpa only [one_smul, ← ofReal_cos] using h.differentiableAt.differentiableWithinAt
    · refine AnalyticAt.cpow ?_ analyticAt_const ?_
      · exact analyticAt_const.add (analyticAt_fst.mul
          (analyticAt_cos.comp_of_eq analyticAt_snd rfl))
      · simpa only [← ofReal_cos] using one_add_mul_ofReal_mem_slitPlane hs (Real.abs_cos_le_one φ)
  · exact analyticAt_const.mul ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hs).comp_of_eq
      (by fun_prop) rfl)

end Complex
