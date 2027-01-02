/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.Laurent.SquareRootSingularity
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.SlitPlane.Disc
import TauCeti.Analysis.Complex.Sqrt.Deriv
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.EqOne
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Jacobi.GeneratingFunction

/-!
# Darboux's asymptotic formula for the Jacobi polynomials inside `(-1, 1)`

For `0 < θ < π` and all complex `α`, `β`, as `n → ∞`,

  `√n Pₙ^{(α,β)}(cos θ) = k(θ) cos(N θ + γ) + o(1)`,

with `N = n + (α + β + 1) / 2`, `γ = -(α + 1/2) π / 2` and
`k(θ) = π^{-1/2} sin(θ/2)^{-α-1/2} cos(θ/2)^{-β-1/2}`. If `n^{-1/2} π^{-1/2}` is replaced by the
coefficient `(1/2)ₙ / n!` of `zⁿ` in `(1 - z)^{-1/2}`, the error in `Pₙ^{(α,β)}(cos θ)` is `o(1/n)`.

## Main results

* `Polynomial.tendsto_natCast_mul_eval_jacobi_cos_sub_multichoose`: the form with error `o(1/n)`,
  for complex `α`, `β`.
* `Polynomial.tendsto_sqrt_mul_eval_jacobi_cos_sub`: Darboux's formula for complex `α`, `β`.
* `Polynomial.tendsto_jacobi_cos_darboux`: Darboux's formula for real `α`, `β`.

## Proof

This is Darboux's method for the generating function
`2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`, `R² = 1 - 2 t cos θ + t² = (1 - t / w) (1 - t w)`,
`w = exp (θ i)`. It is analytic on the closed unit disc except at `w` and `w⁻¹`, since both factors
of `R²` have positive real part there. In the variable `u = √(1 - t / w)`, `t = w (1 - u²)`, it is
`u⁻¹` times a function analytic at `u = 0`, and likewise at `w⁻¹`, so that
`TauCeti.tendsto_mul_pow_smul_sub_sum_multichoose_smul` applies.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 4.3.1, p. 90.
* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/18.15.i>.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/JacobiDarbouxKernel.lean` and
`DLMF/OrthogonalPolynomials/JacobiDarbouxAsymptotic.lean`, which treat parameters with real part
greater than `-1`.
-/

public section

open Complex Filter Metric Set TauCeti
open scoped ComplexConjugate Real Topology

namespace Polynomial

/-- The generating function of the Jacobi polynomials, with the square root written as `√`. -/
private noncomputable def genFun (α β x t : ℂ) : ℂ :=
  2 ^ (α + β) * (sqrt (1 - 2 * x * t + t ^ 2))⁻¹ * (1 - t + sqrt (1 - 2 * x * t + t ^ 2)) ^ (-α) *
    (1 + t + sqrt (1 - 2 * x * t + t ^ 2)) ^ (-β)

/-- The function `H` with `genFun α β x t = H(√(1 - t / w)) / √(1 - t / w)` near `t = w`, where
`2 x = w + w⁻¹`. -/
private noncomputable def localFactor (α β w u : ℂ) : ℂ :=
  2 ^ (α + β) * (sqrt (1 - w ^ 2 * (1 - u ^ 2)))⁻¹ *
    (1 - w * (1 - u ^ 2) + u * sqrt (1 - w ^ 2 * (1 - u ^ 2))) ^ (-α) *
    (1 + w * (1 - u ^ 2) + u * sqrt (1 - w ^ 2 * (1 - u ^ 2))) ^ (-β)

section

variable {w x t : ℂ}

private theorem one_sub_mul_add_sq_eq (hw : w ≠ 0) (hx : 2 * x = w + w⁻¹) (t : ℂ) :
    1 - 2 * x * t + t ^ 2 = (1 - t / w) * (1 - t / w⁻¹) := by
  rw [hx]
  field_simp
  ring

private theorem analyticAt_genFun (α β : ℂ) (hw : ‖w‖ = 1) (hx : 2 * x = w + w⁻¹) (ht : ‖t‖ ≤ 1)
    (htw : t ≠ w) (htw' : t ≠ w⁻¹) : AnalyticAt ℂ (genFun α β x) t := by
  have h₁ := re_one_sub_div_pos (ht.trans_eq hw.symm) htw
  have h₂ := re_one_sub_div_pos (w := w⁻¹) (ht.trans_eq (by simp [hw])) htw'
  have hs : 1 - 2 * x * t + t ^ 2 ∈ slitPlane := by
    rw [one_sub_mul_add_sq_eq (norm_ne_zero_iff.1 (by simp [hw])) hx]
    exact mul_mem_slitPlane_of_re_pos h₁ h₂
  have hR := AnalyticAt.csqrt (f := fun t ↦ 1 - 2 * x * t + t ^ 2) (by fun_prop) hs
  have hre := (sqrt_re_pos_iff _).2 hs
  have htr := abs_le.1 ((abs_re_le_norm t).trans ht)
  have hA : 1 - t + sqrt (1 - 2 * x * t + t ^ 2) ∈ slitPlane := .inl (by
    simp only [add_re, sub_re, one_re]; linarith)
  have hB : 1 + t + sqrt (1 - 2 * x * t + t ^ 2) ∈ slitPlane := .inl (by
    simp only [add_re, one_re]; linarith)
  exact ((analyticAt_const.mul (hR.inv (ne_zero_of_re_pos hre))).mul
    (((analyticAt_const.sub analyticAt_id).add hR).cpow analyticAt_const hA)).mul
    (((analyticAt_const.add analyticAt_id).add hR).cpow analyticAt_const hB)

private theorem genFun_eq_localFactor (α β : ℂ) (hw : ‖w‖ = 1) (hx : 2 * x = w + w⁻¹)
    (ht : ‖t‖ < 1) :
    genFun α β x t = (sqrt (1 - t / w))⁻¹ * localFactor α β w (sqrt (1 - t / w)) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
  have h₁ := re_one_sub_div_pos (w := w) (ht.le.trans_eq hw.symm) fun h ↦ (h ▸ ht).ne hw
  have h₂ := re_one_sub_div_pos (w := w⁻¹) (z := t) (ht.le.trans_eq (by simp [hw]))
    fun h ↦ (h ▸ ht).ne (by simp [hw])
  have e₁ : w * (1 - sqrt (1 - t / w) ^ 2) = t := by
    rw [sq_sqrt]
    field_simp
    ring
  have e₂ : 1 - w ^ 2 * (1 - sqrt (1 - t / w) ^ 2) = 1 - t / w⁻¹ := by
    rw [sq w, mul_assoc, e₁, div_inv_eq_mul, mul_comm]
  rw [genFun, localFactor, e₂, e₁, one_sub_mul_add_sq_eq hw0 hx, sqrt_mul_of_re_pos h₁ h₂, mul_inv]
  ring

private theorem mem_slitPlane_of_sq_ne_one (hw : ‖w‖ = 1) (hw2 : w ^ 2 ≠ 1) :
    1 - w ∈ slitPlane ∧ 1 + w ∈ slitPlane ∧ 1 - w ^ 2 ∈ slitPlane := by
  refine ⟨.inl (re_one_sub_pos hw.le ?_), ?_, .inl (re_one_sub_pos (by simp [hw]) hw2)⟩
  · rintro rfl
    simp at hw2
  · rw [← sub_neg_eq_add]
    refine .inl (re_one_sub_pos (by simp [hw]) fun h ↦ hw2 ?_)
    rw [← neg_sq, h, one_pow]

private theorem analyticAt_localFactor (α β : ℂ) (hw : ‖w‖ = 1) (hw2 : w ^ 2 ≠ 1) :
    AnalyticAt ℂ (localFactor α β w) 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_slitPlane_of_sq_ne_one hw hw2
  have hq := AnalyticAt.csqrt (f := fun u ↦ 1 - w ^ 2 * (1 - u ^ 2)) (x := 0) (by fun_prop)
    (by simpa using h₃)
  refine ((analyticAt_const.mul (hq.inv ?_)).mul (.cpow ?_ analyticAt_const ?_)).mul
    (.cpow ?_ analyticAt_const ?_)
  · simpa using slitPlane_ne_zero h₃
  · exact AnalyticAt.add (by fun_prop) (analyticAt_id.mul hq)
  · simpa using h₁
  · exact AnalyticAt.add (by fun_prop) (analyticAt_id.mul hq)
  · simpa using h₂

private theorem localFactor_zero (α β : ℂ) (hw2 : w ^ 2 ≠ 1) :
    localFactor α β w 0 = exp (Real.log 2 * (α + β) - log (1 - w ^ 2) / 2 - α * log (1 - w) -
      β * log (1 + w)) := by
  have h₃ : 1 - w ^ 2 ≠ 0 := sub_ne_zero.2 hw2.symm
  obtain ⟨h₂, h₁⟩ : 1 + w ≠ 0 ∧ 1 - w ≠ 0 := by
    rwa [← mul_ne_zero_iff, ← sq_sub_sq, one_pow]
  have h2 : (2 : ℂ) ^ (α + β) = exp (Real.log 2 * (α + β)) := by
    rw [cpow_def_of_ne_zero two_ne_zero, ← ofReal_ofNat, ← ofReal_log zero_le_two]
  simp only [localFactor, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_one, zero_mul, add_zero]
  rw [h2, sqrt_eq_exp h₃, cpow_def_of_ne_zero h₁, cpow_def_of_ne_zero h₂, ← exp_neg,
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

end

private theorem exp_ofReal_mul_I_sq_ne_one {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : exp (θ * I) ^ 2 ≠ 1 := by
  rw [← exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc, ← ofReal_ofNat, ← ofReal_mul]
  exact TauCeti.exp_ofReal_mul_I_ne_one_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- The logarithms of `1 - w`, `1 + w` and `1 - w²` at `w = exp (θ i)`, `0 < θ < π`. -/
private theorem log_one_sub_and_one_add {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    log (1 - exp (θ * I)) =
        Real.log 2 + Real.log (Real.sin (θ / 2)) + (θ - π) / 2 * I ∧
      log (1 + exp (θ * I)) = Real.log 2 + Real.log (Real.cos (θ / 2)) + θ / 2 * I ∧
      log (1 - exp (θ * I) ^ 2) = 2 * Real.log 2 + Real.log (Real.sin (θ / 2)) +
        Real.log (Real.cos (θ / 2)) + (θ - π / 2) * I := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [log_one_sub_exp_ofReal_mul_I ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
      Real.log_mul two_ne_zero hs.ne', ofReal_add]
  · have h : 1 + exp (θ * I) = 1 - exp ((θ + π : ℝ) * I) := by
      rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one, sub_neg_eq_add]
    rw [h, log_one_sub_exp_ofReal_mul_I ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩,
      add_div, Real.sin_add_pi_div_two, Real.log_mul two_ne_zero hc.ne']
    push_cast
    ring
  · have h : exp (θ * I) ^ 2 = exp ((2 * θ : ℝ) * I) := by
      rw [← exp_natCast_mul]
      push_cast
      rw [mul_assoc]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [h, log_one_sub_exp_ofReal_mul_I ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      mul_div_cancel_left₀ _ two_ne_zero, hsin,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) hc.ne',
      Real.log_mul two_ne_zero hs.ne']
    push_cast
    ring

/-- The exponential in `localFactor_zero`, with the values of the logarithms at `w = exp (σ θ i)`,
`σ = ± 1`. -/
private theorem exp_log_sin_cos_eq (α β σ : ℂ) {θ s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    exp (Real.log 2 * (α + β) -
        (2 * Real.log 2 + Real.log s + Real.log c + σ * ((θ - π / 2) * I)) / 2 -
        α * (Real.log 2 + Real.log s + σ * ((θ - π) / 2 * I)) -
        β * (Real.log 2 + Real.log c + σ * (θ / 2 * I))) =
      2⁻¹ * ((s : ℂ) ^ (-α - 1 / 2) * (c : ℂ) ^ (-β - 1 / 2)) *
        exp (-σ * (((α + β + 1) / 2 * θ - (α + 1 / 2) * π / 2) * I)) := by
  have h2 : (2⁻¹ : ℂ) = exp (-Real.log 2) := by
    rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos, ofReal_inv, ofReal_ofNat]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hs.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 hc.ne'),
    ← ofReal_log hs.le, ← ofReal_log hc.le, h2, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The values at `0` of the local factors at `w = exp (θ i)` and at `w⁻¹ = exp (-θ i)`. -/
private theorem localFactor_exp_zero (α β : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    localFactor α β (exp (θ * I)) 0 =
        2⁻¹ * ((Real.sin (θ / 2) : ℂ) ^ (-α - 1 / 2) * (Real.cos (θ / 2) : ℂ) ^ (-β - 1 / 2)) *
          exp (-1 * (((α + β + 1) / 2 * θ - (α + 1 / 2) * π / 2) * I)) ∧
      localFactor α β (exp (θ * I))⁻¹ 0 =
        2⁻¹ * ((Real.sin (θ / 2) : ℂ) ^ (-α - 1 / 2) * (Real.cos (θ / 2) : ℂ) ^ (-β - 1 / 2)) *
          exp (-(-1) * (((α + β + 1) / 2 * θ - (α + 1 / 2) * π / 2) * I)) := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hw : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  have hw2 := exp_ofReal_mul_I_sq_ne_one hθ
  obtain ⟨h₁, h₂, h₃⟩ := mem_slitPlane_of_sq_ne_one hw hw2
  obtain ⟨l₁, l₂, l₃⟩ := log_one_sub_and_one_add hθ
  refine ⟨?_, ?_⟩
  · rw [← exp_log_sin_cos_eq α β 1 hs hc, localFactor_zero α β hw2, l₁, l₂, l₃]
    simp only [one_mul]
  · -- The logarithms at the conjugate point are the conjugates.
    have e₁ : log (1 - (exp (θ * I))⁻¹) = conj (log (1 - exp (θ * I))) := by
      rw [← log_conj _ (slitPlane_arg_ne_pi h₁), map_sub, map_one, ← inv_eq_conj hw]
    have e₂ : log (1 + (exp (θ * I))⁻¹) = conj (log (1 + exp (θ * I))) := by
      rw [← log_conj _ (slitPlane_arg_ne_pi h₂), map_add, map_one, ← inv_eq_conj hw]
    have e₃ : log (1 - (exp (θ * I))⁻¹ ^ 2) = conj (log (1 - exp (θ * I) ^ 2)) := by
      rw [← log_conj _ (slitPlane_arg_ne_pi h₃), map_sub, map_one, map_pow, ← inv_eq_conj hw]
    rw [← exp_log_sin_cos_eq α β (-1) hs hc, localFactor_zero α β (by simpa using hw2), e₁,
      e₂, e₃, l₁, l₂, l₃]
    simp only [map_add, map_sub, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat, neg_mul,
      one_mul, mul_neg]

/-- The contributions of the two singularities `exp (± θ i)` add up to a cosine. -/
private theorem inv_exp_pow_mul_add_exp_pow_mul (θ : ℝ) (K ψ : ℂ) (n : ℕ) :
    (exp (θ * I))⁻¹ ^ n • (2⁻¹ * K * exp (-1 * (ψ * I))) +
      exp (θ * I) ^ n • (2⁻¹ * K * exp (-(-1) * (ψ * I))) = K * cos (n * θ + ψ) := by
  have h₁ : exp ((n * θ + ψ) * I) = exp (θ * I) ^ n * exp (-(-1) * (ψ * I)) := by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  have h₂ : exp (-(n * θ + ψ) * I) = (exp (θ * I))⁻¹ ^ n * exp (-1 * (ψ * I)) := by
    rw [← exp_neg, ← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  have h := two_cos (n * θ + ψ)
  rw [h₁, h₂] at h
  simp only [smul_eq_mul]
  linear_combination (-K / 2) * h

/-- At `x = cos θ` with `0 < θ < π`, and for all complex `α` and `β`, the difference of
`Pₙ^{(α,β)}(cos θ)` and
`(1/2)ₙ / n! sin(θ/2)^{-α-1/2} cos(θ/2)^{-β-1/2} cos((n + (α+β+1)/2) θ - (α + 1/2) π/2)` is
`o(1/n)` as `n → ∞`. Here `(1/2)ₙ / n! = Ring.multichoose (1 / 2) n`. -/
theorem tendsto_natCast_mul_eval_jacobi_cos_sub_multichoose (α β : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * ((jacobi α β n).eval (Real.cos θ : ℂ) -
        Ring.multichoose (1 / 2 : ℂ) n * ((Real.sin (θ / 2) : ℂ) ^ (-α - 1 / 2) *
          (Real.cos (θ / 2) : ℂ) ^ (-β - 1 / 2) *
          cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * π / 2)))) atTop (𝓝 0) := by
  set w := exp (θ * I) with hw_def
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I θ
  have hw' : ‖w⁻¹‖ = 1 := by simp [hw]
  have hw2 : w ^ 2 ≠ 1 := exp_ofReal_mul_I_sq_ne_one hθ
  have hw2' : w⁻¹ ^ 2 ≠ 1 := by simpa using hw2
  have hne : w ≠ w⁻¹ := fun h ↦ hw2 (by
    rw [sq, ← div_inv_eq_mul, ← h, div_self (exp_ne_zero _)])
  have hx : 2 * (Real.cos θ : ℂ) = w + w⁻¹ := by
    rw [ofReal_cos, two_cos, hw_def, ← exp_neg, neg_mul]
  have hx' : 2 * (Real.cos θ : ℂ) = w⁻¹ + w⁻¹⁻¹ := by rw [hx, inv_inv, add_comm]
  have hloc {v : ℂ} (hv : ‖v‖ = 1) (hxv : 2 * (Real.cos θ : ℂ) = v + v⁻¹) :
      genFun α β (Real.cos θ) =ᶠ[𝓝[ball 0 1] v]
        fun z ↦ (sqrt (1 - z / v))⁻¹ • localFactor α β v (sqrt (1 - z / v)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact genFun_eq_localFactor α β hv hxv (mem_ball_zero_iff.1 ht)
  obtain ⟨ε, hε, hsum⟩ := hasSum_jacobi_generatingFunction α β (Real.cos θ)
  let v : sphere (0 : ℂ) 1 := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  let v' : sphere (0 : ℂ) 1 := ⟨w⁻¹, mem_sphere_zero_iff_norm.2 hw'⟩
  have h := tendsto_mul_pow_smul_sub_sum_multichoose_smul (f := genFun α β (Real.cos θ))
    (a := fun n ↦ (jacobi α β n).eval (Real.cos θ : ℂ)) (S := {v, v'})
    (H := fun v ↦ localFactor α β v) zero_le_one
    (by
      filter_upwards [ball_mem_nhds 0 hε] with t ht
      simpa only [genFun, sqrt, one_div, smul_eq_mul, mul_comm (eval _ _)] using
        hsum t (mem_ball_zero_iff.1 ht))
    (fun t ht htS ↦ analyticAt_genFun α β hw hx ht (htS v (by simp)) (htS v' (by simp)))
    (by simp [v, v', analyticAt_localFactor α β hw hw2, analyticAt_localFactor α β hw' hw2'])
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hloc hw hx, hloc hw' hx'⟩)
  refine h.congr fun n ↦ ?_
  rw [Finset.sum_pair (Subtype.coe_ne_coe.1 hne), (localFactor_exp_zero α β hθ).1,
    (localFactor_exp_zero α β hθ).2, inv_inv, inv_exp_pow_mul_add_exp_pow_mul, one_pow,
    mul_one, real_smul, ofReal_natCast, smul_eq_mul]
  congr 6
  ring

/-- **Darboux's asymptotic formula** on `(-1, 1)` for complex parameters: for all complex `α`, `β`
and `0 < θ < π`, `√n Pₙ^{(α,β)}(cos θ) - k(θ) cos(N θ + γ) → 0`, where `N = n + (α + β + 1) / 2`,
`γ = -(α + 1/2) π / 2` and `k(θ) = π^{-1/2} sin(θ/2)^{-α-1/2} cos(θ/2)^{-β-1/2}`. -/
theorem tendsto_sqrt_mul_eval_jacobi_cos_sub (α β : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun n : ℕ ↦ (√n : ℂ) * (jacobi α β n).eval (Real.cos θ : ℂ) -
        (√π⁻¹ : ℂ) * (Real.sin (θ / 2) : ℂ) ^ (-α - 1 / 2) *
          (Real.cos (θ / 2) : ℂ) ^ (-β - 1 / 2) *
          cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * π / 2)) atTop (𝓝 0) := by
  let K : ℂ := (Real.sin (θ / 2) : ℂ) ^ (-α - 1 / 2) * (Real.cos (θ / 2) : ℂ) ^ (-β - 1 / 2)
  let C (n : ℕ) : ℂ := cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * π / 2)
  have hC : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n ↦ K * C n) := by
    let b : ℂ := (α + β + 1) / 2 * θ - (α + 1 / 2) * π / 2
    refine isBoundedUnder_of ⟨‖K‖ * (‖cos b‖ + ‖sin b‖), fun n ↦ ?_⟩
    have h : C n = Real.cos (n * θ) * cos b - Real.sin (n * θ) * sin b := by
      rw [ofReal_cos, ofReal_sin, ← cos_add]
      push_cast
      simp only [C, b]
      ring_nf
    rw [Function.comp_apply, norm_mul, h]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (by simp [Real.abs_cos_le_one,
        Real.abs_sin_le_one])
  -- `√n (1/2)ₙ / n! → 1 / √π`.
  have hm : Tendsto (fun n : ℕ ↦ (√n : ℂ) * Ring.multichoose (1 / 2 : ℂ) n - (√π⁻¹ : ℝ)) atTop
      (𝓝 0) := by
    have h := tendsto_ringChoose_add_sub_one_div_cpow (1 / 2)
    have hΓ : (Gamma (1 / 2))⁻¹ = (√π⁻¹ : ℝ) := by
      rw [Gamma_one_half_eq, ← ofReal_sqrt_eq_cpow Real.pi_nonneg, Real.sqrt_inv, ofReal_inv]
    rw [hΓ] at h
    refine (tendsto_sub_nhds_zero_iff.2 h).congr fun n ↦ ?_
    rw [Ring.multichoose_eq, show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num, cpow_neg,
      natCast_cpow_one_half, div_inv_eq_mul, mul_comm]
  have hr : Tendsto (fun n : ℕ ↦ (√n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).ofReal
  have h := (hr.mul (tendsto_natCast_mul_eval_jacobi_cos_sub_multichoose α β hθ)).add
    (hm.zero_mul_isBoundedUnder_le hC)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsq : (√n : ℂ)⁻¹ * n = √n := by
    rw [inv_mul_eq_iff_eq_mul₀ (ofReal_sqrt_ne_zero (Nat.cast_pos.2 hn)),
      mul_self_ofReal_sqrt_natCast]
  rw [← mul_assoc, hsq]
  ring

/-- **Darboux's asymptotic formula** (Ismail, Theorem 4.3.1): for all real `α`, `β` and
`0 < θ < π`, `√n Pₙ^{(α,β)}(cos θ) - k(θ) cos(N θ + γ) → 0`, where `N = n + (α + β + 1) / 2`,
`γ = -(α + 1/2) π / 2` and `k(θ) = π^{-1/2} sin(θ/2)^{-α-1/2} cos(θ/2)^{-β-1/2}`. -/
theorem tendsto_jacobi_cos_darboux (α β : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun n : ℕ ↦ √n * (jacobi α β n).eval (Real.cos θ) -
        √π⁻¹ * Real.sin (θ / 2) ^ (-α - 1 / 2) * Real.cos (θ / 2) ^ (-β - 1 / 2) *
          Real.cos ((n + (α + β + 1) / 2) * θ - (α + 1 / 2) * π / 2)) atTop (𝓝 0) := by
  have hs : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  rw [← tendsto_ofReal_iff, ofReal_zero]
  refine (tendsto_sqrt_mul_eval_jacobi_cos_sub α β hθ).congr fun n ↦ ?_
  have hP : (((jacobi α β n).eval (Real.cos θ) : ℝ) : ℂ) =
      (jacobi (α : ℂ) (β : ℂ) n).eval (Real.cos θ : ℂ) := by
    simp only [← ofRealHom_eq_coe, ← map_jacobi, eval_map_apply]
  simp only [ofReal_sub, ofReal_mul, hP, ofReal_cpow hs, ofReal_cpow hc, ofReal_cos]
  push_cast
  rfl

end Polynomial
