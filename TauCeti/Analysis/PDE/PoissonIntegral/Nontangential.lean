/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Euclidean
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Cone
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel

/-!
# The Poisson integral is bounded by the maximal function on nontangential cones

Let `P_t` be the Euclidean Poisson kernel on `ℝⁿ` (`TauCeti.euclideanPoissonKernel`), let `f` be any
function on `ℝⁿ` with values in a real normed space, and let `M f` be its centred maximal function
for Lebesgue measure (`TauCeti.maximalFunction`). Then `‖(P_t * f)(y)‖ ≤ (1 + α)ⁿ⁺¹ M f(x)` whenever
`t ≥ 0` and `|y - x| ≤ α t`.

For the dilates of any kernel with a radially decreasing majorant, with the integral of a shifted
profile as constant, see
`TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`. For the Poisson
integral in the complex upper half-plane see
`TauCeti.nontangentialMaximalFunction_upperHalfPlanePoissonIntegral_le`.

## Main results

* `TauCeti.eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction_of_dist_le`: the
  bound at one point `(y, t)` with `t ≥ 0` and `|y - x| ≤ α t`.
* `TauCeti.iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction`: the
  bound for the supremum over the cone `|y - x| < α t` with vertex `x` and aperture `α ≥ 0`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The centred maximal function `M f` for Lebesgue measure controls the Poisson integral of any
function `f` on `ℝⁿ` with values in a real normed space: if `t ≥ 0` and `|y - x| ≤ α t`, then
`‖∫ P_t(y - z) f(z) dz‖ ≤ (1 + α)ⁿ⁺¹ M f(x)`. -/
theorem eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction_of_dist_le
    (f : EuclideanSpace ℝ (Fin n) → F) {x y : EuclideanSpace ℝ (Fin n)} {α t : ℝ} (ht : 0 ≤ t)
    (h : dist y x ≤ α * t) :
    ‖∫ z, euclideanPoissonKernel t (y - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hα : 0 ≤ 1 + α :=
    add_nonneg zero_le_one ((mul_nonneg_iff_of_pos_right ht).1 (dist_nonneg.trans h))
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · -- The kernel is continuous and positive, so the integrand is not measurable either.
    rw [integral_non_aestronglyMeasurable fun hi => hf <| (aestronglyMeasurable_fun_smul_iff₀
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => (euclideanPoissonKernel_pos ht (y - z)).ne')).1 hi]
    simp
  -- `P_t` is the radial profile `ρ`, which is nonincreasing on `[0, ∞)`.
  have _hΓ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  set ρ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) /
    Real.pi ^ (((n : ℝ) + 1) / 2) * t / (t ^ 2 + s ^ 2) ^ (((n : ℝ) + 1) / 2))
  have hρ : AntitoneOn ρ (Ici 0) := fun a (ha : 0 ≤ a) b _ hab => by
    dsimp only [ρ]; gcongr
  have hker (z : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal (euclideanPoissonKernel t (x - z)) = ρ (dist z x) := by
    rw [euclideanPoissonKernel_def, ← dist_eq_norm, dist_comm]
  have hmass : ∫⁻ z, ρ (dist z x) = 1 := by
    simp_rw [← hker]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_euclideanPoissonKernel t).comp_sub_left x)
      (ae_of_all _ fun z => euclideanPoissonKernel_nonneg ht.le (x - z)),
      integral_sub_left_eq_self, integral_euclideanPoissonKernel ht, ENNReal.ofReal_one]
  calc ‖∫ z, euclideanPoissonKernel t (y - z) • f z‖ₑ
      ≤ ∫⁻ z, ‖euclideanPoissonKernel t (y - z)‖ₑ * ‖f z‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp only [eNorm_smul])
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 + α) ^ (n + 1) * (ρ (dist z x) * ‖f z‖ₑ) := by
        refine lintegral_mono fun z => ?_
        rw [← mul_assoc, ← hker, Real.eNorm_of_nonneg (euclideanPoissonKernel_nonneg ht.le _),
          ← ENNReal.ofReal_pow hα, ← ENNReal.ofReal_mul (pow_nonneg hα _)]
        gcongr; exact euclideanPoissonKernel_sub_le_mul_of_dist_le ht.le h z
    _ ≤ ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        simpa [hmass] using lintegral_mul_le_lintegral_mul_maximalFunction hρ hf.eNorm x

/-- For any function `f` on `ℝⁿ` with values in a real normed space and any aperture `α ≥ 0`, the
supremum of the norm of the Poisson integral of `f` over the cone `{(y, t) | |y - x| < α t}` is at
most `(1 + α)ⁿ⁺¹ M f(x)`, for the centred maximal function `M f` for Lebesgue measure. -/
theorem iSup_coneAt_eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction
    (f : EuclideanSpace ℝ (Fin n) → F) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ⨆ p ∈ coneAt α x, ‖∫ z, euclideanPoissonKernel p.2 (p.1 - z) • f z‖ₑ ≤
      ENNReal.ofReal (1 + α) ^ (n + 1) * maximalFunction volume f x :=
  iSup₂_le fun _ hp => eNorm_integral_euclideanPoissonKernel_smul_le_mul_maximalFunction_of_dist_le
    f (snd_pos_of_mem_coneAt hα hp).le (mem_coneAt.1 hp).le

end TauCeti
