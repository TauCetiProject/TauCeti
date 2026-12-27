/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.HeatKernel
import TauCeti.MeasureTheory.Integral.Exp.Shifted

/-!
# Small-time square integral of the Robin heat kernel

For positive time `r`, the spatial square integral of the kernel at `x ∈ [0,L]`
is the sum of `exp (-(eig n * r)) * φ n x ^ 2` over the modes. For each `T`, its
lower Lebesgue integral over `(0,T]` is bounded uniformly in `x`, by the Bessel
estimate `IsRobinEigenbasis.exists_sum_sq_div_le`. This controls the second moment
in the stochastic convolution against space-time white noise.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.IsRobinEigenbasis

variable {L μ ν : ℝ} {φ : ℕ → ℝ → ℝ} {eig : ℕ → ℝ}

/-- For each `T`, the lower Lebesgue integral over `(0,T]` of the spatial square
integral is finite with a bound independent of the starting point in `[0,L]`. -/
theorem exists_lintegral_integral_robinHeatKernel_sq_le (h : IsRobinEigenbasis L μ ν φ eig)
    (T : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 L,
      ∫⁻ r in Ioc 0 T, ENNReal.ofReal (∫ y in (0 : ℝ)..L, robinHeatKernel φ eig r x y ^ 2) ≤
        ENNReal.ofReal C := by
  obtain ⟨c, C, hpos, hbound⟩ := h.exists_sum_sq_div_le
  refine ⟨Real.exp (|c| * T) * C, fun x hx ↦ ?_⟩
  let f (n : ℕ) (r : ℝ) := ENNReal.ofReal (Real.exp (-(eig n * r)) * φ n x ^ 2)
  have mode (n : ℕ) : ∫⁻ r in Ioc 0 T, f n r ≤
      ENNReal.ofReal (Real.exp (|c| * T) * (φ n x ^ 2 / (eig n + c))) := by
    simp only [f, ENNReal.ofReal_mul' (sq_nonneg (φ n x))]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left (lintegral_Ioc_ofReal_exp_neg_mul_le T (hpos n)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul' (sq_nonneg _), div_mul_eq_mul_div, mul_div_assoc]
  calc
    _ = ∫⁻ r in Ioc 0 T, ∑' n, f n r := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hs := h.hasSum_integral_robinHeatKernel_sq hr.1 hx
      exact (congrArg ENNReal.ofReal hs.tsum_eq.symm).trans
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable)
    _ ≤ _ := by
      rw [lintegral_tsum (f := f) (fun n ↦ by unfold f; fun_prop), tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ (Finset.sum_le_sum fun n _ ↦
        mode n).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by have := hpos n; positivity),
        ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hbound s x hx) (Real.exp_pos _).le)

end TauCeti.IsRobinEigenbasis
