/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.HeatKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Small-time square integral of the Robin heat kernel

The spatial square integral has a nonnegative spectral expansion. Shifting the spectrum
by the constant in the Robin form estimate lets us integrate each shifted exponential
over the whole positive half-line. On a bounded time interval the cost of undoing
the shift is uniform in the spatial point and the mode.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.IsRobinEigenbasis

variable {L μ ν x t : ℝ} {φ : ℕ → ℝ → ℝ} {eig : ℕ → ℝ}

/-- Spectral expansion of the spatial square integral at positive time. -/
theorem hasSum_integral_robinHeatKernel_sq (h : IsRobinEigenbasis L μ ν φ eig)
    (ht : 0 < t) (hx : x ∈ Icc 0 L) :
    HasSum (fun n ↦ Real.exp (-(eig n * t)) * φ n x ^ 2)
      (∫ y in (0 : ℝ)..L, robinHeatKernel φ eig t x y ^ 2) := by
  have heq := h.integral_robinHeatKernel_mul ht ht hx hx
  simp only [robinHeatKernel_comm φ eig t _ x, ← sq] at heq
  rw [heq]
  refine (h.hasSum_robinHeatKernel (add_pos ht ht) hx hx).congr_fun fun n ↦ ?_
  rw [sq, mul_add, add_self_div_two]

private theorem lintegral_exp_mul_sq_le (a c b T : ℝ) (ha : 0 < a + c) :
    ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Real.exp (-(a * r)) * b ^ 2) ≤
      ENNReal.ofReal (Real.exp (|c| * T) * (b ^ 2 / (a + c))) := by
  have hn := neg_neg_of_pos ha
  have hi := (integrableOn_exp_mul_Ioi hn 0).const_mul (Real.exp (|c| * T) * b ^ 2)
  calc
    _ ≤ ∫⁻ r in Ioc 0 T, ENNReal.ofReal
        (Real.exp (|c| * T) * b ^ 2 * Real.exp (-(a + c) * r)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply ENNReal.ofReal_le_ofReal
      rw [mul_right_comm, ← Real.exp_add]
      have hc := (mul_le_mul_of_nonneg_right (le_abs_self c) hr.1.le).trans
        (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg c))
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg b)
    _ ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal
        (Real.exp (|c| * T) * b ^ 2 * Real.exp (-(a + c) * r)) :=
      lintegral_mono_set Ioc_subset_Ioi_self
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
        fun r ↦ by dsimp; positivity), integral_const_mul, integral_exp_mul_Ioi hn]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
      congr 1
      ring

/-- The spatial square integral of the Robin heat kernel is integrable in time down to
zero, with a uniform bound over all starting points of the closed interval. -/
theorem exists_lintegral_integral_robinHeatKernel_sq_le (h : IsRobinEigenbasis L μ ν φ eig)
    (T : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 L,
      ∫⁻ r in Ioc 0 T, ENNReal.ofReal (∫ y in (0 : ℝ)..L, robinHeatKernel φ eig r x y ^ 2) ≤
        ENNReal.ofReal C := by
  obtain ⟨c, C, hpos, hbound⟩ := h.exists_sum_sq_div_le
  refine ⟨Real.exp (|c| * T) * C, fun x hx ↦ ?_⟩
  let f (n : ℕ) (r : ℝ) := ENNReal.ofReal (Real.exp (-(eig n * r)) * φ n x ^ 2)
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
        lintegral_exp_mul_sq_le (eig n) c (φ n x) T (hpos n)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by have := hpos n; positivity),
        ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hbound s x hx) (Real.exp_pos _).le)

end TauCeti.IsRobinEigenbasis
