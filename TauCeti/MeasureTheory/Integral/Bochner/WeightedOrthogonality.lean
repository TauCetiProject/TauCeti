/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Weighted integral estimates from orthogonality

When two kernels are close to a common approximation and one has zero weighted integral,
the difference controls the weighted integral of the other.
-/

public section

namespace MeasureTheory

/-- Orthogonality turns a weighted kernel error into an integral error bound. -/
theorem norm_integral_mul_le_of_orth
    {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {W K K' K₀ m : G → ℂ} {w : G → ℝ} {C δ : ℝ}
    (hC : 0 ≤ C) (hW : ∀ h, ‖W h‖ ≤ C)
    (hK : ∀ h, ‖K h - K₀ h‖ ≤ δ * w h)
    (hK' : ∀ h, ‖K' h - K₀ h‖ ≤ δ * w h)
    (hq : Integrable (fun h ↦ ‖m h‖ * w h) μ)
    (hint : Integrable (fun h ↦ W h * K h * m h) μ)
    (hint' : Integrable (fun h ↦ W h * K' h * m h) μ)
    (horth : ∫ h, W h * K' h * m h ∂μ = 0) :
    ‖∫ h, W h * K h * m h ∂μ‖ ≤
      2 * δ * C * ∫ h, ‖m h‖ * w h ∂μ := by
  have hdiff (h : G) : ‖W h * K h * m h - W h * K' h * m h‖ ≤
      (2 * δ * C) * (‖m h‖ * w h) := by
    have hmul : W h * K h * m h - W h * K' h * m h =
        W h * (K h - K' h) * m h := by ring
    rw [hmul, norm_mul, norm_mul]
    have hKK : ‖K h - K' h‖ ≤ δ * w h + δ * w h := by
      calc
        ‖K h - K' h‖ ≤ ‖K h - K₀ h‖ + ‖K₀ h - K' h‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * w h + δ * w h := by
          rw [norm_sub_rev (K₀ h) (K' h)]
          exact add_le_add (hK h) (hK' h)
    calc
      _ ≤ C * (δ * w h + δ * w h) * ‖m h‖ := by
        gcongr
        exact hW h
      _ = (2 * δ * C) * (‖m h‖ * w h) := by ring
  have hint_eq : (∫ h, W h * K h * m h ∂μ) =
      ∫ h, (W h * K h * m h - W h * K' h * m h) ∂μ := by
    rw [integral_sub hint hint', horth, sub_zero]
  rw [hint_eq]
  simpa only [integral_const_mul] using
    norm_integral_le_of_norm_le (hq.const_mul (2 * δ * C)) (.of_forall hdiff)

end MeasureTheory
