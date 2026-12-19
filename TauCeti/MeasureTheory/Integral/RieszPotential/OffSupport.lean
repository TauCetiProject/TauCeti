/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Riesz potentials off the support of a measure

If the Riesz potential of a measure `μ` is bounded by `M` on the support of `μ`, it is bounded by
`2 ^ (n - α) * M` everywhere, where `n` is the dimension and `α < n`. For `x` off the support and
`y₀` a point of the support nearest to `x`, every `y` in the support satisfies
`‖y - y₀‖ ≤ 2 * ‖y - x‖`, and the kernel `r ↦ r ^ (α - n)` is antitone.

## Main declarations

* `TauCeti.rieszPotential_le_two_pow_mul`: the bound off the support.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, Theorem 1.5, p. 66.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **Bound off the support** (Landkof, Theorem 1.5, p. 66). If the Riesz potential of `μ` is at
most `M` on the support of `μ`, it is at most `2 ^ (n - α) * M` everywhere, where
`n = finrank ℝ E` and `α < n`. The potential of a measure is `rieszPotential` with the constant
function `1`. -/
theorem rieszPotential_le_two_pow_mul {α : ℝ} (hαn : α < Module.finrank ℝ E) (μ : Measure E)
    {M : ℝ≥0∞} (hM : ∀ y ∈ μ.support, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y ≤ M) (x : E) :
    rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x ≤ 2 ^ ((Module.finrank ℝ E : ℝ) - α) * M := by
  by_cases hμ : μ = 0
  · subst μ
    simp [rieszPotential_def]
  by_cases hx : x ∈ μ.support
  · exact (hM x hx).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_rpow (by norm_num) (sub_pos.mpr hαn)))
  obtain ⟨y₀, hy₀, hmin⟩ :=
    μ.isClosed_support.exists_infDist_eq_dist (μ.nonempty_support hμ) x
  have hmin' (y : E) (hy : y ∈ μ.support) : dist x y₀ ≤ dist x y := by
    rw [← hmin]
    exact Metric.infDist_le_dist_of_mem hy
  have hkernel (y : E) (hy : y ∈ μ.support) :
      ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) ≤ 2 ^ ((Module.finrank ℝ E : ℝ) - α) *
        ‖y₀ - y‖ₑ ^ (α - Module.finrank ℝ E) := by
    have hnorm : ‖y₀ - y‖ ≤ 2 * ‖x - y‖ := by
      calc
        ‖y₀ - y‖ = dist y₀ y := (dist_eq_norm _ _).symm
        _ ≤ dist y₀ x + dist x y := dist_triangle _ _ _
        _ = dist x y₀ + dist x y := by rw [dist_comm y₀ x]
        _ ≤ dist x y + dist x y := add_le_add (hmin' y hy) le_rfl
        _ = 2 * ‖x - y‖ := by rw [← two_mul, dist_eq_norm]
    have hab : ‖y₀ - y‖ₑ ≤ 2 * ‖x - y‖ₑ := by
      -- This `change` only exposes the `ℝ≥0∞` coercion of the nonnegative norm.
      change (↑‖y₀ - y‖₊ : ℝ≥0∞) ≤ 2 * ↑‖x - y‖₊
      norm_cast
    calc
      ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) =
          (2 ^ ((Module.finrank ℝ E : ℝ) - α) * (2 : ℝ≥0∞) ^
            (α - Module.finrank ℝ E)) * ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) := by
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        simp
      _ = 2 ^ ((Module.finrank ℝ E : ℝ) - α) *
          (2 * ‖x - y‖ₑ) ^ (α - Module.finrank ℝ E) := by
        rw [ENNReal.mul_rpow_of_ne_top (by norm_num) (by finiteness)]
        ac_rfl
      _ ≤ _ := mul_le_mul_right
        (ENNReal.rpow_le_rpow_of_nonpos hab (sub_nonpos.mpr hαn.le)) _
  simp only [rieszPotential_def, eNorm_one, mul_one]
  calc
    (∫⁻ y, ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
        ∫⁻ y, 2 ^ ((Module.finrank ℝ E : ℝ) - α) *
          ‖y₀ - y‖ₑ ^ (α - Module.finrank ℝ E) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [μ.support_mem_ae] with y hy
      exact hkernel y hy
    _ = 2 ^ ((Module.finrank ℝ E : ℝ) - α) *
        ∫⁻ y, ‖y₀ - y‖ₑ ^ (α - Module.finrank ℝ E) ∂μ := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 2 ^ ((Module.finrank ℝ E : ℝ) - α) * M := by
      exact mul_le_mul_right (by simpa [rieszPotential_def] using hM y₀ hy₀) _

end TauCeti
