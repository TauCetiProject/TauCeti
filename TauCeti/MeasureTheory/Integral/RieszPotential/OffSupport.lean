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
`2 ^ (n - α) * M` everywhere, where `n` is the dimension and `α ≤ n`. For `y₀` a point of the
support nearest to `x`, every `y` in the support satisfies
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
`n = finrank ℝ E` and `α ≤ n`. The potential of a measure is `rieszPotential` with the constant
function `1`. -/
theorem rieszPotential_le_two_pow_mul {α : ℝ} (hαn : α ≤ Module.finrank ℝ E) (μ : Measure E)
    {M : ℝ≥0∞} (hM : ∀ y ∈ μ.support, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) y ≤ M) (x : E) :
    rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x ≤ 2 ^ ((Module.finrank ℝ E : ℝ) - α) * M := by
  by_cases hμ : μ = 0
  · subst μ
    simp [rieszPotential_def]
  obtain ⟨y₀, hy₀, hmin⟩ :=
    μ.isClosed_support.exists_infDist_eq_dist (μ.nonempty_support hμ) x
  have hkernel (y : E) (hy : y ∈ μ.support) :
      ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) ≤ 2 ^ ((Module.finrank ℝ E : ℝ) - α) *
        ‖y₀ - y‖ₑ ^ (α - Module.finrank ℝ E) := by
    have hnorm : ‖y₀ - y‖ ≤ 2 * ‖x - y‖ := by
      have hxy : dist x y₀ ≤ dist x y := hmin ▸ Metric.infDist_le_dist_of_mem hy
      rw [← dist_eq_norm, ← dist_eq_norm]
      linarith [dist_triangle y₀ x y, dist_comm x y₀]
    have hab : ‖y₀ - y‖ₑ ≤ 2 * ‖x - y‖ₑ := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast hnorm
    simpa using ENNReal.rpow_le_rpow_neg_mul_of_le_mul two_ne_zero ENNReal.ofNat_ne_top hab
      (sub_nonpos.mpr hαn)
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
