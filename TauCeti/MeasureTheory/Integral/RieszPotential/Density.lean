/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic

/-!
# Riesz potentials of real densities

A real density `g` with respect to a measure `μ` has a positive and a negative part, and each of
them is the density of a positive measure, possibly of infinite mass. If `g` is `μ`-integrable, both
measures are finite and their difference is a signed measure. Potentials take values in `ℝ≥0∞`, so
the Riesz potential of `g` at `x` is the difference of the potentials of the two positive measures,
which makes sense when both are finite. This holds at every pole `x` that `μ` does not charge and
for which the product of `g` and the real Riesz kernel `‖x - y‖ ^ (α - n)` is `μ`-integrable. This
file shows that the difference is then the integral of that product. Integrability of `g` itself is
not needed for this.

The pole is excluded because the two kernels differ there when `α < n`: the kernel of
`TauCeti.rieszPotential` is infinite on the diagonal, while the real power `0 ^ (α - n)` is `0`.

## Main declarations

* `TauCeti.rieszPotential_withDensity_ofReal`: the potential of the measure with density `g⁺` is a
  lower integral against the real kernel.
* `TauCeti.rieszPotential_withDensity_ofReal_sub`: if `g` is integrable against the kernel, both
  potentials are finite, and their difference is the integral.
-/

public section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {α : ℝ} {g : E → ℝ} {x : E}

/-- At a pole `x` that `μ` does not charge, the Riesz potential of the measure whose density is the
positive part of `g` is the lower integral of the positive part of `g` against the real Riesz
kernel. -/
theorem rieszPotential_withDensity_ofReal (hx : μ {x} = 0) (hg : AEMeasurable g μ) :
    rieszPotential (μ.withDensity fun y ↦ ENNReal.ofReal (g y)) α (fun _ : E ↦ (1 : ℝ)) x =
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E) * g y) ∂μ := by
  have hk : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  simp only [rieszPotential_def, eNorm_one, mul_one]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg.ennreal_ofReal hk.aemeasurable]
  have hae : ∀ᵐ y ∂μ, y ≠ x := by simpa [ae_iff] using hx
  refine lintegral_congr_ae (hae.mono fun y hy ↦ ?_)
  have hy' : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
  dsimp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (by positivity), mul_comm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy']

/-- Let `x` be a pole that `μ` does not charge, and suppose that the Riesz kernel with pole `x` is
integrable against a real density `g`. Then the potentials at `x` of the measures with densities the
positive and the negative part of `g` are finite, and their difference is the integral of `g`
against the kernel. -/
theorem rieszPotential_withDensity_ofReal_sub (hx : μ {x} = 0)
    (hi : Integrable (fun y ↦ ‖x - y‖ ^ (α - finrank ℝ E) * g y) μ) :
    rieszPotential (μ.withDensity fun y ↦ ENNReal.ofReal (g y)) α (fun _ : E ↦ (1 : ℝ)) x ≠ ∞ ∧
    rieszPotential (μ.withDensity fun y ↦ ENNReal.ofReal (-g y)) α (fun _ : E ↦ (1 : ℝ)) x ≠ ∞ ∧
    ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) * g y ∂μ =
      (rieszPotential (μ.withDensity fun y ↦ ENNReal.ofReal (g y)) α
        (fun _ : E ↦ (1 : ℝ)) x).toReal -
      (rieszPotential (μ.withDensity fun y ↦ ENNReal.ofReal (-g y)) α
        (fun _ : E ↦ (1 : ℝ)) x).toReal := by
  -- Off the pole the kernel is invertible, so `g` inherits measurability from the product.
  have hg : AEMeasurable g μ := by
    have hk : Measurable fun y : E ↦ (‖x - y‖ ^ (α - finrank ℝ E))⁻¹ := by fun_prop
    have hae : ∀ᵐ y ∂μ, y ≠ x := by simpa [ae_iff] using hx
    refine (hk.aemeasurable.mul hi.aemeasurable).congr (hae.mono fun y hy ↦ ?_)
    have hy' : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hy' _).ne' _
  rw [rieszPotential_withDensity_ofReal hx hg,
    rieszPotential_withDensity_ofReal (g := fun y ↦ -g y) hx hg.neg]
  simp only [mul_neg]
  exact ⟨hi.lintegral_lt_top.ne, hi.neg.lintegral_lt_top.ne,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi⟩

end TauCeti
