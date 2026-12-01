/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The second fundamental form of a parametrised circle

The closed disc `{‖z‖² ≤ R²}` of `ℂ = ℝ²`, `R > 0`, has boundary second fundamental form
`II = h / R`
(`TauCeti.boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm` with
squared radius `R²`), and the closed unit disc has `II = h`
(`TauCeti.boundarySecondFundamentalForm_normSqSublevel_one_eq_boundaryInducedForm`); the disc
centred at `c` is a translate of it, and its version is not formalised. This file computes the
parametrised counterpart of these values, with the real inner product of `ℂ`, for Mathlib's
parametrisation `i = circleMap c R`, `i(θ) = c + R e^{iθ}`:

* `D²i(θ)(1, 1) = -R e^{iθ}` (`TauCeti.fderiv_fderiv_circleMap_apply_one_one`, from
  `TauCeti.deriv_deriv_circleMap`), which is already
  normal to the tangent line `ℝ i'(θ)` (`TauCeti.neg_circleMap_zero_mem_orthogonal_range_fderiv`),
  so the second fundamental form `B_i = TauCeti.secondFundamentalForm ℝ i` is
  `B_i(θ)(1, 1) = -R e^{iθ} = c - i(θ)` (`TauCeti.secondFundamentalForm_circleMap_one_one`);
* paired with the inward unit normal `ν_in = -e^{iθ}` of the disc (for `R > 0`) this gives
  `⟪B_i(1, 1), ν_in⟫ = ‖i'(θ)‖² / R` (`TauCeti.inner_secondFundamentalForm_circleMap_inward`),
  the value `h(i', i') / R` of `II = h / R` on the velocity, and paired with the outward normal
  `ν_out = e^{iθ}` it gives `-‖i'(θ)‖² / R`
  (`TauCeti.inner_secondFundamentalForm_circleMap_outward`).

The identification `II_q(di u, di w) = ⟪B_i(u, w), ν_in(q)⟫` of the boundary second fundamental
form with these pairings, for a parametrisation `i` of the boundary, is not formalised here; the
pairings below agree with the values of `II` above but are not proved equal to `II`.

For the unit circle `i(θ) = e^{iθ}` (`c = 0`, `R = 1`), `‖i'‖ = 1`, `B_i(1, 1) = -i(θ)`, and the
two pairings are `1` and `-1` (`TauCeti.inner_secondFundamentalForm_circleMap_zero_one_inward`,
`TauCeti.inner_secondFundamentalForm_circleMap_zero_one_outward`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti

/-- The second derivative of `circleMap c R`: `D²i(θ)(1, 1) = -R e^{iθ}`. -/
theorem fderiv_fderiv_circleMap_apply_one_one (c : ℂ) (R θ : ℝ) :
    fderiv ℝ (fderiv ℝ (circleMap c R)) θ 1 1 = -circleMap 0 R θ := by
  rw [fderiv_fderiv_apply_one_one, deriv_deriv_circleMap]

/-- The vector `-R e^{iθ}` is normal to the tangent line of `circleMap c R` at `θ`: it is
orthogonal to the velocity `R e^{iθ} i`. -/
theorem neg_circleMap_zero_mem_orthogonal_range_fderiv (c : ℂ) (R θ : ℝ) :
    -circleMap 0 R θ ∈ (fderiv ℝ (circleMap c R) θ).rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨s, rfl⟩
  simp [(hasDerivAt_circleMap c R θ).hasFDerivAt.fderiv, Complex.inner]
  ring

/-- **The second fundamental form of a parametrised circle** is
`B_i(θ)(1, 1) = -R e^{iθ} = c - i(θ)`: the second derivative is already normal. -/
theorem secondFundamentalForm_circleMap_one_one (c : ℂ) (R θ : ℝ) :
    secondFundamentalForm ℝ (circleMap c R) θ 1 1 = -circleMap 0 R θ := by
  rw [secondFundamentalForm_apply, fderiv_fderiv_circleMap_apply_one_one]
  exact Submodule.starProjection_eq_self_iff.mpr
    (neg_circleMap_zero_mem_orthogonal_range_fderiv c R θ)

/-- **Pairing with the inward normal.** With `ν_in = -e^{iθ} = -R⁻¹ (i(θ) - c)`, the inward unit
normal of the disc `{‖z - c‖ ≤ R}` for `R > 0`, `⟪B_i(1, 1), ν_in⟫ = ‖i'(θ)‖² / R`. This agrees
with the value `h(i', i') / R` of `II = h / R` on the velocity. -/
theorem inner_secondFundamentalForm_circleMap_inward (c : ℂ) (R θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap c R) θ 1 1, -(R⁻¹ • circleMap 0 R θ)⟫_ℝ =
      ‖deriv (circleMap c R) θ‖ ^ 2 / R := by
  rw [secondFundamentalForm_circleMap_one_one, inner_neg_neg, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp
  ring

/-- **Pairing with the outward normal.** With `ν_out = e^{iθ}` instead,
`⟪B_i(1, 1), ν_out⟫ = -‖i'(θ)‖² / R`, the negative of the inward pairing. -/
theorem inner_secondFundamentalForm_circleMap_outward (c : ℂ) (R θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap c R) θ 1 1, R⁻¹ • circleMap 0 R θ⟫_ℝ =
      -(‖deriv (circleMap c R) θ‖ ^ 2 / R) := by
  rw [← inner_secondFundamentalForm_circleMap_inward, inner_neg_right, neg_neg]

/-- **Check: the unit circle, inward.** For `i(θ) = e^{iθ}` and `ν_in = -i(θ)`,
`⟪B_i(1, 1), ν_in⟫ = 1`, agreeing with the value `h(i', i') = 1` of `II = h`. -/
theorem inner_secondFundamentalForm_circleMap_zero_one_inward (θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap 0 1) θ 1 1, -circleMap 0 1 θ⟫_ℝ = 1 := by
  simpa using inner_secondFundamentalForm_circleMap_inward 0 1 θ

/-- **Check: the unit circle, outward.** For `i(θ) = e^{iθ}` and `ν_out = i(θ)`,
`⟪B_i(1, 1), ν_out⟫ = -1`. -/
theorem inner_secondFundamentalForm_circleMap_zero_one_outward (θ : ℝ) :
    ⟪secondFundamentalForm ℝ (circleMap 0 1) θ 1 1, circleMap 0 1 θ⟫_ℝ = -1 := by
  simpa using inner_secondFundamentalForm_circleMap_outward 0 1 θ

end TauCeti
