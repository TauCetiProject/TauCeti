/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The constant kernel is the projection onto the constants

For a probability measure `μ`, the constant function `1` is a unit vector of `L²(μ)`, and the
kernel `(x, y) ↦ 1 · conj 1`, which is the constant `1` of `L²(μ ⊗ μ)`
(`TauCeti.Examples.constKernel_eq_const`), has as integral operator the orthogonal projection onto
the constants (`TauCeti.Examples.integralOperatorL2_constKernel`), with Hilbert–Schmidt norm
`‖T_1‖₂ = 1 = ‖1‖_{L²(μ ⊗ μ)}`
(`TauCeti.Examples.schattenGauge_two_integralOperatorL2_constKernel`).
On `[0, 1]` with Lebesgue measure this gives
`TauCeti.Examples.integralOperatorL2_constKernel_volume_restrict_Icc_zero_one` and
`TauCeti.Examples.schattenGauge_two_integralOperatorL2_constKernel_volume_restrict_Icc_zero_one`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

variable (𝕜) in
/-- The constant kernel `(x, y) ↦ 1 · conj 1` in `L²(μ ⊗ μ)`. -/
def constKernel : Lp 𝕜 2 (μ.prod μ) := Lp.prodMul (Lp.const 2 μ 1) (star (Lp.const 2 μ 1))

/-- The constant kernel is the constant `1` of `L²(μ ⊗ μ)`. -/
theorem constKernel_eq_const : constKernel 𝕜 μ = Lp.const 2 (μ.prod μ) 1 := by
  rw [constKernel, ← indicatorConstLp_univ, Lp.star_indicatorConstLp, star_one,
    Lp.prodMul_indicatorConstLp, one_mul]
  simp only [univ_prod_univ, indicatorConstLp_univ]

/-- `‖1‖_{L²(μ ⊗ μ)} = 1`. -/
theorem norm_constKernel : ‖constKernel 𝕜 μ‖ = 1 := by
  rw [constKernel, Lp.norm_prodMul, norm_star, Lp.norm_const_of_isProbabilityMeasure two_ne_zero,
    norm_one, one_mul]

/-- **The constant kernel is the projection onto the constants.** -/
theorem integralOperatorL2_constKernel :
    integralOperatorL2 μ μ (constKernel 𝕜 μ) =
      (LinearMap.range (Lp.constₗ 2 μ 𝕜 : 𝕜 →ₗ[𝕜] Lp 𝕜 2 μ)).starProjection := by
  ext1 f
  rw [constKernel, integralOperatorL2_prodMul_star, InnerProductSpace.rankOne_apply,
    Measure.starProjection_range_constₗ, L2.inner_const_one, average_eq_integral,
    ← Lp.constₗ_apply 2 μ 𝕜, ← Lp.constₗ_apply 2 μ 𝕜, ← map_smul, smul_eq_mul, mul_one]

/-- **Hilbert–Schmidt norm of the constant kernel.** `‖T_1‖₂ = 1 = ‖1‖_{L²(μ ⊗ μ)}`. -/
theorem schattenGauge_two_integralOperatorL2_constKernel :
    schattenGauge 2 (integralOperatorL2 μ μ (constKernel 𝕜 μ)) = 1 := by
  rw [schattenGauge_two_integralOperatorL2, ← ofReal_norm, norm_constKernel, ENNReal.ofReal_one]

/-- **The constant kernel on `[0, 1]`.** For Lebesgue measure on `[0, 1]`, the integral operator
of the constant kernel `1` is the projection onto the constants. -/
theorem integralOperatorL2_constKernel_volume_restrict_Icc_zero_one :
    integralOperatorL2 _ _ (constKernel 𝕜 (volume.restrict (Icc (0 : ℝ) 1))) =
      (LinearMap.range
        (Lp.constₗ 2 (volume.restrict (Icc (0 : ℝ) 1)) 𝕜 : 𝕜 →ₗ[𝕜] Lp 𝕜 2 _)).starProjection :=
  integralOperatorL2_constKernel _

/-- **Hilbert–Schmidt norm of the constant kernel on `[0, 1]`.** For Lebesgue measure on
`[0, 1]`, the integral operator of the constant kernel `1` has Hilbert–Schmidt norm `1`. -/
theorem schattenGauge_two_integralOperatorL2_constKernel_volume_restrict_Icc_zero_one :
    schattenGauge 2 (integralOperatorL2 _ _ (constKernel 𝕜 (volume.restrict (Icc (0 : ℝ) 1)))) =
      1 :=
  schattenGauge_two_integralOperatorL2_constKernel _

end TauCeti.Examples
