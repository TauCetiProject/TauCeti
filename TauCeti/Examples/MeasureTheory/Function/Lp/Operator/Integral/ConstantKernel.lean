/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The constant kernel is the projection onto the constants

A Check of SchattenClassesAndSchurMultipliers §2.1. For a probability measure `μ`, the constant
function `1` is a unit vector of `L²(μ)` (`TauCeti.Examples.norm_constOne`), and the kernel
`(x, y) ↦ 1 · conj 1`, almost everywhere the constant `1` (`TauCeti.Examples.coeFn_constKernel`),
has as integral operator the orthogonal projection onto the constants
(`TauCeti.Examples.integralOperatorL2_constKernel`), with Hilbert–Schmidt norm
`‖T_1‖₂ = 1 = ‖1‖_{L²(μ ⊗ μ)}`
(`TauCeti.Examples.schattenGauge_two_integralOperatorL2_constKernel`).
On `[0, 1]` with Lebesgue measure this is the roadmap's Check
(`TauCeti.Examples.integralOperatorL2_constKernel_unitInterval`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

variable (𝕜) in
/-- The constant function `1` in `L²(μ)`. -/
def constOne : Lp 𝕜 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) 1

/-- For a probability measure, the constant function `1` is a unit vector of `L²(μ)`. -/
theorem norm_constOne : ‖constOne 𝕜 μ‖ = 1 := by
  rw [constOne, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
    probReal_univ, Real.one_rpow]

variable (𝕜) in
/-- The constant kernel `(x, y) ↦ 1 · conj 1` in `L²(μ ⊗ μ)`. -/
def constKernel : Lp 𝕜 2 (μ.prod μ) := Lp.prodMul (constOne 𝕜 μ) (star (constOne 𝕜 μ))

/-- The constant kernel is almost everywhere `1`. -/
theorem coeFn_constKernel : constKernel 𝕜 μ =ᵐ[μ.prod μ] fun _ ↦ 1 := by
  have h₁ : ∀ᵐ x ∂μ, constOne 𝕜 μ x = 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ univ) (c := (1 : 𝕜))] with x hx
    rw [constOne, hx, indicator_univ]
  have h₂ : ∀ᵐ y ∂μ, (⇑(star (constOne 𝕜 μ))) y = 1 := by
    filter_upwards [Lp.coeFn_star (constOne 𝕜 μ), h₁] with y hy h
    rw [hy, Pi.star_apply, h, star_one]
  filter_upwards [Lp.coeFn_prodMul (constOne 𝕜 μ) (star (constOne 𝕜 μ)),
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h₁,
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h₂] with p hp h h'
  rw [constKernel, hp, h, h', one_mul]

/-- `‖1‖_{L²(μ ⊗ μ)} = 1`. -/
theorem norm_constKernel : ‖constKernel 𝕜 μ‖ = 1 := by
  rw [constKernel, Lp.norm_prodMul, norm_star, norm_constOne, one_mul]

/-- **The constant kernel is the projection onto the constants.** -/
theorem integralOperatorL2_constKernel :
    integralOperatorL2 μ μ (constKernel 𝕜 μ) =
      (𝕜 ∙ constOne 𝕜 μ).starProjection := by
  ext1 f
  rw [constKernel, integralOperatorL2_prodMul_star, InnerProductSpace.rankOne_apply,
    Submodule.starProjection_unit_singleton 𝕜 (norm_constOne μ)]

/-- **Check: the constant kernel.** `‖T_1‖₂ = 1 = ‖1‖_{L²(μ ⊗ μ)}`. -/
theorem schattenGauge_two_integralOperatorL2_constKernel :
    schattenGauge 2 (integralOperatorL2 μ μ (constKernel 𝕜 μ)) = 1 := by
  rw [schattenGauge_two_integralOperatorL2, ← ofReal_norm, norm_constKernel, ENNReal.ofReal_one]

/-- **Check: the constant kernel on `[0, 1]`.** For Lebesgue measure on `[0, 1]`, the integral
operator of the constant kernel `1` is the projection onto the constants and has Hilbert–Schmidt
norm `1`. -/
theorem integralOperatorL2_constKernel_unitInterval :
    integralOperatorL2 _ _ (constKernel 𝕜 (volume.restrict (Icc (0 : ℝ) 1))) =
        (𝕜 ∙ constOne 𝕜 (volume.restrict (Icc (0 : ℝ) 1))).starProjection ∧
      schattenGauge 2 (integralOperatorL2 _ _ (constKernel 𝕜 (volume.restrict (Icc (0 : ℝ) 1)))) =
        1 :=
  ⟨integralOperatorL2_constKernel _, schattenGauge_two_integralOperatorL2_constKernel _⟩

end TauCeti.Examples
