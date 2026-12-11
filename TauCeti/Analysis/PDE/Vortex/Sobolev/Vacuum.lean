/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Sobolev.Adjoint.Basic
import TauCeti.Analysis.PDE.Vortex.Fredholm
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Vortex.VacuumOperator.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The vacuum operator and its adjoint on `H¹` are isomorphisms

At the vacuum `x₀ = (0, 0, 1/2, 0)` (`TauCeti.Vortex.vacuumField`), the gauge-fixed vortex operator
`L₀` and its formal adjoint `L₀*` satisfy `‖L₀ y‖₂² = ‖∇y‖₂² + ‖y‖₂² / 4`, and the same for `L₀*`,
on Schwartz fields (`TauCeti.Vortex.integral_norm_sq_vacuumOperator`,
`TauCeti.Vortex.integral_norm_sq_vacuumAdjoint`). This file transfers the resulting lower bound
`‖y‖₂ ≤ 2 ‖L₀ y‖₂` to the realizations `H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` at any `L∞` class `a` of the vacuum
(`TauCeti.Vortex.sobolevGaugeFixedOperator`, `TauCeti.Vortex.sobolevGaugeFixedAdjoint`), by
density of test fields in `H¹(ℂ)`:

* `TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq`;
* `TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq`.

So both realizations are injective. The realization of `L₀` is onto, as at every vortex with
`|α| → 1` (`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective`), and the range of `L₀*` is the
orthogonal complement of the values of the kernel of `L₀`
(`TauCeti.Vortex.range_sobolevGaugeFixedAdjoint`), which is now zero. Hence both realizations are
isomorphisms `H¹(ℂ)⁴ ≃ L²(ℂ; ℝ⁴)`:

* `TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`;
* `TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`.

This is the `H¹` form of the invertibility of the vacuum operator, which on tempered distributions
is `TauCeti.Vortex.temperedVacuumOperatorEquiv`. At a vortex of degree `m ≥ 1` neither realization
is invertible: `L_x` has a kernel and `L_x*` a cokernel of real dimension `2m`.

## Main results

* `TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`: the realization of
  `L₀` on `H¹` is invertible.
* `TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`: the realization of
  `L₀*` on `H¹` is invertible.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff SchwartzMap

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- A bound `‖y‖₂² ≤ 4 ‖T y‖₂²` for a bounded operator `T` on `H¹(ℂ)⁴` holds everywhere once it
holds on fields of test functions. -/
private theorem norm_sobolevFieldValues_sq_le_four_mul_of_testFunction
    (T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    (hT : ∀ φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ),
      ‖sobolevFieldValues (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2 ≤
        4 * ‖T (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖T y‖ ^ 2 := by
  -- Both sides are continuous in `y`, and test fields are dense in `H¹(ℂ)⁴`.
  refine (DenseRange.piMap fun _ : Fin 4 ↦
    W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) (by norm_num)).induction_on
      (p := fun y ↦ ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖T y‖ ^ 2) y
      (isClosed_le (sobolevFieldValues.continuous.norm.pow 2)
        (continuous_const.mul (T.continuous.norm.pow 2))) fun φ ↦ ?_
  have hmap : Pi.map (fun _ ↦ ⇑(W1p.ofTestFunctionₗ (volume : Measure ℂ) ⊤ 2)) φ =
      fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j) :=
    funext fun j ↦ Pi.map_apply _ _ j
  rw [hmap]
  exact hT φ

/-- A field of test functions, as a Schwartz field. -/
private def testSchwartzField (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  (hasCompactSupport_testField φ).toSchwartzMap (contDiff_testField φ)

private theorem coe_testSchwartzField (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    ⇑(testSchwartzField φ) = testField φ :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- The squared `L²` norm of a field of test functions is the integral of its squared norm. -/
private theorem norm_sobolevFieldValues_ofTestFunctionₗ_sq (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    ‖sobolevFieldValues (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2 =
      ∫ z, ‖testSchwartzField φ z‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq (sobolevFieldValues_ofTestFunctionₗ_ae φ),
    coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ]

/-- **The vacuum lower bound for `L₀` on `H¹`.** At an `L∞` class `a` of the vacuum,
`‖y‖²_{L²} ≤ 4 ‖L₀ y‖²_{L²}` for every `y ∈ H¹(ℂ)⁴`. -/
theorem norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq
    (ha : a =ᵐ[μ⊤] vacuumField) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖sobolevGaugeFixedOperator a y‖ ^ 2 := by
  refine norm_sobolevFieldValues_sq_le_four_mul_of_testFunction _ (fun φ ↦ ?_) y
  rw [norm_sobolevFieldValues_ofTestFunctionₗ_sq,
    Lp.norm_sq_eq_integral_of_ae_eq (sobolevGaugeFixedOperator_ae_eq_gaugeFixedOperator ha
      ((contDiff_testField φ).of_le (by simp)) (value_ofTestFunctionₗ_ae_eq_testField φ)),
    ← coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ, gaugeFixedOperator_vacuumField]
  exact integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator (μ := volume) _

/-- **The vacuum lower bound for `L₀*` on `H¹`.** At an `L∞` class `a` of the vacuum,
`‖η‖²_{L²} ≤ 4 ‖L₀* η‖²_{L²}` for every `η ∈ H¹(ℂ)⁴`. -/
theorem norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq
    (ha : a =ᵐ[μ⊤] vacuumField) (η : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues η‖ ^ 2 ≤ 4 * ‖sobolevGaugeFixedAdjoint a η‖ ^ 2 := by
  refine norm_sobolevFieldValues_sq_le_four_mul_of_testFunction _ (fun φ ↦ ?_) η
  rw [norm_sobolevFieldValues_ofTestFunctionₗ_sq,
    Lp.norm_sq_eq_integral_of_ae_eq (sobolevGaugeFixedAdjoint_ae_eq_gaugeFixedAdjoint ha
      ((contDiff_testField φ).of_le (by simp)) (value_ofTestFunctionₗ_ae_eq_testField φ)),
    ← coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ, gaugeFixedAdjoint_vacuumField]
  exact integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint (μ := volume) _

/-- A bounded operator on `H¹(ℂ)⁴` bounded below by the `L²` norm is injective. -/
private theorem injective_of_norm_sobolevFieldValues_sq_le
    {T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hT : ∀ y, ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖T y‖ ^ 2) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ sobolevFieldValues_injective ?_
  have h := hT y
  rw [hy, norm_zero] at h
  rw [map_zero, ← norm_eq_zero]
  nlinarith [norm_nonneg (sobolevFieldValues y)]

/-- **The realization of `L₀` on `H¹` is injective** at an `L∞` class of the vacuum. -/
theorem injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    Function.Injective (sobolevGaugeFixedOperator a) :=
  injective_of_norm_sobolevFieldValues_sq_le
    (norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq ha)

/-- **The realization of `L₀*` on `H¹` is injective** at an `L∞` class of the vacuum. -/
theorem injective_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    Function.Injective (sobolevGaugeFixedAdjoint a) :=
  injective_of_norm_sobolevFieldValues_sq_le
    (norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq ha)

/-- The section `α = 2 (p + i q)` of the vacuum has modulus one at infinity: `4 (p² + q²) = 1` at
`(p, q) = (1/2, 0)`. -/
theorem tendsto_normSq_vacuumField :
    Tendsto (fun z ↦ 4 * (vacuumField z 2 ^ 2 + vacuumField z 3 ^ 2)) (cocompact ℂ) (𝓝 1) := by
  have h (z : ℂ) : 4 * (vacuumField z 2 ^ 2 + vacuumField z 3 ^ 2) = 1 := by
    simp [vacuumField_apply]
    norm_num
  simp_rw [h]
  exact tendsto_const_nhds

/-- The covariant derivative of the section of the vacuum vanishes. -/
@[simp]
theorem covariantDerivative_vacuumField (z v : ℂ) : covariantDerivative vacuumField z v = 0 := by
  have hs : sectionValue vacuumField = fun _ ↦ 1 := funext sectionValue_vacuumField
  simp [covariantDerivative_apply, hs, vacuumField_apply]

/-- **The realization of `L₀` on `H¹` is invertible** at an `L∞` class `a` of the vacuum: it is an
isomorphism `H¹(ℂ)⁴ ≃ L²(ℂ; ℝ⁴)`. It is injective by the vacuum lower bound, and onto as at every
vortex with `|α| → 1`. -/
theorem isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    (sobolevGaugeFixedOperator a).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha,
      sobolevGaugeFixedOperator_surjective contDiff_vacuumField equation_vacuumField
        tendsto_normSq_vacuumField ha⟩

/-- **The realization of `L₀*` on `H¹` is invertible** at an `L∞` class `a` of the vacuum: it is
an isomorphism `H¹(ℂ)⁴ ≃ L²(ℂ; ℝ⁴)`. It is injective by the vacuum lower bound, and its range is
the orthogonal complement of the values of the kernel of `L₀`, which is zero. -/
theorem isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    (sobolevGaugeFixedAdjoint a).IsInvertible := by
  refine ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨injective_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField ha, LinearMap.range_eq_top.1 ?_⟩
  rw [range_sobolevGaugeFixedAdjoint contDiff_vacuumField equation_vacuumField
      tendsto_normSq_vacuumField ha,
    LinearMap.ker_eq_bot.2 (injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha),
    Submodule.map_bot, Submodule.bot_orthogonal_eq_top]

end TauCeti.Vortex
