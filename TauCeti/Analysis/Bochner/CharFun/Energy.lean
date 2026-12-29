/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# Energies of the kernel of a characteristic function

Let `μ`, `ν` and `Λ` be finite measures on a real inner product space, with the characteristic
functions `φ_μ`, `φ_ν` and `φ_Λ`. By Fubini's theorem the kernel `φ_Λ(x - y)` integrated against
`μ ⊗ ν` is the integral of `φ_μ · conj φ_ν` against `Λ`. So the energy of `μ - ν`, the double
integral of the kernel against `(μ - ν) ⊗ (μ - ν)`, is the integral of `‖φ_μ - φ_ν‖²`.

## Main results

* `MeasureTheory.Measure.integral_charFun_sub_prod`: the kernel integrated against `μ ⊗ ν`.
* `MeasureTheory.Measure.integral_norm_charFun_sub_sq`: the energy of `μ - ν`.
-/

public section

open Complex TauCeti
open scoped ComplexConjugate RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] (μ ν Λ : Measure E) [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] [IsFiniteMeasure Λ]

/-- The kernel `φ_Λ(x - y)` integrated against `μ ⊗ ν` is the integral of `φ_μ · conj φ_ν` against
`Λ`, for finite measures `μ`, `ν` and `Λ`. -/
theorem integral_charFun_sub_prod :
    ∫ z, charFun Λ (z.1 - z.2) ∂μ.prod ν = ∫ q, charFun μ q * conj (charFun ν q) ∂Λ := by
  have hint : Integrable (Function.uncurry fun (z : E × E) (q : E) ↦ cexp (⟪q, z.1 - z.2⟫ * I))
      ((μ.prod ν).prod Λ) := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p ↦ ?_)
    simp [Function.uncurry, Complex.norm_exp]
  have hpt (z : E × E) : charFun Λ (z.1 - z.2) = ∫ q, cexp (⟪q, z.1 - z.2⟫ * I) ∂Λ :=
    charFun_apply _
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  beta_reduce
  -- The exponential of the difference is a product of functions of `x` and of `y`.
  rw [charFun_apply, charFun_apply, ← integral_conj, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right, real_inner_comm q, real_inner_comm q]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **The energy of a difference of measures.** For finite measures `μ`, `ν` and `Λ` the integral
of `‖φ_μ - φ_ν‖²` against `Λ` is the double integral of `φ_Λ(x - y)` against
`(μ - ν) ⊗ (μ - ν)`. -/
theorem integral_norm_charFun_sub_sq :
    ((∫ q, ‖charFun μ q - charFun ν q‖ ^ 2 ∂Λ : ℝ) : ℂ) =
      ∫ z, charFun Λ (z.1 - z.2) ∂μ.prod μ + ∫ z, charFun Λ (z.1 - z.2) ∂ν.prod ν -
        (∫ z, charFun Λ (z.1 - z.2) ∂μ.prod ν + ∫ z, charFun Λ (z.1 - z.2) ∂ν.prod μ) := by
  have hpt (q : E) : ((‖charFun μ q - charFun ν q‖ ^ 2 : ℝ) : ℂ) =
      charFun μ q * conj (charFun μ q) + charFun ν q * conj (charFun ν q) -
        (charFun μ q * conj (charFun ν q) + charFun ν q * conj (charFun μ q)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  have h (α β : Measure E) : Integrable (fun q ↦ charFun α q * conj (charFun β q)) Λ :=
    integrable_charFun_mul_conj_charFun α β Λ
  rw [← integral_complex_ofReal]
  simp_rw [hpt, integral_charFun_sub_prod]
  rw [integral_sub (by exact (h μ μ).add (h ν ν)) (by exact (h μ ν).add (h ν μ)),
    integral_add (h μ μ) (h ν ν), integral_add (h μ ν) (h ν μ)]

end MeasureTheory.Measure
