/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Energies of the kernel of a characteristic function

Let `μ`, `ν` and `Λ` be finite measures on a real inner product space, with the characteristic
functions `φ_μ`, `φ_ν` and `φ_Λ`. By Fubini's theorem the kernel `φ_Λ(x - y)` integrated against
`μ ⊗ ν` is the integral of `φ_μ · conj φ_ν` against `Λ`. So the energy of `μ - ν`, the double
integral of the kernel against `(μ - ν) ⊗ (μ - ν)`, is the integral of `‖φ_μ - φ_ν‖²`.

## Main results

* `TauCeti.integral_charFun_sub_prod`: the kernel integrated against `μ ⊗ ν`.
* `TauCeti.integral_norm_charFun_sub_sq`: the energy of `μ - ν`.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] (μ ν Λ : Measure E) [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] [IsFiniteMeasure Λ]

/-- The kernel `φ_Λ(x - y)` integrated against `μ ⊗ ν` is the integral of `φ_μ · conj φ_ν` against
`Λ`, for finite measures `μ`, `ν` and `Λ`. -/
theorem integral_charFun_sub_prod :
    ∫ z, charFun Λ (z.1 - z.2) ∂μ.prod ν = ∫ q, charFun μ q * conj (charFun ν q) ∂Λ := by
  let e (z : E × E) (q : E) : ℂ := cexp (⟪z.1, q⟫ * I) * cexp (⟪z.2, -q⟫ * I)
  have hpt (z : E × E) : charFun Λ (z.1 - z.2) = ∫ q, e z q ∂Λ := by
    rw [charFun_apply]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    simp only [e, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, inner_neg_right, real_inner_comm q z.1, real_inner_comm q z.2]
    push_cast
    ring
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod Λ) := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p ↦ ?_)
    simp [e, Function.uncurry, Complex.norm_exp]
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [e]
  rw [integral_prod_mul (fun x : E ↦ cexp (⟪x, q⟫ * I)) (fun y : E ↦ cexp (⟪y, -q⟫ * I)),
    ← charFun_apply, ← charFun_apply, charFun_neg]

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

end TauCeti
