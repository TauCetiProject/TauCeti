/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Integration over a set on a Banach function space

Let `ρ` be a function norm on `μ` and `s` a set. Suppose that `ρ` dominates the integral over `s`,
in the sense that `∫⁻ x in s, g x ∂μ ≤ C ρ(g)` for every class `g ≥ 0` and some constant
`C ≥ 0`. Then every element `f` of the Banach function space `E_ρ(μ) = ρ.space` is integrable on
`s` with `∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ C ‖f‖`, and `f ↦ ∫ x in s, f x ∂μ` is a continuous linear
functional on `E_ρ(μ)` of norm at most `C`.

This domination is axiom (P5) in Bennett and Sharpley's definition of a function norm. For a
Marcinkiewicz norm with a positive gauge it holds on every set of finite measure, and on the whole
space when the gauge is bounded; the resulting functionals detect bounded disjoint sequences that
are not weakly null.

## Main results

* `TauCeti.FunctionNorm.setLIntegral_enorm_le_mul_eNormOf`: the bound
  `∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ C ρ(‖f‖ₑ)`.
* `TauCeti.FunctionNorm.integrableOn_of_setLIntegral_le`: elements of `ρ.space` are integrable
  on `s`.
* `TauCeti.FunctionNorm.exists_strongDual_apply_eq_setIntegral`: integration over `s` is a
  continuous linear functional on `ρ.space` of norm at most `C`.

## References

* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 1,
  Definition 1.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.FunctionNorm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ρ : FunctionNorm μ} {s : Set α}
  {C : ℝ≥0}

/-- If `ρ` dominates the integral over `s` with constant `C`, then
`∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ C ρ(‖f‖ₑ)` for every real class `f`. -/
theorem setLIntegral_enorm_le_mul_eNormOf
    (h : ∀ g : α →ₘ[μ] ℝ≥0∞, ∫⁻ x in s, g x ∂μ ≤ C * ρ g) (f : α →ₘ[μ] ℝ) :
    ∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ C * ρ.eNormOf f := by
  rw [eNormOf_def]
  refine le_of_eq_of_le (lintegral_congr_ae (ae_restrict_of_ae ?_)) (h _)
  filter_upwards [AEEqFun.coeFn_comp _ continuous_eNorm f] with x hx
  rw [hx, Function.comp_apply]

/-- If `ρ` dominates the integral over `s`, then every element of `ρ.space` is integrable on `s`.
-/
theorem integrableOn_of_setLIntegral_le
    (h : ∀ g : α →ₘ[μ] ℝ≥0∞, ∫⁻ x in s, g x ∂μ ≤ C * ρ g) (f : ρ.space) :
    IntegrableOn (f : α →ₘ[μ] ℝ) s μ :=
  ⟨(f : α →ₘ[μ] ℝ).aestronglyMeasurable.restrict,
    (setLIntegral_enorm_le_mul_eNormOf h f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (eNormOf_lt_top f))⟩

/-- If `ρ` dominates the integral over `s` with constant `C`, then integration over `s` is a
continuous linear functional on `ρ.space` of norm at most `C`. -/
theorem exists_strongDual_apply_eq_setIntegral
    (h : ∀ g : α →ₘ[μ] ℝ≥0∞, ∫⁻ x in s, g x ∂μ ≤ C * ρ g) :
    ∃ φ : StrongDual ℝ ρ.space, ‖φ‖ ≤ C ∧
      ∀ f : ρ.space, φ f = ∫ x in s, (f : α →ₘ[μ] ℝ) x ∂μ := by
  have hint := integrableOn_of_setLIntegral_le h
  let L : ρ.space →ₗ[ℝ] ℝ :=
    { toFun f := ∫ x in s, (f : α →ₘ[μ] ℝ) x ∂μ
      map_add' f g := by
        rw [← integral_add (hint f) (hint g)]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [AEEqFun.coeFn_add (f : α →ₘ[μ] ℝ) g] with x hx
        rw [Submodule.coe_add, hx, Pi.add_apply]
      map_smul' c f := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [AEEqFun.coeFn_smul c (f : α →ₘ[μ] ℝ)] with x hx
        rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul] }
  have hbound (f : ρ.space) : ‖L f‖ ≤ C * ‖f‖ := by
    have hle : ‖L f‖ₑ ≤ C * ρ.eNormOf f :=
      (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_enorm_le_mul_eNormOf h f)
    calc ‖L f‖ = (‖L f‖ₑ).toReal := (toReal_eNorm _).symm
      _ ≤ (C * ρ.eNormOf f).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (eNormOf_lt_top f).ne) hle
      _ = C * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, norm_def]
  exact ⟨L.mkContinuous C hbound, L.mkContinuous_norm_le C.coe_nonneg hbound,
    fun f ↦ L.mkContinuous_apply C hbound f⟩

end TauCeti.FunctionNorm
