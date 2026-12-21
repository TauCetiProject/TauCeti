/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialMajorant
import TauCeti.Analysis.Convolution.Dilation
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The smooth maximal function

For `φ : E → 𝕜` on a real vector space `E` of dimension `n = Module.finrank ℝ E` with measure `μ`,
the **smooth maximal function** of `f : E → F` is `M_φ f(x) = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`, where
`φ_t(y) = (t ^ n)⁻¹ • φ (t⁻¹ • y)`. See Grafakos (*Modern Fourier Analysis*, §6.4) and Stein
(*Harmonic Analysis*, Ch. III).

## Main declarations

* `MeasureTheory.Measure.smoothMaximalFunction`: the smooth maximal function `M_φ f`.
* `MeasureTheory.Measure.smoothMaximalFunction_le_lintegral_mul_uncenteredMaximalFunction`:
  radial majorant bound.
* `MeasureTheory.Measure.smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`:
  `L¹`-dilation equivariance.
-/

public section

open TauCeti Module Set ContinuousLinearMap
open scoped ENNReal Convolution

namespace MeasureTheory.Measure

section Basic

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The smooth maximal function of `f` with respect to `φ` and `μ`: `⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`. -/
noncomputable def smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ

/-- Unfolding lemma for `MeasureTheory.Measure.smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    μ.smoothMaximalFunction φ f x = ⨆ (t : ℝ) (_ : 0 < t),
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := (rfl)

/-- At every scale `t > 0`, the extended norm of the dilated convolution is bounded by
`μ.smoothMaximalFunction φ f x`. -/
theorem eNorm_convolution_le_smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F)
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤
      μ.smoothMaximalFunction φ f x := le_iSup₂_of_le t ht le_rfl

/-- To bound `μ.smoothMaximalFunction φ f x`, bound the extended norm of the dilated convolution
at every `t > 0`. -/
theorem smoothMaximalFunction_le {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t →
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ a) :
    μ.smoothMaximalFunction φ f x ≤ a := iSup₂_le h

/-- `μ.smoothMaximalFunction φ f x` exceeds `a` iff the extended norm of the dilated convolution
exceeds `a` at some `t > 0`. -/
theorem lt_smoothMaximalFunction_iff {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < μ.smoothMaximalFunction φ f x ↔ ∃ t : ℝ, 0 < t ∧
      a < ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := by
  simp only [smoothMaximalFunction, lt_iSup_iff, exists_prop]

/-- The smooth maximal function of the zero map is zero. -/
@[simp] theorem smoothMaximalFunction_zero (μ : Measure E) (φ : E → 𝕜) (x : E) :
    μ.smoothMaximalFunction φ (0 : E → F) x = 0 := by simp [smoothMaximalFunction]

/-- Negating `f` leaves its smooth maximal function unchanged. -/
@[simp] theorem smoothMaximalFunction_neg (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    μ.smoothMaximalFunction φ (-f) x = μ.smoothMaximalFunction φ f x := by
  simp [smoothMaximalFunction, convolution_def, integral_neg]

/-- Scalar multiplication pulls out of `smoothMaximalFunction` as `‖c‖ₑ`. -/
@[simp] theorem smoothMaximalFunction_const_smul (μ : Measure E) (φ : E → 𝕜) (c : 𝕜) (f : E → F)
    (x : E) : μ.smoothMaximalFunction φ (c • f) x = ‖c‖ₑ * μ.smoothMaximalFunction φ f x := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  simpa [eNorm_smul] using congrArg (‖· x‖ₑ) (convolution_smul (L := lsmul 𝕜 𝕜) (μ := μ)
    (f := fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) (g := f) (y := c))

/-- A.e.-equal functions have equal smooth maximal functions under left- and neg-invariant `μ`. -/
theorem smoothMaximalFunction_congr_ae {μ : Measure E} [MeasurableAdd E] [MeasurableNeg E]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {φ : E → 𝕜} {f g : E → F} (h : f =ᵐ[μ] g) (x : E) :
    μ.smoothMaximalFunction φ f x = μ.smoothMaximalFunction φ g x := by
  simp only [smoothMaximalFunction, convolution_def]
  refine iSup_congr fun t => iSup_congr fun _ => congrArg (‖·‖ₑ) (integral_congr_ae ?_)
  exact ((Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae h).mono fun y hy => by
    dsimp only; rw [hy]

end Basic

section Haar

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- **Radial majorant bound:** if `ρ` is antitone on `[0, ∞)` and `‖φ y‖ₑ ≤ ρ ‖y‖` a.e., then
`μ.smoothMaximalFunction φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x` for
a.e.-measurable `‖f‖ₑ`, obtained by taking the supremum over `t > 0` in
`TauCeti.eNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_le`. -/
theorem smoothMaximalFunction_le_lintegral_mul_uncenteredMaximalFunction {φ : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ₑ ≤ ρ ‖y‖) {f : E → F}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    μ.smoothMaximalFunction φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x :=
  iSup₂_le fun t _ => eNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_le hρ hφ hf x t

/-- **`L¹`-dilation equivariance:** `M_φ (f_s) x = (s ^ n)⁻¹ * M_φ f (s⁻¹ • x)` for `s > 0`. -/
theorem smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (φ : E → 𝕜) (f : E → F) {s : ℝ}
    (hs : 0 < s) (x : E) :
    μ.smoothMaximalFunction φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * μ.smoothMaximalFunction φ f (s⁻¹ • x) := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun r hr => ?_)
  · rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs t x, eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]
    exact le_iSup₂_of_le (t / s) (div_pos ht hs) le_rfl
  · refine le_iSup₂_of_le (s * r) (mul_pos hs hr) ?_
    rw [convolution_inv_pow_finrank_smul_comp_inv_smul φ f hs (s * r) x,
      mul_div_cancel_left₀ r hs.ne', eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]

end Haar
end MeasureTheory.Measure
