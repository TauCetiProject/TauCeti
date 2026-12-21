/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialMajorant
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The smooth maximal function

For `φ : E → 𝕜` on a real vector space `E` of dimension `n = Module.finrank ℝ E` with measure `μ`,
the **smooth maximal function** of `f : E → F` is `M_φ f(x) = ⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`, where
`φ_t(y) = (t ^ n)⁻¹ • φ (t⁻¹ • y)`. See Grafakos (*Modern Fourier Analysis*, §6.4) and Stein
(*Harmonic Analysis*, Ch. III).

## Main declarations

* `TauCeti.smoothMaximalFunction`: the smooth maximal function `M_φ f`.
* `TauCeti.smoothMaximalFunction_le_lintegral_mul_uncenteredMaximalFunction`: radial majorant bound.
* `TauCeti.smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul`: `L¹`-dilation equivariance.
-/

public section

namespace TauCeti

open MeasureTheory Module Set ContinuousLinearMap
open scoped ENNReal Convolution

section Basic

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The smooth maximal function of `f` with respect to `φ` and `μ`: `⨆ t > 0, ‖(φ_t ⋆ f) x‖ₑ`. -/
noncomputable def smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ

/-- Unfolding lemma for `TauCeti.smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x = ⨆ (t : ℝ) (_ : 0 < t),
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := (rfl)

/-- At every scale `t > 0`, the dilated convolution is bounded by `smoothMaximalFunction`. -/
theorem eNorm_convolution_le_smoothMaximalFunction (μ : Measure E) (φ : E → 𝕜) (f : E → F)
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤
      smoothMaximalFunction μ φ f x := le_iSup₂_of_le t ht le_rfl

/-- To bound `smoothMaximalFunction μ φ f x`, bound the dilated convolution at every `t > 0`. -/
theorem smoothMaximalFunction_le {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t →
      ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ ≤ a) :
    smoothMaximalFunction μ φ f x ≤ a := iSup₂_le h

/-- `smoothMaximalFunction μ φ f x` exceeds `a` iff some dilated convolution at `t > 0` does. -/
theorem lt_smoothMaximalFunction_iff {μ : Measure E} {φ : E → 𝕜} {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < smoothMaximalFunction μ φ f x ↔ ∃ t : ℝ, 0 < t ∧
      a < ‖((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ₑ := by
  simp only [smoothMaximalFunction, lt_iSup_iff, exists_prop]

/-- The smooth maximal function of the zero map is zero. -/
@[simp] theorem smoothMaximalFunction_zero (μ : Measure E) (φ : E → 𝕜) (x : E) :
    smoothMaximalFunction μ φ (0 : E → F) x = 0 := by simp [smoothMaximalFunction]

/-- Negating `f` leaves its smooth maximal function unchanged. -/
@[simp] theorem smoothMaximalFunction_neg (μ : Measure E) (φ : E → 𝕜) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ (-f) x = smoothMaximalFunction μ φ f x := by
  simp [smoothMaximalFunction, convolution_def, integral_neg]

/-- Scalar multiplication pulls out of `smoothMaximalFunction` as `‖c‖ₑ`. -/
@[simp] theorem smoothMaximalFunction_const_smul (μ : Measure E) (φ : E → 𝕜) (c : 𝕜) (f : E → F)
    (x : E) : smoothMaximalFunction μ φ (c • f) x = ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  have : SMulCommClass ℝ 𝕜 F := ⟨fun r a v =>
    (map_real_smul (DistribSMul.toAddMonoidHom F a) (continuous_const_smul a) r v).symm⟩
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  simpa [eNorm_smul] using congrArg (‖· x‖ₑ) (convolution_smul (L := lsmul 𝕜 𝕜) (μ := μ)
    (f := fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) (g := f) (y := c))

/-- A.e.-equal functions have equal smooth maximal functions under left- and neg-invariant `μ`. -/
theorem smoothMaximalFunction_congr_ae {μ : Measure E} [MeasurableAdd E] [MeasurableNeg E]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {φ : E → 𝕜} {f g : E → F} (h : f =ᵐ[μ] g) (x : E) :
    smoothMaximalFunction μ φ f x = smoothMaximalFunction μ φ g x := by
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
`M_φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * M_u f x` for a.e.-measurable `‖f‖ₑ`. -/
theorem smoothMaximalFunction_le_lintegral_mul_uncenteredMaximalFunction {φ : E → 𝕜}
    {ρ : ℝ → ℝ≥0∞} (hρ : AntitoneOn ρ (Ici 0)) (hφ : ∀ᵐ y ∂μ, ‖φ y‖ₑ ≤ ρ ‖y‖) {f : E → F}
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    smoothMaximalFunction μ φ f x ≤ (∫⁻ y, ρ ‖y‖ ∂μ) * uncenteredMaximalFunction μ f x :=
  iSup₂_le fun t _ => by
    rw [convolution_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq_of_le (lintegral_congr fun _ =>
      by rw [lsmul_apply, eNorm_smul])
      (lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_mul_le hρ hφ hf x t))

/-- **`L¹`-dilation equivariance:** `M_φ (f_s) x = (s ^ n)⁻¹ * M_φ f (s⁻¹ • x)` for `s > 0`. -/
theorem smoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (φ : E → 𝕜) (f : E → F) {s : ℝ}
    (hs : 0 < s) (x : E) :
    smoothMaximalFunction μ φ (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * smoothMaximalFunction μ φ f (s⁻¹ • x) := by
  have : SMulCommClass ℝ 𝕜 F := ⟨fun r a v =>
    (map_real_smul (DistribSMul.toAddMonoidHom F a) (continuous_const_smul a) r v).symm⟩
  have : IsScalarTower ℝ 𝕜 F := ⟨fun r a v => map_real_smul
    (AddMonoidHom.mk' (· • v) fun _ _ => add_smul _ _ _) (continuous_id.smul continuous_const) r a⟩
  have hsn : 0 < s ^ finrank ℝ E := pow_pos hs _
  have hconv : ∀ t > 0, ((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ]
      (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y))) x = (s ^ finrank ℝ E)⁻¹ •
        ((fun y => ((t / s) ^ finrank ℝ E)⁻¹ • φ ((t / s)⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f)
          (s⁻¹ • x) := by
    intro t ht; simp only [convolution_def, lsmul_apply]
    have hsub := Measure.integral_comp_smul (μ := μ) (fun y =>
      ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) • ((s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (x - y)))) s
    rw [abs_of_pos (inv_pos.mpr hsn)] at hsub
    rw [← smul_inv_smul₀ hsn.ne' (∫ y, _ ∂μ), ← hsub, ← integral_smul, ← integral_smul]
    congr 1 with u
    have harg : t⁻¹ • (s • u) = (t / s)⁻¹ • u := by rw [smul_smul]; congr 1; field_simp
    have hcoeff : s ^ finrank ℝ E * (t ^ finrank ℝ E)⁻¹ * (s ^ finrank ℝ E)⁻¹ =
        (s ^ finrank ℝ E)⁻¹ * ((t / s) ^ finrank ℝ E)⁻¹ := by rw [div_pow]; field_simp
    rw [smul_sub, inv_smul_smul₀ hs.ne', harg, smul_assoc, smul_assoc,
      ← smul_comm (s ^ finrank ℝ E)⁻¹, smul_smul, smul_smul, smul_smul, hcoeff]
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun r hr => ?_)
  · rw [hconv t ht, eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
    exact le_iSup₂_of_le (t / s) (div_pos ht hs) le_rfl
  · refine le_iSup₂_of_le (s * r) (mul_pos hs hr) ?_
    rw [hconv (s * r) (mul_pos hs hr), mul_div_cancel_left₀ r hs.ne', eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]

end Haar
end TauCeti
