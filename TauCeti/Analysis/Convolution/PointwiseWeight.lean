/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Convolutions multiplied by a pointwise weight

Let `κ` be a scalar kernel, `h` a function bounded by `M` and `v` a function used as a weight. If
`v` varies slowly at the scale of `κ`, the weight can be moved inside the convolution `κ ⋆ h`. The
cost is measured by the translation differences of `v`: for `1 ≤ p < ∞`,

`‖v (κ ⋆ h)‖_p ≤ ‖κ‖₁ ‖v h‖_p + M ∫ |κ(z)| ‖v(· - z) - v‖_p dz`

(`MeasureTheory.eLpNorm_norm_mul_norm_convolution_le`). The size of `v` enters only through the
product `v h`. The proof is Minkowski's integral inequality and the triangle inequality
`‖v(x)‖ ≤ ‖v(x - z)‖ + ‖v(x - z) - v(x)‖`.
-/

public section

open ContinuousLinearMap
open scoped ENNReal Convolution

namespace MeasureTheory

variable {𝕜 G F H : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup F] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace 𝕜 H]
  {κ : G → 𝕜} {h : G → H} {v : G → F} {M : ℝ}

omit [MeasurableNeg G] [SFinite μ] [NormedSpace ℝ H] in
/-- Moving the weight `v` from `x` to `x - z` in the product with a translate of a function `h`
bounded by `M`. -/
private theorem eLpNorm_norm_mul_norm_comp_sub_le (hh : AEStronglyMeasurable h μ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ y ∂μ, ‖h y‖ ≤ M) (hv : AEStronglyMeasurable v μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (z : G) :
    eLpNorm (fun x ↦ ‖v x‖ * ‖h (x - z)‖) p μ ≤ eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) p μ +
      ENNReal.ofReal M * eLpNorm (fun x ↦ v (x - z) - v x) p μ := by
  have hshift : MeasurePreserving (fun x ↦ x - z) μ μ := measurePreserving_sub_right μ z
  have hvz : AEStronglyMeasurable (fun x ↦ v (x - z)) μ := hv.comp_measurePreserving hshift
  have hhz : AEStronglyMeasurable (fun x ↦ h (x - z)) μ := hh.comp_measurePreserving hshift
  have h₁ : eLpNorm (fun x ↦ ‖v x‖ * ‖h (x - z)‖) p μ ≤
      eLpNorm (fun x ↦ ‖v (x - z)‖ * ‖h (x - z)‖) p μ +
        eLpNorm (fun x ↦ M * ‖v (x - z) - v x‖) p μ := by
    refine (eLpNorm_mono_ae_real (hv.norm.mul hhz.norm) ?_).trans (eLpNorm_add_le hp)
    filter_upwards [hshift.quasiMeasurePreserving.ae hM] with x hx
    rw [Pi.mul_apply, Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have h₂ : ‖v x‖ ≤ ‖v (x - z)‖ + ‖v (x - z) - v x‖ := by
      linarith [norm_sub_norm_le (v x) (v (x - z)), norm_sub_rev (v x) (v (x - z))]
    nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg (h (x - z))),
      mul_le_mul_of_nonneg_left hx (norm_nonneg (v (x - z) - v x))]
  have h₃ : eLpNorm (fun x ↦ ‖v (x - z)‖ * ‖h (x - z)‖) p μ =
      eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) p μ :=
    eLpNorm_comp_measurePreserving (hv.norm.mul hh.norm) hshift
  refine h₁.trans_eq ?_
  rw [h₃, ← Real.eNorm_of_nonneg hM0, ← eLpNorm_norm (fun x ↦ v (x - z) - v x) (hvz.sub hv)]
  exact congrArg _ (eLpNorm_const_smul M (fun x ↦ ‖v (x - z) - v x‖) p μ)

/-- **A convolution with a bounded function, multiplied by a pointwise weight.** If `‖h‖ ≤ M`
almost everywhere, then for `1 ≤ p < ∞`,
`‖v (κ ⋆ h)‖_p ≤ ‖κ‖₁ ‖v h‖_p + M ∫ |κ(z)| ‖v(· - z) - v‖_p dz`. -/
theorem eLpNorm_norm_mul_norm_convolution_le (hκ : AEStronglyMeasurable κ μ)
    (hh : AEStronglyMeasurable h μ) (hM : ∀ᵐ y ∂μ, ‖h y‖ ≤ M) (hv : AEStronglyMeasurable v μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun x ↦ ‖v x‖ * ‖(κ ⋆[lsmul 𝕜 𝕜, μ] h) x‖) p μ ≤
      (∫⁻ z, ‖κ z‖ₑ ∂μ) * eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) p μ +
        ENNReal.ofReal M * ∫⁻ z, ‖κ z‖ₑ * eLpNorm (fun x ↦ v (x - z) - v x) p μ ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM.exists.choose_spec
  -- Move the weight inside the integral and use Minkowski's integral inequality.
  have hmink : eLpNorm (fun x ↦ ‖v x‖ * ‖(κ ⋆[lsmul 𝕜 𝕜, μ] h) x‖) p μ ≤
      ∫⁻ z, eLpNorm (fun x ↦ ‖κ z‖ * (‖v x‖ * ‖h (x - z)‖)) p μ ∂μ := by
    refine (eLpNorm_mono_real (hv.norm.mul (hκ.convolution _ hh).norm) fun x ↦ ?_).trans
      (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
        (F := fun x z ↦ ‖κ z‖ * (‖v x‖ * ‖h (x - z)‖)) ?_ hp hp')
    · simp only [mul_left_comm _ ‖v x‖]
      rw [Pi.mul_apply, Real.norm_of_nonneg (by positivity), convolution_def, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (norm_nonneg _)
      simp only [lsmul_apply, norm_smul]
    · exact hκ.norm.comp_snd.mul (hv.norm.comp_fst.mul (hh.norm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)))
  -- For each `z`, move the weight from `x` to `x - z`.
  have hz (z : G) : eLpNorm (fun x ↦ ‖κ z‖ * (‖v x‖ * ‖h (x - z)‖)) p μ ≤
      ‖κ z‖ₑ * eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) p μ +
        ENNReal.ofReal M * (‖κ z‖ₑ * eLpNorm (fun x ↦ v (x - z) - v x) p μ) := by
    calc eLpNorm (fun x ↦ ‖κ z‖ * (‖v x‖ * ‖h (x - z)‖)) p μ
        = ‖κ z‖ₑ * eLpNorm (fun x ↦ ‖v x‖ * ‖h (x - z)‖) p μ := by
          rw [← eNorm_norm (κ z)]
          exact eLpNorm_const_smul ‖κ z‖ (fun x ↦ ‖v x‖ * ‖h (x - z)‖) p μ
      _ ≤ ‖κ z‖ₑ * (eLpNorm (fun x ↦ ‖v x‖ * ‖h x‖) p μ +
            ENNReal.ofReal M * eLpNorm (fun x ↦ v (x - z) - v x) p μ) := by
          gcongr
          exact eLpNorm_norm_mul_norm_comp_sub_le hh hM0 hM hv hp z
      _ = _ := by ring
  refine hmink.trans ((lintegral_mono hz).trans_eq ?_)
  rw [lintegral_add_left' (hκ.eNorm.mul_const _), lintegral_mul_const'' _ hκ.eNorm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end MeasureTheory
