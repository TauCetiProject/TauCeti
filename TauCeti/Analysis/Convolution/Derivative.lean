/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young

/-!
# Young's inequality for the derivative of a convolution

Convolution with a fixed compactly supported `C¹` kernel `f` gains one derivative on `Lᵖ`: since
the derivative falls on the kernel, `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`
(`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`). So mollification with a fixed kernel
turns convergence in `Lᵖ` into convergence in `W^{1,p}`. The constant is finite, so
`g ↦ D(f ⋆[L] g)` is bounded on `Lᵖ`
(`HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le`).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {G E E' F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E →L[ℝ] E' →L[ℝ] F) {f : G → E} {p : ℝ≥0∞}

/-- **Young's inequality for the derivative of a convolution.** If `f` is `C¹` with compact support
and `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`, then `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) (hg : MemLp g p μ) :
    eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤
      ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ := by
  have hloc : LocallyIntegrable g μ := hg.locallyIntegrable hp
  -- The derivative falls on `f`, and is bounded pointwise by the convolution of the norms.
  have hpt (x : G) : ‖fderiv ℝ (f ⋆[L, μ] g) x‖ₑ ≤
      ‖L‖ₑ * ‖∫⁻ t, ‖fderiv ℝ f t‖ₑ * ‖g (x - t)‖ₑ ∂μ‖ₑ := by
    rw [eNorm_eq_self]
    refine opENorm_le_bound _ fun v ↦ ?_
    rw [hfc.fderiv_convolution_left_apply L hf hloc]
    refine (enorm_convolution_le_lintegral L μ x).trans ?_
    rw [mul_assoc, ← lintegral_mul_const' _ _ eNorm_ne_top]
    simp_rw [mul_right_comm _ _ ‖v‖ₑ]
    gcongr
    exact le_opENorm _ _
  have hdf := (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := μ)
  calc eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ
      ≤ ‖L‖ₑ * eLpNorm (fun x ↦ ∫⁻ t, ‖fderiv ℝ f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
          ((hfc.contDiff_convolution_left L hf hloc).continuous_fderiv
            one_ne_zero).aestronglyMeasurable (.of_forall hpt)
    _ ≤ ‖L‖ₑ * (eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ) := by
        gcongr
        exact eLpNorm_lintegral_convolution_le hdf hg.aestronglyMeasurable hp
    _ = ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ := (mul_assoc _ _ _).symm

/-- **Convolution with a compactly supported `C¹` kernel is bounded from `Lᵖ` to functions with
derivative in `Lᵖ`.** For `1 ≤ p ≤ ∞` there is a finite constant `K`, depending only on `L`, `f`
and the measure, with `‖D(f ⋆[L] g)‖_p ≤ K ‖g‖_p` for all `g ∈ Lᵖ`. The explicit constant is in
`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`. -/
theorem HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ g : G → E', MemLp g p μ →
      eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤ K * eLpNorm g p μ := by
  lift ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ to ℝ≥0 using ENNReal.mul_ne_top eNorm_ne_top
    ((hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hfc.fderiv ℝ)).eLpNorm_ne_top with K hK
  exact ⟨K, fun g hg ↦ hK ▸ hfc.eLpNorm_fderiv_convolution_left_le L hf hp hg⟩
