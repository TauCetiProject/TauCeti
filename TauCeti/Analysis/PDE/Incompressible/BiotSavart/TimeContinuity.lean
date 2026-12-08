/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Biot–Savart velocities of vorticities bounded in `L¹ ∩ L^∞`

For a vorticity `w` with `∫ |w| ≤ A` and `|w| ≤ M` almost everywhere, the velocity
`u = w ⋆ K` is bounded by `√(2 A M / π)`
(`Orientation.norm_convolution_biotSavartKernel_le_of_integral_norm_le`), and the pairings
`∫ w ζ` and `∫ w ⟪u, ∇ζ⟫` with a `C¹` function `ζ` are bounded accordingly
(`Orientation.integrable_mul_and_norm_integral_le`).

Truncating the Biot–Savart integral to an annulus `r ≤ |x - y| ≤ R` changes it by at most
`M r + A / (2 π R)` (`Orientation.norm_convolution_sub_setIntegral_le`). Each truncation is a
finite sum of `L²` pairings, so the velocity of a family of vorticities that is bounded in
`L¹ ∩ L^∞` and weakly continuous in `L²` is continuous in time at every point
(`Orientation.continuousOn_convolution_biotSavartKernel_of_weak`).
-/

public noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal InnerProductSpace Real Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E]
  (o : Orientation ℝ E (Fin 2))

/-- The velocity of a vorticity bounded by `A` in `L¹` and by `M` in `L^∞` is bounded by
`√(2 A M / π)`. -/
theorem norm_convolution_biotSavartKernel_le_of_integral_norm_le {w : E → ℝ} {A M : ℝ}
    (hM0 : 0 ≤ M) (hw : Integrable w) (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) :
    ‖(w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ ≤ √(2 * A * M / π) :=
  (o.norm_convolution_biotSavartKernel_le hw hM x).trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 2 * ∫ y, ‖w y‖ ≤ 2 * A) hM0) Real.pi_pos.le))

/-- Let `w` be a vorticity with `∫ |w| ≤ A` and `|w| ≤ M` almost everywhere, with velocity
`u = w ⋆ K`, and let `ζ` be `C¹` with `|ζ| ≤ Bζ` and `‖∇ζ‖ ≤ Dζ`. Then `w ζ` and `w ⟪u, ∇ζ⟫` are
integrable, `‖∫ w ζ‖ ≤ A Bζ` and `‖∫ w ⟪u, ∇ζ⟫‖ ≤ A Dζ V`, where `V = √(2 A M / π)` bounds
`u`. -/
theorem integrable_mul_and_norm_integral_le {w : E → ℝ} {A M Bζ Dζ : ℝ} {ζ : E → ℝ}
    (hM0 : 0 ≤ M) (hw : Integrable w) (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M)
    (hζ : ContDiff ℝ 1 ζ) (hBζ : ∀ x, ‖ζ x‖ ≤ Bζ) (hDζ : ∀ x, ‖fderiv ℝ ζ x‖ ≤ Dζ) :
    Integrable (fun x ↦ w x * ζ x) ∧
      Integrable (fun x ↦ w x * fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) ∧
      ‖∫ x, w x * ζ x‖ ≤ A * Bζ ∧
      ‖∫ x, w x * fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)‖ ≤
        A * (Dζ * √(2 * A * M / π)) := by
  set V := √(2 * A * M / π)
  have hBζ0 : 0 ≤ Bζ := (norm_nonneg _).trans (hBζ 0)
  have hDζ0 : 0 ≤ Dζ := (norm_nonneg _).trans (hDζ 0)
  have huc : Continuous (w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
    (o.logLipschitzWith_convolution_biotSavartKernel hw hM).continuous
  have hF : Continuous fun x ↦ fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) :=
    (hζ.continuous_fderiv one_ne_zero).clm_apply huc
  have hFb (x : E) : ‖fderiv ℝ ζ x ((w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)‖ ≤ Dζ * V :=
    (le_opNorm _ _).trans (mul_le_mul (hDζ x)
      (o.norm_convolution_biotSavartKernel_le_of_integral_norm_le hM0 hw hA hM x)
      (norm_nonneg _) hDζ0)
  have hi₁ := hw.mul_bdd hζ.continuous.aestronglyMeasurable (ae_of_all _ hBζ)
  have hi₂ := hw.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hFb)
  have hbound {f : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) :
      ‖∫ x, w x * f x‖ ≤ A * C := by
    refine (norm_integral_le_of_norm_le (hw.norm.mul_const C) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hA hC
  exact ⟨hi₁, hi₂, hbound hBζ0 hBζ, hbound (mul_nonneg hDζ0 (Real.sqrt_nonneg _)) hFb⟩

/-- Outside the annulus `r ≤ |x - y| ≤ R`, the Biot–Savart integral of `w` at `x` is at most
`M r + A / (2 π R)`. -/
theorem norm_convolution_sub_setIntegral_le {w : E → ℝ} {A M r R : ℝ} (hM0 : 0 ≤ M)
    (hw : Integrable w) (hA : ∫ y, ‖w y‖ ≤ A) (hM : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) (hr : 0 ≤ r)
    (hR : 0 < R) :
    ‖(w ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x -
        ∫ y in closedBall x R \ ball x r, w y • o.biotSavartKernel (x - y)‖ ≤
      M * r + A * (2 * π * R)⁻¹ := by
  set s := closedBall x R \ ball x r
  have hs : MeasurableSet s := measurableSet_closedBall.diff measurableSet_ball
  have hi : Integrable fun y ↦ w y • o.biotSavartKernel (x - y) := by
    simpa [ConvolutionExistsAt] using o.convolutionExistsAt_biotSavartKernel hw hM x
  set G : E → ℝ := fun y ↦ M * (ball x r).indicator (fun y ↦ ‖o.biotSavartKernel (x - y)‖) y +
    ‖w y‖ * (2 * π * R)⁻¹
  have hI : Integrable ((ball x r).indicator fun y ↦ ‖o.biotSavartKernel (x - y)‖) :=
    IntegrableOn.integrable_indicator (o.integrableOn_biotSavartKernel_sub_ball x r).norm
      measurableSet_ball
  have hG : Integrable G := (hI.const_mul M).add (hw.norm.mul_const _)
  have hG0 (y : E) : 0 ≤ G y := add_nonneg
    (mul_nonneg hM0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)) (by positivity)
  have hpt : ∀ᵐ y ∂volume.restrict sᶜ, ‖w y • o.biotSavartKernel (x - y)‖ ≤ G y := by
    refine (ae_restrict_iff' hs.compl).2 (hM.mono fun y hy hys ↦ ?_)
    rw [norm_smul]
    by_cases hyb : y ∈ ball x r
    · have := mul_le_mul_of_nonneg_right hy (norm_nonneg (o.biotSavartKernel (x - y)))
      simp only [G, indicator_of_mem hyb]
      nlinarith [norm_nonneg (w y), show 0 < 2 * π * R by positivity,
        inv_nonneg.2 (show 0 ≤ 2 * π * R by positivity)]
    · have hyR : R ≤ ‖x - y‖ := by
        rw [← dist_eq_norm']
        by_contra hlt
        exact hys ⟨mem_closedBall.2 (not_le.1 hlt).le, hyb⟩
      have hK : ‖o.biotSavartKernel (x - y)‖ ≤ (2 * π * R)⁻¹ := by
        rw [o.norm_biotSavartKernel]; gcongr
      simp only [G, indicator_of_notMem hyb, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  rw [convolution_def]
  simp only [lsmul_apply]
  rw [← integral_add_compl hs hi, add_sub_cancel_left]
  calc ‖∫ y in sᶜ, w y • o.biotSavartKernel (x - y)‖ ≤ ∫ y in sᶜ, G y :=
        norm_integral_le_of_norm_le hG.integrableOn hpt
    _ ≤ ∫ y, G y := setIntegral_le_integral hG (ae_of_all _ hG0)
    _ = M * r + (∫ y, ‖w y‖) * (2 * π * R)⁻¹ := by
        rw [integral_add (hI.const_mul M) (hw.norm.mul_const _), integral_const_mul,
          integral_indicator measurableSet_ball, o.integral_norm_biotSavartKernel_sub_ball x hr,
          integral_mul_const]
    _ ≤ M * r + A * (2 * π * R)⁻¹ := by gcongr

/-- **Continuity of the velocity in time.** Let `w t` be bounded in `L¹ ∩ L^∞` for `t ∈ S` and
weakly continuous in `L²` on `S`. Then the velocity `w t ⋆ K` is continuous on `S` at every
point. -/
theorem continuousOn_convolution_biotSavartKernel_of_weak {S : Set ℝ} {w : ℝ → E → ℝ} {A M : ℝ}
    (hM0 : 0 ≤ M) (hw : ∀ t ∈ S, Integrable (w t)) (hA : ∀ t ∈ S, ∫ y, ‖w t y‖ ≤ A)
    (hM : ∀ t ∈ S, ∀ᵐ y, ‖w t y‖ ≤ M)
    (hc : ∀ g : E → ℝ, MemLp g 2 → ContinuousOn (fun t ↦ ∫ y, w t y * g y) S) (x : E) :
    ContinuousOn (fun t ↦ (w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) S := by
  set F : ℕ → ℝ → E := fun n t ↦ ∫ y in closedBall x ((n : ℝ) + 1) \ ball x ((n : ℝ) + 1)⁻¹,
    w t y • o.biotSavartKernel (x - y)
  refine TendstoUniformlyOn.continuousOn (F := F) (p := atTop) ?_ (Frequently.of_forall fun n ↦ ?_)
  · have hlim : Tendsto (fun n : ℕ ↦ (M + |A|) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M + |A|)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_eq_norm]
    refine (o.norm_convolution_sub_setIntegral_le hM0 (hw t ht) (hA t ht) (hM t ht) x
      (by positivity) (by positivity)).trans_lt (lt_of_le_of_lt ?_ hn)
    have h1 : A * (2 * π * ((n : ℝ) + 1))⁻¹ ≤ |A| * ((n : ℝ) + 1)⁻¹ :=
      calc A * (2 * π * ((n : ℝ) + 1))⁻¹ ≤ |A| * (2 * π * ((n : ℝ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])))
            (abs_nonneg A)
    linarith
  -- Each truncation is continuous: its coordinates are `L²` pairings.
  set s : Set E := closedBall x ((n : ℝ) + 1) \ ball x ((n : ℝ) + 1)⁻¹
  have hs : MeasurableSet s := measurableSet_closedBall.diff measurableSet_ball
  have hμs : volume s < ∞ := (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  have hK (y : E) (hy : y ∈ s) :
      ‖o.biotSavartKernel (x - y)‖ ≤ (2 * π * ((n : ℝ) + 1)⁻¹)⁻¹ := by
    have hy' : ((n : ℝ) + 1)⁻¹ ≤ ‖x - y‖ := by
      rw [← dist_eq_norm']; exact not_lt.1 hy.2
    rw [o.norm_biotSavartKernel]; gcongr
  have hKm : Measurable fun y ↦ o.biotSavartKernel (x - y) :=
    o.measurable_biotSavartKernel.comp (measurable_const.sub measurable_id)
  have hint (t : ℝ) (ht : t ∈ S) :
      Integrable (fun y ↦ w t y • o.biotSavartKernel (x - y)) (volume.restrict s) :=
    ((hw t ht).integrableOn.norm.mul_const _).mono'
      ((hw t ht).aestronglyMeasurable.restrict.smul hKm.aestronglyMeasurable)
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun y hy ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK y hy) (norm_nonneg _)))
  set b := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) : ContinuousOn (fun t ↦ ⟪b i, F n t⟫_ℝ) S := by
    have hg := memLp_two_indicator hs hμs
      (g := fun y ↦ ⟪b i, o.biotSavartKernel (x - y)⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp hKm).aestronglyMeasurable fun y hy ↦
        (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hK y hy)
    refine (hc _ hg).congr fun t ht ↦ ?_
    simp only [F]
    rw [← integral_inner (hint t ht), ← integral_indicator hs]
    congr 1; ext y
    by_cases hy : y ∈ s <;> simp [hy, s, inner_smul_right]
  exact (continuousOn_finsetSum _ fun i _ ↦ (hcoord i).smul continuousOn_const).congr
    fun t _ ↦ (b.sum_repr' (F n t)).symm

end Orientation
