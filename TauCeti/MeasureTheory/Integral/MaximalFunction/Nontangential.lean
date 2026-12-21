/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
-- Proof-only: `TauCeti.lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
-- Proof-only: the dilation law `MeasureTheory.Measure.lintegral_comp_inv_smul`.
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Nontangential bounds for radially decreasing kernels

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `k` be a kernel dominated almost everywhere by a radially nonincreasing profile
`ρ : ℝ → ℝ≥0∞` on `[0, ∞)`, meaning `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere. For the dilated kernel
`k_ε z = (ε ^ n)⁻¹ • k (ε⁻¹ • z)` (`ε > 0`) and any aperture `α : ℝ`, this file extends the radial
maximal bound of `TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel` to the
nontangential cone `dist y x ≤ α * ε`:

`∫⁻ z, ‖k_ε z‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`

(`TauCeti.lintegral_eNorm_dilation_mul_le_of_dist_le`), where `M f` is the centred maximal function
`TauCeti.maximalFunction`. The shifted profile `z ↦ ρ (max (‖z‖ - α) 0)` has finite mass whenever
`ρ 0 ≠ ∞` and `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞` (`TauCeti.lintegral_comp_max_sub_zero_ne_top`), being bounded
by `ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`.

## Main declarations

* `TauCeti.lintegral_comp_max_sub_zero_le`, `TauCeti.lintegral_comp_max_sub_zero_ne_top`:
  mass bound and finiteness for the shifted radial profile `z ↦ ρ (max (‖z‖ - α) 0)`.
* `TauCeti.lintegral_eNorm_dilation_mul_le_of_dist_le`: nontangential `lintegral` bound for
  dilated kernels in the cone `dist y x ≤ α * ε`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

/-- **Mass bound for a shifted radial profile.** For a profile `ρ` that is nonincreasing on
`[0, ∞)` and any `α : ℝ`, the integral of `z ↦ ρ (max (‖z‖ - α) 0)` is at most
`ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`, where `n = finrank ℝ E`. -/
theorem lintegral_comp_max_sub_zero_le (hρ : AntitoneOn ρ (Ici 0)) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≤
      ρ 0 * μ (closedBall (0 : E) (2 * α)) +
        ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
  rw [← lintegral_add_compl (μ := μ) (fun z => ρ (max (‖z‖ - α) 0))
    (measurableSet_closedBall (x := (0 : E)) (ε := 2 * α))]
  refine add_le_add ?_ ?_
  · calc ∫⁻ z in closedBall (0 : E) (2 * α), ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ _ in closedBall (0 : E) (2 * α), ρ 0 ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun _ _ =>
            hρ le_rfl (le_max_right _ _) (le_max_right _ _)
      _ = ρ 0 * μ (closedBall (0 : E) (2 * α)) := setLIntegral_const _ _
  · have hout : ∀ z ∈ (closedBall (0 : E) (2 * α))ᶜ,
        ρ (max (‖z‖ - α) 0) ≤ ρ ‖(2 : ℝ)⁻¹ • z‖ := by
      intro z hz
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
      have hhalf : ‖(2 : ℝ)⁻¹ • z‖ ≤ max (‖z‖ - α) 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_trans (by linarith) (le_max_left _ _)
      exact hρ (norm_nonneg _) (le_max_right _ _) hhalf
    calc ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ :=
          setLIntegral_mono' measurableSet_closedBall.compl hout
      _ ≤ ∫⁻ z, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal |(2 : ℝ) ^ finrank ℝ E| * ∫⁻ z, ρ ‖z‖ ∂μ :=
          Measure.lintegral_comp_inv_smul μ (fun z => ρ ‖z‖) two_ne_zero
      _ = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
          rw [abs_of_pos (by positivity)]

/-- **Finiteness of the shifted radial profile.** If `ρ` is nonincreasing on `[0, ∞)` with
`ρ 0 ≠ ∞` and finite mass `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`, then the shifted profile
`z ↦ ρ (max (‖z‖ - α) 0)` also has finite mass for every `α : ℝ`. -/
theorem lintegral_comp_max_sub_zero_ne_top (hρ : AntitoneOn ρ (Ici 0)) (hρ0 : ρ 0 ≠ ∞)
    (hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hρ0 (isCompact_closedBall (0 : E) (2 * α)).measure_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass⟩)
    (lintegral_comp_max_sub_zero_le hρ α)

section ENorm

variable {F : Type*} [ENorm F] {f : E → F}

/-- **Nontangential bound for dilated kernels with a radially decreasing majorant.** If `ρ` is
nonincreasing on `[0, ∞)` and `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, then for every `ε > 0`,
every `α : ℝ`, and every `y` with `dist y x ≤ α * ε`,

`∫⁻ z, ‖(ε ^ n)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`,

where `n = finrank ℝ E`. -/
theorem lintegral_eNorm_dilation_mul_le_of_dist_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : E → G} (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖) (hf : AEMeasurable (fun z => ‖f z‖ₑ) μ)
    {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹
  have hε' : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hsmul (z : E) : ε⁻¹ * ‖z‖ = ‖ε⁻¹ • z‖ := by rw [norm_smul, Real.norm_of_nonneg hε']
  have hshift : ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ =
      ∫⁻ w, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • (y - x + w))‖ₑ * ‖f (x - w)‖ₑ ∂μ := by
    rw [← lintegral_add_left_eq_self
      (fun z => ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ) (y - x)]
    congr 1; ext w; congr 2; abel_nf
  have hρε : AntitoneOn (fun s => c * ρ (max (ε⁻¹ * s - α) 0)) (Ici 0) := fun _ _ _ _ hab =>
    mul_le_mul_right (hρ (le_max_right _ _) (le_max_right _ _) (by gcongr)) c
  have hk_shift : ∀ᵐ w ∂μ,
      ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • (y - x + w))‖ₑ ≤ c * ρ (max (ε⁻¹ * ‖w‖ - α) 0) := by
    filter_upwards [((Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')).comp
      (measurePreserving_add_left μ (y - x)).quasiMeasurePreserving).ae hk] with w hw
    rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity)]
    refine mul_le_mul_right (hw.trans (hρ (le_max_right _ _) (norm_nonneg _)
      (max_le ?_ (norm_nonneg _)))) c
    rw [Function.comp_apply, ← hsmul]
    have h1 : ε⁻¹ * ‖y - x‖ ≤ α := by rw [inv_mul_le_iff₀ hε, ← dist_eq_norm]; linarith
    have := mul_le_mul_of_nonneg_left (norm_add_le (y - x + w) (-(y - x))) hε'
    simp only [add_neg_cancel_comm, norm_neg] at this; linarith
  have hmass : ∫⁻ z, c * ρ (max (ε⁻¹ * ‖z‖ - α) 0) ∂μ = ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ := by
    simp_rw [hsmul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_inv_smul μ (fun z => ρ (max (‖z‖ - α) 0)) hε.ne', ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hshift, ← hmass]
  exact lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction hρε hk_shift hf x

end ENorm

end TauCeti
