/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Fourier.PaleyWiener.DecaySupport
import TauCeti.Analysis.Fourier.PaleyWiener.HorizontalAverage
import TauCeti.Analysis.Fourier.PaleyWiener.Regularization
import TauCeti.Analysis.Fourier.PaleyWiener.Reconstruction
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The `L²` Paley–Wiener converse

An entire function of radial exponential type at most `t` with square-integrable real trace
is the Paley–Wiener transform of a square-integrable density on `(-t,t]`.

For a bounded real trace, the sharp horizontal growth estimate and sinc-square
regularization give compact Fourier support, by contour shifting and Plancherel. For a
general square-integrable trace, horizontal averages give the bounded approximants. The
bandlimit is preserved by the two `L²` limits.

## References

* R. E. A. C. Paley, N. Wiener, *Fourier transforms in the complex domain*, Amer. Math. Soc.
  Colloq. Publ. 19, 1934.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real Topology Interval

namespace TauCeti

private def shrinkingWindow (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem shrinkingWindow_pos (n : ℕ) : 0 < shrinkingWindow n := by
  unfold shrinkingWindow
  positivity

private theorem tendsto_shrinkingWindow : Tendsto shrinkingWindow atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem ae_fourier_band_of_tendsto {u : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    {v : Lp ℂ 2 (volume : Measure ℝ)} {a : ℕ → ℝ} {t : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (ha : Tendsto a atTop (𝓝 t))
    (hs : ∀ n, ∀ᵐ ξ ∂volume, a n < 2 * π * |ξ| → u n ξ = 0) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → v ξ = 0 := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ ∂volume, ∀ n, a (ns n) < 2 * π * |ξ| → u (ns n) ξ = 0 :=
    ae_all_iff.mpr fun n ↦ hs (ns n)
  filter_upwards [hae, hall] with ξ hξ hξn hx
  have he : (fun n ↦ u (ns n) ξ) =ᶠ[atTop] fun _ ↦ 0 :=
    ((ha.comp hns.tendsto_atTop).eventually (gt_mem_nhds hx)).mono fun n hn ↦ hξn n hn
  exact tendsto_nhds_unique hξ (tendsto_const_nhds.congr' he.symm)

private theorem ae_fourier_band_of_horizontal_bound {F : ℂ → ℂ} {t C : ℝ}
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (t * |y|)) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (hL.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  obtain ⟨hm, hl⟩ := tendsto_toLp_entireSincRegularization hF hL tendsto_shrinkingWindow
  have hband (n : ℕ) := norm_entireSincRegularization_le_of_horizontal_bound
    (shrinkingWindow_pos n) h
  have hi (n : ℕ) : Integrable (fun x : ℝ ↦ entireSincRegularization (shrinkingWindow n) F x) :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hm n).aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hband n x 0)
  refine ae_fourier_band_of_tendsto
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto).comp hl)
    (by simpa only [mul_zero, add_zero] using
      (tendsto_shrinkingWindow.const_mul 2).const_add t) ?_
  intro n
  filter_upwards [(hi n).coeFn_fourier_toLp (hm n)] with ξ hξ hn
  -- Read the transformed regularization through the Fourier notation on `Lp`.
  change (𝓕 ((hm n).toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0
  rw [hξ]
  exact fourier_eq_zero_of_horizontal_decay_of_lt_abs _
    (differentiable_entireSincRegularization hF _) (hband n) hn

private theorem ae_fourier_band_of_exp_type {F : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ z, ‖F z‖ ≤ B * Real.exp ((t + ε) * ‖z‖)) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (hL.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  let v := hL.toLp _
  let T : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    entireHorizontalAverageLp (shrinkingWindow n) v
  have hwin : Tendsto shrinkingWindow atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_shrinkingWindow,
      Eventually.of_forall fun n ↦ shrinkingWindow_pos n⟩
  have hT : Tendsto T atTop (𝓝 v) := (tendsto_entireHorizontalAverageLp v).comp hwin
  refine ae_fourier_band_of_tendsto
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto).comp hT)
    (a := fun _ ↦ t) tendsto_const_nhds ?_
  intro n
  let r := shrinkingWindow n
  have hr : 0 < r := shrinkingWindow_pos n
  let A := entireHorizontalAverage r F
  have hA := differentiable_entireHorizontalAverage hF r
  have hrepr := entireHorizontalAverageLp_ae_eq hr hL
  have hLp : MemLp (fun x : ℝ ↦ A x) 2 := (Lp.memLp (T n)).ae_eq hrepr
  have he : hLp.toLp _ = T n := Lp.ext (hLp.coeFn_toLp.trans hrepr.symm)
  -- The Fourier transform in the convergent sequence acts on the `n`th horizontal average.
  change ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (T n) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0
  rw [← he]
  refine ae_fourier_band_of_horizontal_bound hA hLp
    (C := r⁻¹ * (√r * √(∫ u : ℝ, ‖F u‖ ^ 2))) ?_
  intro x y
  have hAt (ε : ℝ) (hε : 0 < ε) :
      ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B * Real.exp ((t + ε) * ‖z‖) := by
    obtain ⟨B, hB⟩ := h ε hε
    exact ⟨_, norm_entireHorizontalAverage_le_exp (add_nonneg ht hε.le) hr hB⟩
  simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
    PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp hA hAt
      (norm_entireHorizontalAverage_ofReal_le hr hL) ((x : ℂ) + y * I)

/-- **The Paley–Wiener theorem.** An entire function of exponential type at most `t`
whose real restriction lies in `L²(ℝ)` has a Paley–Wiener density in `L²(-t,t)`. -/
theorem exists_paleyWienerFunction_of_exp_type {F : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ z, ‖F z‖ ≤ B * Real.exp ((t + ε) * ‖z‖)) :
    ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧ paleyWienerFunction t φ = F :=
  exists_paleyWienerFunction_of_ae_fourier_support ht hF hL (ae_fourier_band_of_exp_type ht hF hL h)

end TauCeti
