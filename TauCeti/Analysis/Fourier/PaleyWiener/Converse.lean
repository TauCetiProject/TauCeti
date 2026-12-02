/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
public import TauCeti.Analysis.Fourier.PaleyWiener.Space
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Fourier.PaleyWiener.DecaySupport
import TauCeti.Analysis.Fourier.PaleyWiener.HorizontalAverage
import TauCeti.Analysis.Fourier.PaleyWiener.Regularization
import TauCeti.Analysis.Fourier.PaleyWiener.Reconstruction
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The `L²` Paley–Wiener converse

An entire function of radial exponential type at most `t` with square-integrable real trace
is the Paley–Wiener transform of a square-integrable density on `(-t,t]`.

For a bounded real trace, the sharp horizontal growth estimate and sinc-square
regularization give compact Fourier support, by contour shifting and Plancherel. For a
general square-integrable trace, horizontal averages give the bounded approximants. The
bandlimit is preserved by the two `L²` limits.

Since multiplication by `e^{iax}` preserves `Lᵖ` on `ℝ`
(`MeasureTheory.MemLp.cexp_I_mul_ofReal_mul`), multiplication by `e^{iaz}` maps the
Paley–Wiener space of bandwidth `s` into that of bandwidth `s + |a|`.

## References

* R. E. A. C. Paley, N. Wiener, *Fourier transforms in the complex domain*, Amer. Math. Soc.
  Colloq. Publ. 19, 1934.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform Real Topology Interval

namespace TauCeti

private def shrinkingWindow (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem shrinkingWindow_pos (n : ℕ) : 0 < shrinkingWindow n := by
  unfold shrinkingWindow
  positivity

private theorem tendsto_shrinkingWindow : Tendsto shrinkingWindow atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem ae_fourier_band_of_horizontal_bound {F : ℂ → ℂ} {t C : ℝ}
    (hF : Differentiable ℂ F) (hL : MemLp (fun x : ℝ ↦ F x) 2)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (t * |y|)) :
    ∀ᵐ ξ ∂volume, t < 2 * π * |ξ| → (𝓕 (hL.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  obtain ⟨hm, hl⟩ := tendsto_toLp_entireSincRegularization hL tendsto_shrinkingWindow
  have hband (n : ℕ) := norm_entireSincRegularization_le_of_horizontal_bound
    (shrinkingWindow_pos n) h
  have hi (n : ℕ) : Integrable (fun x : ℝ ↦ entireSincRegularization (shrinkingWindow n) F x) :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hm n).aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hband n x 0)
  refine Lp.ae_eq_zero_of_lt_of_tendsto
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
  refine Lp.ae_eq_zero_of_lt_of_tendsto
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

/-- Multiplying by the unimodular function `e^{iax}` on `ℝ` preserves membership in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.cexp_I_mul_ofReal_mul {p : ℝ≥0∞} {μ : Measure ℝ}
    {f : ℝ → ℂ} (hf : MemLp f p μ) (a : ℝ) : MemLp (fun x : ℝ ↦ cexp (I * a * x) * f x) p μ :=
  hf.mono ((by fun_prop : Continuous (fun x : ℝ ↦ cexp (I * a * x))).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [norm_mul, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, one_mul])

/-- Multiplying a Paley–Wiener function of bandwidth `s` by `e^{iaz}` gives a Paley–Wiener
function of bandwidth `s + |a|`. -/
theorem cexp_mul_mem_paleyWienerSpace {s : ℝ} (hs : 0 ≤ s) {F : ℂ → ℂ}
    (hF : F ∈ paleyWienerSpace s hs) (a : ℝ) :
    (fun z ↦ cexp (I * a * z) * F z) ∈
      paleyWienerSpace (s + |a|) (add_nonneg hs (abs_nonneg a)) := by
  have ht : 0 ≤ s + |a| := add_nonneg hs (abs_nonneg a)
  have hd : Differentiable ℂ (fun z ↦ cexp (I * a * z) * F z) :=
    (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ cexp (I * a * z))).mul
      (differentiable_of_mem_paleyWienerSpace hs hF)
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff hs).mp hF
  have hL : MemLp (fun x : ℝ ↦ cexp (I * a * x) * paleyWienerFunction s φ x) 2 :=
    (memLp_paleyWienerFunction hs hφ).cexp_I_mul_ofReal_mul a
  refine (mem_paleyWienerSpace_iff ht).2 <| exists_paleyWienerFunction_of_exp_type ht hd hL ?_
  intro ε _
  set C := ∫ u in -s..s, ‖φ u‖
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ norm_nonneg (φ u)
  refine ⟨C, fun z ↦ ?_⟩
  rw [norm_mul]
  calc
    _ ≤ Real.exp (|a| * |z.im|) * (C * Real.exp (s * |z.im|)) :=
      mul_le_mul (norm_cexp_I_mul_le le_rfl z) (norm_paleyWienerFunction_le hs φ z)
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = C * Real.exp ((s + |a|) * |z.im|) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) ht).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

end TauCeti
