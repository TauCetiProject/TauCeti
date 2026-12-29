/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.MeasureTheory.Function.Lp.Star
public import TauCeti.MeasureTheory.Group.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Covariance of the short-time Fourier transform

The coefficient `V_g f(z) = ⟪π(z) g, f⟫` of a signal against an arbitrary window transforms
simply under the basic symmetries of time-frequency analysis applied to the signal.

* **Time-frequency shifts.** Covariance `|V_g (π(z) f)(w)| = |V_g f(w - z)|` and translation
  invariance of volume show that `π(z)` preserves integrability of coefficients and their `L¹`
  norms. The coefficients `V_g (π(z) f)` are dominated by translates of `|V_g f|` and converge
  pointwise as `z` moves, by strong continuity of the shifts on `L²`, so dominated convergence
  with translated bounds gives continuity of `z ↦ V_g (π(z) f)` in `L¹` when `V_g f` is
  integrable.
* **Parity.** Reflection `P f(t) = f(-t)` conjugates `π(z)` into `π(-z)`, which gives
  `V_g (P f)(z) = V_(P g) f(-z)`.
* **Conjugation.** Complex conjugation carries `π(x, ω)` to `π(x, -ω)`, which gives
  `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`.
* **The Fourier transform.** The `L²` Fourier transform carries `π(x, ω)` to `π(ω, -x)` up to the
  phase `e(x·ω)`, and Plancherel gives `V_ĝ f̂(x, ω) = e(-x·ω) V_g f(-ω, x)`.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.integrable_stft_shift_iff` and
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_shift`: shifting the signal preserves
  integrability and the `L¹` norm of a coefficient.
* `TauCeti.TimeFrequencyAnalysis.tendsto_integral_norm_stft_shift_sub`: the coefficients of the
  shifted signals depend continuously on the shift in `L¹`.
* `TauCeti.TimeFrequencyAnalysis.negLpₗᵢ_shift`, `TauCeti.TimeFrequencyAnalysis.star_shift` and
  `TauCeti.TimeFrequencyAnalysis.fourier_shift`: how reflection, conjugation and the Fourier
  transform intertwine the time-frequency shifts.
* `TauCeti.TimeFrequencyAnalysis.stft_negLpₗᵢ`, `TauCeti.TimeFrequencyAnalysis.stft_star` and
  `TauCeti.TimeFrequencyAnalysis.stft_fourier`: the coefficients of the reflected, the conjugated
  and the Fourier transformed signal.

## References

* Karlheinz Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser (2001), Chapter 3.
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace ComplexConjugate FourierTransform

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-! ### Time-frequency shifts of the signal -/

/-- Shifting the signal preserves integrability of its coefficient against any window. -/
@[simp]
theorem integrable_stft_shift_iff {g f : H} (z : E × E) :
    Integrable (stft g (shift z f)) ↔ Integrable (stft g f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  simp only [norm_stft_shift]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_sub_right z⟩
  simpa using h.comp_sub_right (-z)

/-- Shifting the signal preserves the `L¹` norm of its coefficient against any window. -/
theorem integral_norm_stft_shift (g f : H) (z : E × E) :
    ∫ w, ‖stft g (shift z f) w‖ = ∫ w, ‖stft g f w‖ := by
  simp only [norm_stft_shift]
  exact integral_sub_right_eq_self (fun w ↦ ‖stft g f w‖) z

/-- **Strong continuity of shifts for integrable coefficients.** If `V_g f` is integrable, then
`V_g (π(z) f)` tends to `V_g (π(z₀) f)` in `L¹` as `z` tends to `z₀`. -/
theorem tendsto_integral_norm_stft_shift_sub {g f : H} (hgf : Integrable (stft g f))
    (z₀ : E × E) :
    Tendsto (fun z ↦ ∫ w, ‖stft g (shift z f) w - stft g (shift z₀ f) w‖) (𝓝 z₀) (𝓝 0) := by
  -- The coefficients are dominated by the translates `|V_g f(· - z)|`, and converge pointwise
  -- by strong continuity of the shifts on `L²`.
  have h := hgf.norm.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub (s := Set.univ)
    (f := fun z w ↦ stft g (shift z f) w) (g := stft g (shift z₀ f)) tendsto_id
    (.of_forall fun _ ↦ (continuous_stft g f).norm.continuousAt)
    (.of_forall fun _ ↦ (continuous_stft _ _).aestronglyMeasurable)
    (continuous_stft _ _).aestronglyMeasurable
    (.of_forall fun z ↦ .of_forall fun w ↦ (norm_stft_shift g f z w).le)
    (.of_forall fun w ↦ (norm_stft_shift g f z₀ w).le)
    (.of_forall fun w ↦
      by simpa only [stft_apply] using
        ((continuous_const (y := shift w g)).inner (𝕜 := ℂ) (continuous_shift f)).tendsto z₀)
  simpa only [Measure.restrict_univ] using h

/-! ### Parity -/

/-- Reflection conjugates the time-frequency shift at `z` into the shift at `-z`. -/
theorem negLpₗᵢ_shift (z : E × E) (g : H) :
    negLpₗᵢ ℂ (shift z g) = shift (-z) (negLpₗᵢ ℂ g) := by
  have hneg : QuasiMeasurePreserving (Neg.neg : E → E) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hadd : QuasiMeasurePreserving (· + z.1 : E → E) volume volume :=
    (measurePreserving_add_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [coeFn_negLpₗᵢ (𝕜 := ℂ) (shift z g), coeFn_shift (-z) (negLpₗᵢ ℂ g),
    hneg.ae_eq_comp (coeFn_shift z g), hadd.ae_eq_comp (coeFn_negLpₗᵢ (𝕜 := ℂ) g)]
    with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add] at h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  -- The phases agree, `⟪-t, ω⟫ = ⟪t, -ω⟫`, and so do the arguments, `-t - x = -(t + x)`.
  simp only [inner_neg_left, inner_neg_right, neg_add']

/-- **Coefficient of a reflected signal.** `V_g (P f)(z) = V_(P g) f(-z)`, where `P` is the
reflection `P f(t) = f(-t)`. -/
theorem stft_negLpₗᵢ (g f : H) (z : E × E) :
    stft g (negLpₗᵢ ℂ f) z = stft (negLpₗᵢ ℂ g) f (-z) := by
  rw [stft_apply, stft_apply, ← (negLpₗᵢ ℂ).inner_map_map, negLpₗᵢ_negLpₗᵢ, negLpₗᵢ_shift]

/-! ### Conjugation -/

/-- Complex conjugation carries the time-frequency shift at `(x, ω)` to the shift at `(x, -ω)`. -/
theorem star_shift (z : E × E) (g : H) : star (shift z g) = shift (z.1, -z.2) (star g) := by
  have hsub : QuasiMeasurePreserving (· - z.1 : E → E) volume volume :=
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (shift z g), coeFn_shift z g, coeFn_shift (z.1, -z.2) (star g),
    hsub.ae_eq_comp (Lp.coeFn_star g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄]
  -- The conjugate of the phase `e(⟪t, ω⟫)` is `e(⟪t, -ω⟫)`.
  simp [AddChar.map_neg_eq_inv]

/-- **Coefficient of a conjugated signal.** `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`. -/
theorem stft_star (g f : H) (z : E × E) :
    stft g (star f) z = conj (stft (star g) f (z.1, -z.2)) := by
  rw [stft_apply, stft_apply, ← star_shift, ← inner_conj_symm, Lp.inner_star_comm]

/-! ### The Fourier transform -/

/-- The `L²` Fourier transform carries the shift at `(x, ω)` to the shift at `(ω, -x)`, with the
phase `e(x·ω)`. -/
theorem fourier_shift (z : E × E) (g : H) :
    𝓕 (shift z g) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 g) := by
  -- Modulation by `ω` becomes translation by `ω`, and translation by `x` becomes modulation
  -- by `-x`.
  have hmod : 𝓕 (shift z g) =
      (volume : Measure E).translateLp 2 (-z.2) (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)) :=
    Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul (by
      filter_upwards [coeFn_shift z g, Measure.coeFn_translateLp (mu := volume) (-z.1) g]
        with t h₁ h₂
      rw [h₁, h₂, Function.comp_apply, smul_eq_mul, real_inner_comm, sub_eq_add_neg])
  have hadd : QuasiMeasurePreserving (· + -z.2 : E → E) volume volume :=
    (measurePreserving_add_right volume (-z.2)).quasiMeasurePreserving
  rw [hmod]
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_translateLp (mu := volume) (-z.2)
      (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)),
    hadd.ae_eq_comp (Lp.coeFn_fourier_translateLp (-z.1) g),
    Lp.coeFn_smul (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) (shift (z.2, -z.1) (𝓕 g)),
    coeFn_shift (z.2, -z.1) (𝓕 g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄]
  -- The two phases combine: `⟪-x, t - ω⟫ = ⟪x, ω⟫ + ⟪t, -x⟫`.
  have hphase : ⟪-z.1, t + -z.2⟫_ℝ = ⟪z.1, z.2⟫_ℝ + ⟪t, -z.1⟫_ℝ := by
    simp only [inner_neg_left, inner_neg_right, inner_add_right, real_inner_comm t]
    ring
  rw [hphase, AddChar.map_add_eq_mul, Circle.coe_mul, ← sub_eq_add_neg, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- **Coefficient of Fourier transforms.** `V_ĝ f̂(x, ω) = e(-x·ω) V_g f(-ω, x)`. -/
theorem stft_fourier (g f : H) (z : E × E) :
    stft (𝓕 g) (𝓕 f) z = (Real.fourierChar (-⟪z.1, z.2⟫_ℝ) : ℂ) * stft g f (-z.2, z.1) := by
  have hs := fourier_shift (-z.2, z.1) g
  simp only [neg_neg, Prod.mk.eta] at hs
  -- Plancherel moves the Fourier transform onto both entries of the inner product.
  have h : stft g f (-z.2, z.1) =
      conj ((Real.fourierChar ⟪-z.2, z.1⟫_ℝ : ℂ)) * stft (𝓕 g) (𝓕 f) z := by
    rw [stft_apply, ← Lp.inner_fourier_eq, hs, inner_smul_left, ← stft_apply]
  -- The phases cancel: `conj e(⟪-ω, x⟫) = e(⟪x, ω⟫)` and `e(-a) e(a) = 1`.
  have hphase :
      (Real.fourierChar (-⟪z.1, z.2⟫_ℝ) : ℂ) * conj ((Real.fourierChar ⟪-z.2, z.1⟫_ℝ : ℂ)) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    simp [inner_neg_left, real_inner_comm]
  rw [h, ← mul_assoc, hphase, one_mul]

end TauCeti.TimeFrequencyAnalysis
