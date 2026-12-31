/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Ambiguity
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.MeasureTheory.Group.Inversion
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The cross-Wigner distribution

The Wigner distribution is the ambiguity function with a reflected window and a
unitary dilation on phase space. Its midpoint formula holds at every phase point,
independently of the representatives of the two L² classes.
See Faulhuber, *Time-Frequency Analysis*, Definition 3.5 and Lemma 3.6, p. 31.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- The cross-Wigner distribution, with signal first and window second. -/
def wigner (f g : H) (z : E × E) : ℂ :=
  (2 : ℂ) ^ Module.finrank ℝ E * ambiguity f (negLpₗᵢ ℂ g) ((2 : ℝ) • z)

theorem wigner_eq_ambiguity (f g : H) (z : E × E) :
    wigner f g z = (2 : ℂ) ^ Module.finrank ℝ E *
      ambiguity f (negLpₗᵢ ℂ g) ((2 : ℝ) • z) := (rfl)

/-- Dilation and reflection reduce the Wigner distribution to a single STFT. -/
theorem wigner_eq_stft (f g : H) (q p : E) :
    wigner f g (q, p) = (2 : ℂ) ^ Module.finrank ℝ E *
      (Real.fourierChar (2 * ⟪q, p⟫_ℝ) : ℂ) * stft (negLpₗᵢ ℂ g) f (q + q, p + p) := by
  rw [wigner_eq_ambiguity, ambiguity_eq_stft, mul_assoc]
  have he : ⟪q + q, p + p⟫_ℝ / 2 = 2 * ⟪q, p⟫_ℝ := by
    simp only [inner_add_left, inner_add_right]
    ring
  simp only [two_smul, Prod.mk_add_mk, he]

private theorem wigner_slice (f g : H) (q : E) :
    (fun t ↦ f (q + t) * conj (g (q - t))) =ᵐ[volume]
      fun t ↦ f (t + (2 : ℝ)⁻¹ • ((2 : ℝ) • q)) *
        conj (negLpₗᵢ ℂ g (t - (2 : ℝ)⁻¹ • ((2 : ℝ) • q))) := by
  filter_upwards [(measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp
      (coeFn_negLpₗᵢ (𝕜 := ℂ) g)] with t ht
  simp only [Function.comp_apply, neg_sub] at ht
  simp [inv_smul_smul₀, ht, add_comm]

/-- Both midpoint arguments preserve null sets, so arbitrary representatives give
the same integrand almost everywhere at each position. -/
theorem wigner_slice_congr {f g f' g' : E → ℂ} (hf : f =ᵐ[volume] f')
    (hg : g =ᵐ[volume] g') (q : E) :
    (fun t ↦ f (q + (2 : ℝ)⁻¹ • t) * conj (g (q - (2 : ℝ)⁻¹ • t))) =ᵐ[volume]
      fun t ↦ f' (q + (2 : ℝ)⁻¹ • t) * conj (g' (q - (2 : ℝ)⁻¹ • t)) := by
  have hd := Measure.quasiMeasurePreserving_smul (volume : Measure E)
    (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
  filter_upwards [
    ((measurePreserving_add_left volume q).quasiMeasurePreserving.comp hd).ae_eq_comp hf,
    ((Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.comp hd).ae_eq_comp hg]
    with t ht hu
  simp only [Function.comp_apply] at ht hu
  rw [ht, hu]

/-- The Wigner integral is absolutely convergent at every position. -/
theorem integrable_wigner_slice (f g : H) (q : E) :
    Integrable (fun t ↦ f (q + (2 : ℝ)⁻¹ • t) * conj (g (q - (2 : ℝ)⁻¹ • t))) :=
  ((integrable_ambiguity_slice f (negLpₗᵢ ℂ g) ((2 : ℝ) • q)).congr
    (wigner_slice f g q).symm).comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)

/-- The midpoint Fourier formula, valid pointwise for all square-integrable inputs. -/
theorem wigner_eq_fourier (f g : H) (q p : E) :
    wigner f g (q, p) =
      𝓕 (fun t ↦ f (q + (2 : ℝ)⁻¹ • t) * conj (g (q - (2 : ℝ)⁻¹ • t))) p := by
  rw [wigner_eq_ambiguity, Prod.smul_mk, ambiguity_eq_fourier,
    ← Real.fourier_congr_ae (wigner_slice f g q)]
  rw [fourier_comp_smul (fun t ↦ f (q + t) * conj (g (q - t))) (2 : ℝ)⁻¹]
  simp [Complex.real_smul, abs_of_pos]

/-- Interchanging signal and window conjugates the distribution at the same point. -/
theorem conj_wigner (f g : H) (z : E × E) : conj (wigner f g z) = wigner g f z := by
  obtain ⟨q, p⟩ := z
  simp only [wigner_eq_fourier, Real.conj_fourier_apply]
  simp [sub_eq_add_neg, mul_comm]

/-- Translating and modulating both arguments translates their Wigner distribution. -/
theorem wigner_shift_shift (f g : H) (z w : E × E) :
    wigner (shift z f) (shift z g) w = wigner f g (w - z) := by
  obtain ⟨q, p⟩ := w
  obtain ⟨x, ω⟩ := z
  rw [wigner_eq_fourier, Prod.mk_sub_mk, wigner_eq_fourier,
    ← fourier_fourierChar_smul]
  apply Real.fourier_congr_ae
  refine (wigner_slice_congr (coeFn_shift (x, ω) f) (coeFn_shift (x, ω) g) q).trans ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hphase : ⟪q + (2 : ℝ)⁻¹ • t, ω⟫_ℝ - ⟪q - (2 : ℝ)⁻¹ • t, ω⟫_ℝ =
      ⟪t, ω⟫_ℝ := by
    rw [← inner_sub_left]
    congr 1
    module
  simp only [map_mul, Circle.smul_def, smul_eq_mul, ← hphase, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    add_right_comm q _ (-x)]
  ring

@[simp] theorem wigner_zero_left (g : H) (z : E × E) : wigner 0 g z = 0 := by
  simp [wigner_eq_ambiguity]

@[simp] theorem wigner_zero_right (f : H) (z : E × E) : wigner f 0 z = 0 := by
  simp [wigner_eq_ambiguity]

theorem wigner_add_left (f k g : H) (z : E × E) :
    wigner (f + k) g z = wigner f g z + wigner k g z := by
  simp [wigner_eq_ambiguity, ambiguity_add_left, mul_add]

theorem wigner_add_right (f g h : H) (z : E × E) :
    wigner f (g + h) z = wigner f g z + wigner f h z := by
  simp [wigner_eq_ambiguity, ambiguity_add_right, mul_add]

@[simp] theorem wigner_smul_left (c : ℂ) (f g : H) (z : E × E) :
    wigner (c • f) g z = c * wigner f g z := by
  simp [wigner_eq_ambiguity, mul_left_comm]

@[simp] theorem wigner_smul_right (c : ℂ) (f g : H) (z : E × E) :
    wigner f (c • g) z = conj c * wigner f g z := by
  simp [wigner_eq_ambiguity, mul_left_comm]

theorem continuous_wigner (f g : H) : Continuous (wigner f g) :=
  continuous_const.mul ((continuous_ambiguity f (negLpₗᵢ ℂ g)).comp
    (continuous_const_smul (2 : ℝ)))

theorem norm_wigner_le (f g : H) (z : E × E) :
    ‖wigner f g z‖ ≤ 2 ^ Module.finrank ℝ E * (‖g‖ * ‖f‖) := by
  rw [wigner_eq_ambiguity, norm_mul, norm_ambiguity]
  simpa using mul_le_mul_of_nonneg_left (norm_stft_le (negLpₗᵢ ℂ g) f ((2 : ℝ) • z))
    (by positivity : (0 : ℝ) ≤ 2 ^ Module.finrank ℝ E)

/-- The L² Wigner distribution via the unitary phase-space dilation by one half. -/
def wignerL2 (f g : H) : K :=
  Measure.dilateLp volume ℂ 2 (2 : ℝ)⁻¹ (by norm_num) (ambiguityL2 f (negLpₗᵢ ℂ g))

/-- The L² Wigner distribution is the dilation of the ambiguity function with reflected window. -/
theorem wignerL2_eq_ambiguityL2 (f g : H) :
    wignerL2 f g =
      Measure.dilateLp volume ℂ 2 (2 : ℝ)⁻¹ (by norm_num) (ambiguityL2 f (negLpₗᵢ ℂ g)) := by
  rw [wignerL2]

theorem coeFn_wignerL2 (f g : H) : ⇑(wignerL2 f g) =ᵐ[volume] wigner f g := by
  refine (Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℂ) (by norm_num : (0 : ℝ) < 2⁻¹)
    (coeFn_ambiguityL2 f (negLpₗᵢ ℂ g))).trans ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have he : ((Module.finrank ℝ (E × E) : ℝ) / (2 : ENNReal).toReal) =
      (Module.finrank ℝ E : ℝ) := by
    simp [Module.finrank_prod]
  simp only [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2⁻¹), Real.rpow_natCast, inv_pow, inv_inv,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat, wigner_eq_ambiguity]

theorem memLp_wigner (f g : H) : MemLp (wigner f g) 2 :=
  (Lp.memLp (wignerL2 f g)).ae_eq (coeFn_wignerL2 f g)

@[simp] theorem star_wignerL2 (f g : H) : star (wignerL2 f g) = wignerL2 g f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (wignerL2 f g), coeFn_wignerL2 f g, coeFn_wignerL2 g f]
    with z hs hf hg
  rw [hs, Pi.star_apply, hf, hg, Complex.star_def, conj_wigner]

/-- Wigner orthogonality, with the window pairing reversed. -/
theorem inner_wignerL2 (k h f g : H) :
    ⟪wignerL2 k h, wignerL2 f g⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := by
  simp only [wignerL2, LinearIsometryEquiv.inner_map_map, inner_ambiguityL2]

theorem wignerL2_add_left (f k g : H) :
    wignerL2 (f + k) g = wignerL2 f g + wignerL2 k g := by
  simp [wignerL2, ambiguityL2_add_left]

theorem wignerL2_add_right (f g h : H) :
    wignerL2 f (g + h) = wignerL2 f g + wignerL2 f h := by
  simp [wignerL2, ambiguityL2_add_right]

@[simp] theorem wignerL2_smul_left (c : ℂ) (f g : H) :
    wignerL2 (c • f) g = c • wignerL2 f g := by
  simp [wignerL2]

@[simp] theorem wignerL2_smul_right (c : ℂ) (f g : H) :
    wignerL2 f (c • g) = conj c • wignerL2 f g := by
  simp [wignerL2]

@[simp] theorem norm_wignerL2 (f g : H) : ‖wignerL2 f g‖ = ‖g‖ * ‖f‖ := by
  simp [wignerL2]

@[simp] theorem wignerL2_zero_left (g : H) : wignerL2 0 g = 0 := by
  simp [← norm_eq_zero]

@[simp] theorem wignerL2_zero_right (f : H) : wignerL2 f 0 = 0 := by
  simp [← norm_eq_zero]

/-- The L² Wigner map, linear in the signal and conjugate-linear in the window. -/
def wignerCLM : H →L[ℂ] H →L⋆[ℂ] K :=
  ContinuousLinearMap.compSL H K K (starRingEnd ℂ) (RingHom.id ℂ)
    (Measure.dilateLp volume ℂ 2 (2 : ℝ)⁻¹ (by norm_num)).toLinearIsometry.toContinuousLinearMap ∘L
      (ambiguityCLM.flip.comp (negLpₗᵢ ℂ).toLinearIsometry.toContinuousLinearMap).flip

@[simp] theorem wignerCLM_apply (f g : H) : wignerCLM f g = wignerL2 f g := by
  simp [wignerCLM, wignerL2]

/-- The Wigner distribution depends jointly continuously on both L² inputs. -/
theorem continuous_wignerL2 : Continuous (fun p : H × H ↦ wignerL2 p.1 p.2) := by
  simpa using ((wignerCLM (E := E)).flip.continuous.comp continuous_snd).clm_apply
    continuous_fst

end TauCeti.TimeFrequencyAnalysis
