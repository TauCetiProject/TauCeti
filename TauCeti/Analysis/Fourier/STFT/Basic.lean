/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv

/-!
# Time-frequency shifts and the short-time Fourier transform

On a finite-dimensional real inner product space with Euclidean volume, the shift at
`(x, ω)` translates by `x` and then modulates by the positive Fourier character at `ω`.
The shift specializes the polarized representation
`LinearMap.polarizedSchroedingerLp`. Its coefficient with the shifted window in the first slot
is the STFT. The centered shift is the same action in symmetric coordinates.
See Gröchenig, *Foundations of Time-Frequency Analysis*, Chapter 3.
-/

public section

noncomputable section

open TauCeti MeasureTheory Multiplicative
open scoped InnerProductSpace FourierTransform ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "χ" => Circle.coeHom.compAddChar Real.fourierChar
attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- The modulation factor shared by the polarized and centered Schrödinger actions. -/
private theorem aestronglyMeasurable_modulation [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} (ω : E) :
    AEStronglyMeasurable (fun t ↦ χ (innerₗ E t ω)) μ :=
  (Real.memLp_top_fourierChar_inner (μ := μ) ω).aestronglyMeasurable

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "χ_unit" => (fun s ↦ (Circle.norm_coe (Real.fourierChar s) : ‖χ s‖ = 1))

private abbrev model := (innerₗ E).polarizedSchroedingerLp χ ℂ volume 2
  χ_unit aestronglyMeasurable_modulation

private def lift (z : E × E) :=
  (innerₗ E).polarizedForm.bilinearFactorSet.canonicalSection (ofAdd (-z.1, z.2))

private theorem fourierChar_coe (s : ℝ) : χ s = (Real.fourierChar s : ℂ) := by
  rw [MonoidHom.coe_compAddChar, Function.comp_apply]
  exact Circle.coeHom_apply _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem polarizedSchroedinger_lift_apply (z : E × E) (φ : E → ℂ) (t : E) :
    (innerₗ E).polarizedSchroedinger χ ℂ (lift z) φ t =
      (Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * φ (t - z.1) := by
  rw [LinearMap.polarizedSchroedinger_apply, lift, FactorSet.canonicalSection_apply]
  simp [fourierChar_coe, sub_eq_add_neg]

/-- The time-frequency shift `Mω Tₓ` on complex L². -/
def shift (z : E × E) : H →ₗᵢ[ℂ] H where
  toLinearMap := model (E := E) (lift z)
  norm_map' := LinearMap.norm_polarizedSchroedingerLp_apply (B := innerₗ E) (ψ := χ) _ _ _

private theorem shift_apply_eq_model (z : E × E) (f : H) :
    shift z f = model (E := E) (lift z) f := rfl

/-- The centered shift, the symmetric Schrödinger representation at central coordinate zero. -/
def centeredShift (z : E × E) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv
    (((innerₗ E).schroedingerLp χ ℂ volume 2 χ_unit aestronglyMeasurable_modulation).asGroupHom
      ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩)
  norm_map' := LinearMap.norm_schroedingerLp_apply (B := innerₗ E) (ψ := χ) _ _ _

/-- The centered shift is the `L²` Schrödinger operator of `innerₗ E` at the point
`⟨1, ofAdd (-z.1, z.2)⟩` of its Heisenberg group. -/
theorem centeredShift_eq_schroedingerLp (z : E × E) (f : H) :
    centeredShift z f = (innerₗ E).schroedingerLp χ ℂ volume 2 χ_unit
      (fun _ ↦ ((continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable)
      ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f := (rfl)

/-- Passing from polarized to symmetric coordinates contributes half the phase. -/
theorem centeredShift_apply (z : E × E) (f : H) :
    centeredShift z f = (Real.fourierChar (-⟪z.1, z.2⟫_ℝ / 2) : ℂ) • shift z f := by
  rw [centeredShift_eq_schroedingerLp, shift_apply_eq_model]
  unfold model
  rw [LinearMap.schroedingerLp_eq_polarizedSchroedingerLp (B := innerₗ E) (ψ := χ)
    χ_unit aestronglyMeasurable_modulation]
  have hs := LinearMap.polarizedSchroedingerLp_eq_smul (B := innerₗ E) (ψ := χ)
    (V := ℂ) (p := 2) (μ := volume) χ_unit aestronglyMeasurable_modulation
  rw [hs, hs (lift z)]
  simp [lift, FactorSet.canonicalSection_apply, LinearMap.BilinMap.polarizationEquiv_apply,
    LinearMap.polarizedForm_apply, fourierChar_coe, invOf_eq_inv, div_eq_mul_inv, mul_comm]

/-- Each polarized shift is onto, since it differs from a centered shift by a phase. -/
theorem shift_surjective (z : E × E) : Function.Surjective (shift z) := by
  intro f
  obtain ⟨g, rfl⟩ := (centeredShift z).surjective f
  rw [centeredShift_apply]
  exact ⟨_, map_smul (shift z) _ g⟩

/-- The shift modulates the translate of any representative almost everywhere. -/
theorem coeFn_shift (z : E × E) (f : H) :
    ⇑(shift z f) =ᵐ[volume] fun t ↦ (Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * f (t - z.1) := by
  rw [shift_apply_eq_model]
  filter_upwards [LinearMap.coeFn_polarizedSchroedingerLp (ψ := χ) χ_unit
    aestronglyMeasurable_modulation (lift z) f] with t ht
  exact ht.trans (polarizedSchroedinger_lift_apply z f t)

/-- The centered shift modulates the translate with phase measured from the midpoint. -/
theorem coeFn_centeredShift (z : E × E) (f : H) :
    ⇑(centeredShift z f) =ᵐ[volume] fun t ↦
      (Real.fourierChar (⟪t, z.2⟫_ℝ - ⟪z.1, z.2⟫_ℝ / 2) : ℂ) * f (t - z.1) := by
  rw [centeredShift_apply]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [coeFn_shift z f] with t ht
  rw [Pi.smul_apply, smul_eq_mul, ht, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, neg_div, add_comm, ← sub_eq_add_neg]

/-- Shifting a fixed signal is strongly continuous on phase space. -/
theorem continuous_shift (f : H) : Continuous fun z ↦ shift z f := by
  have h := LinearMap.continuous_polarizedSchroedingerLp_apply
    (B := innerₗ E) (ψ := χ) (by norm_num : (2 : ENNReal) ≠ ⊤) χ_unit
    aestronglyMeasurable_modulation (continuous_subtypeVal.comp Real.continuous_fourierChar)
    (fun _ ↦ continuous_const.inner continuous_id) f
  exact h.comp ((FactorSet.continuous_canonicalSection _).comp
    (continuous_ofAdd.comp (continuous_fst.neg.prodMk continuous_snd)))

/-- The centered shifts act strongly continuously on L². -/
theorem continuous_centeredShift (f : H) : Continuous fun z ↦ centeredShift z f := by
  simp only [centeredShift_apply]
  exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    ((continuous_fst.inner continuous_snd).neg.div_const 2))).smul (continuous_shift f)

@[simp] theorem shift_zero_apply (f : H) : shift (0 : E × E) f = f := by
  apply Lp.ext
  simpa using coeFn_shift (0 : E × E) f

/-- Composition of two shifts introduces the phase from commuting translation and modulation. -/
theorem shift_shift (z w : E × E) (f : H) :
    shift z (shift w f) = (Real.fourierChar (-⟪z.1, w.2⟫_ℝ) : ℂ) • shift (z + w) f := by
  -- The canonical section multiplies up to its central factor. In the polarized
  -- representation this factor acts by the Fourier character.
  have hz : lift z * lift w =
      FactorSet.inl _ (ofAdd (-⟪z.1, w.2⟫_ℝ)) * lift (z + w) := by
    simpa [lift, LinearMap.polarizedForm_apply, ← ofAdd_add, Prod.mk_add_mk, add_comm] using
      (innerₗ E).polarizedForm.bilinearFactorSet.canonicalSection_mul
        (ofAdd (-z.1, z.2)) (ofAdd (-w.1, w.2))
  simp only [shift_apply_eq_model]
  rw [← mul_apply_eq_comp, ← map_mul, hz, map_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun ((innerₗ E).polarizedSchroedingerLp_inl (ψ := χ)
    χ_unit aestronglyMeasurable_modulation (-⟪z.1, w.2⟫_ℝ)) (model (lift (z + w)) f)

/-- The short-time Fourier transform with window `g` and signal `f`, evaluated at `z`. -/
def stft (g f : H) (z : E × E) : ℂ := ⟪shift z g, f⟫_ℂ

/-- The pointwise coefficient is the inner product against the shifted window. -/
theorem stft_apply (g f : H) (z : E × E) : stft g f z = ⟪shift z g, f⟫_ℂ := (rfl)

theorem stft_add_left (g h f : H) (z : E × E) :
    stft (g + h) f z = stft g f z + stft h f z := by
  simp [stft_apply, inner_add_left]

theorem stft_add_right (g f k : H) (z : E × E) :
    stft g (f + k) z = stft g f z + stft g k z := by
  simp [stft_apply, inner_add_right]

@[simp] theorem stft_smul_left (c : ℂ) (g f : H) (z : E × E) :
    stft (c • g) f z = conj c * stft g f z := by
  simp [stft_apply, inner_smul_left]

@[simp] theorem stft_smul_right (c : ℂ) (g f : H) (z : E × E) :
    stft g (c • f) z = c * stft g f z := by
  simp [stft_apply, inner_smul_right]

@[simp] theorem stft_zero_left (f : H) (z : E × E) : stft 0 f z = 0 := by simp [stft_apply]

@[simp] theorem stft_zero_right (g : H) (z : E × E) : stft g 0 z = 0 := by simp [stft_apply]

/-- The STFT is continuous even for arbitrary L² signals and windows. -/
theorem continuous_stft (g f : H) : Continuous (stft g f) :=
  (continuous_shift g).inner continuous_const

/-- Uniform pointwise bound in terms of the two signal norms. -/
theorem norm_stft_le (g f : H) (z : E × E) : ‖stft g f z‖ ≤ ‖g‖ * ‖f‖ := by
  simpa [stft] using norm_inner_le_norm (𝕜 := ℂ) (shift z g) f

/-- Covariance of the STFT under a time-frequency shift of its signal. -/
theorem stft_shift (g f : H) (z w : E × E) :
    stft g (shift z f) w = (Real.fourierChar (-⟪z.1, (w - z).2⟫_ℝ) : ℂ) * stft g f (w - z) := by
  let c := Real.fourierChar (-⟪z.1, (w - z).2⟫_ℝ)
  have h := (shift z).inner_map_map (shift (w - z) g) f
  have hzw : z + (w - z) = w := by abel
  rw [shift_shift, hzw, inner_smul_left] at h
  -- Keep the circle-valued phase visible when cancelling its complex conjugate.
  change _ = (c : ℂ) * _
  rw [stft, stft, ← h, ← mul_assoc, ← Circle.coe_inv_eq_conj]
  simp [c]

/-- Shifting the window and the signal by the same `z` multiplies the short-time Fourier transform
by the character `w ↦ e^{2πi (⟪w.1, z.2⟫ - ⟪z.1, w.2⟫)}`. -/
theorem stft_shift_shift (g f : H) (z w : E × E) :
    stft (shift z g) (shift z f) w =
      (Real.fourierChar (⟪w.1, z.2⟫_ℝ - ⟪z.1, w.2⟫_ℝ) : ℂ) * stft g f w := by
  have h : stft (shift z g) (shift z f) w =
      conj (Real.fourierChar (-⟪w.1, z.2⟫_ℝ) : ℂ) * stft g (shift z f) (w + z) := by
    rw [stft_apply, shift_shift, inner_smul_left, stft_apply]
  rw [h, stft_shift, add_sub_cancel_right, ← mul_assoc, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, neg_neg, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- A time-frequency shift of the signal translates the modulus of the coefficient. -/
@[simp] theorem norm_stft_shift (g f : H) (z w : E × E) :
    ‖stft g (shift z f) w‖ = ‖stft g f (w - z)‖ := by
  simp [stft_shift]

/-- The windowed product is integrable at every position. -/
theorem integrable_mul_conj_comp_sub (g f : H) (x : E) :
    Integrable (fun t ↦ f t * conj (g (t - x))) :=
  (Lp.memLp f).integrable_mul
    (((Lp.memLp g).comp_measurePreserving (measurePreserving_sub_right volume x)).star)

/-- At fixed position the STFT is the negative-sign Fourier transform of the windowed product. -/
theorem stft_eq_fourier (g f : H) (x ω : E) :
    stft g f (x, ω) = 𝓕 (fun t ↦ f t * conj (g (t - x))) ω := by
  rw [Real.fourier_eq, stft_apply, L2.inner_def]
  refine integral_congr_ae ((coeFn_shift (x, ω) g).mono fun t ht ↦ ?_)
  simp [ht, RCLike.inner_apply, AddChar.map_neg_eq_inv, Circle.smul_def, mul_comm, mul_assoc]

end TauCeti.TimeFrequencyAnalysis
