/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Duality of Fourier restriction spaces

The unweighted integral pairing identifies `X^{1/w,-b}_h` isometrically with the dual of
`X^{w,b}_h`. The identification is conjugate-linear in the representing function and linear in
the argument of the functional. The reciprocal weights cancel after transporting both spaces
to unweighted `L²` by `TauCeti.weightL2Isometry`, so `InnerProductSpace.toDual` gives the
representation. This allows a Fourier restriction norm to be estimated by testing against
functions with reciprocal weight and opposite modulation exponent.

The pairing requires an almost everywhere measurable density and an almost everywhere nonzero
spatial weight. The density condition follows from almost everywhere measurability of `h` and `w`.

For the scalar pairing, see T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*,
CBMS 106, AMS, 2006, §2.6.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {Ξ : Type*}

/-- Inverting the spatial weight and negating the modulation exponent inverts the density. -/
@[simp]
theorem fourierRestrictionWeight_inv_neg (h w : Ξ → ℝ) (b : ℝ) (p : ℝ × Ξ) :
    fourierRestrictionWeight h w⁻¹ (-b) p = (fourierRestrictionWeight h w b p)⁻¹ := by
  rcases p with ⟨τ, ξ⟩
  simp only [fourierRestrictionWeight_apply, Pi.inv_apply, inv_pow, mul_inv]
  rw [Real.rpow_neg (by positivity)]

variable [MeasurableSpace Ξ] {m : Measure Ξ} {h w : Ξ → ℝ} {b : ℝ}

/-- Almost everywhere measurable spatial weights and dispersion relations give an almost everywhere
measurable Fourier restriction density for the time-frequency product measure. -/
theorem aemeasurable_fourierRestrictionWeight (hh : AEMeasurable h m) (hw : AEMeasurable w m)
    (b : ℝ) :
    AEMeasurable (fourierRestrictionWeight h w b) (volume.prod m) := by
  have h_snd := quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := m)
  have h_density := measurable_fourierRestrictionWeight hh.measurable_mk hw.measurable_mk b
  refine h_density.aemeasurable.congr ?_
  filter_upwards [h_snd.ae_eq_comp hh.ae_eq_mk, h_snd.ae_eq_comp hw.ae_eq_mk] with ⟨τ, ξ⟩ ht hs
  simp only [Function.comp_apply] at ht hs
  simp only [fourierRestrictionWeight_apply, ht, hs]

namespace FourierRestrictionSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem ae_weight_pos (hw₀ : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    ∀ᵐ p ∂(volume.prod m), 0 < fourierRestrictionWeight h w b p :=
  ((quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hw₀).mono
    fun _ hp => fourierRestrictionWeight_pos b hp

private def unweight (hd : AEMeasurable (fourierRestrictionWeight h w b) (volume.prod m))
    (hw₀ : ∀ᵐ ξ ∂m, w ξ ≠ 0) : FourierRestrictionSpace E m h w b ≃ₗᵢ[𝕜]
      Lp E 2 ((volume : Measure ℝ).prod m) := by
  letI := NormedSpace.restrictScalars ℝ 𝕜 E
  letI := IsScalarTower.restrictScalars ℝ 𝕜 E
  exact (castLpₗᵢ (fourierRestrictionMeasure_def m h w b)).trans
    (weightL2Isometry 𝕜 _ _ (ae_weight_pos hw₀) hd)

private theorem coeFn_unweight (hd : AEMeasurable (fourierRestrictionWeight h w b) (volume.prod m))
    (hw₀ : ∀ᵐ ξ ∂m, w ξ ≠ 0) (F : FourierRestrictionSpace E m h w b) :
    unweight (𝕜 := 𝕜) hd hw₀ F =ᵐ[volume.prod m]
      fun p => (RCLike.ofReal (√(fourierRestrictionWeight h w b p)) : 𝕜) • F p := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [unweight, LinearIsometryEquiv.trans_apply]
  filter_upwards [coeFn_weightL2Isometry 𝕜 _ _ (ae_weight_pos hw₀) hd
    (castLpₗᵢ (𝕜 := 𝕜) (fourierRestrictionMeasure_def m h w b) F)] with p hp
  rw [hp, coeFn_castLpₗᵢ, ← IsScalarTower.algebraMap_smul 𝕜, RCLike.algebraMap_eq_ofReal]

private theorem aemeasurable_inv_neg
    (hd : AEMeasurable (fourierRestrictionWeight h w b) (volume.prod m)) :
    AEMeasurable (fourierRestrictionWeight h w⁻¹ (-b)) (volume.prod m) :=
  hd.inv.congr (.of_forall fun p => (fourierRestrictionWeight_inv_neg h w b p).symm)

variable (hd : AEMeasurable (fourierRestrictionWeight h w b) (volume.prod m))
  (hw₀ : ∀ᵐ ξ ∂m, w ξ ≠ 0)

private theorem ae_inner_unweight (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    (fun p => ⟪unweight (𝕜 := 𝕜) (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero) G p,
      unweight (𝕜 := 𝕜) hd hw₀ F p⟫_𝕜) =ᵐ[volume.prod m] fun p => ⟪G p, F p⟫_𝕜 := by
  have hG := coeFn_unweight (𝕜 := 𝕜) (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero) G
  filter_upwards [hG,
    coeFn_unweight (𝕜 := 𝕜) hd hw₀ F, ae_weight_pos (h := h) (b := b) hw₀] with p hG hF hp
  rw [hG, hF, fourierRestrictionWeight_inv_neg, Real.sqrt_inv, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', RCLike.ofReal_one, one_mul]

private theorem inner_unweight_eq_integral (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    ⟪unweight (𝕜 := 𝕜) (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero) G,
      unweight (𝕜 := 𝕜) hd hw₀ F⟫_𝕜 = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_inner_unweight hd hw₀ G F)

include hd hw₀ in
/-- Functions in the two reciprocal Fourier restriction spaces have an integrable pointwise
inner product for the unweighted time-frequency measure. -/
theorem integrable_inner (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    Integrable (fun p => ⟪G p, F p⟫_𝕜) (volume.prod m) :=
  (L2.integrable_inner (𝕜 := 𝕜) _ _).congr (ae_inner_unweight hd hw₀ G F)

include hd hw₀ in
/-- Cauchy–Schwarz for the unweighted pairing of reciprocal Fourier restriction spaces. -/
theorem norm_integral_inner_le (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    ‖∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m)‖ ≤ ‖G‖ * ‖F‖ := by
  rw [← inner_unweight_eq_integral hd hw₀ G F]
  simpa only [LinearIsometryEquiv.norm_map] using
    (norm_inner_le_norm (𝕜 := 𝕜)
      (unweight (𝕜 := 𝕜) (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero) G)
      (unweight (𝕜 := 𝕜) hd hw₀ F))

include hd hw₀ in
/-- A bound on the Fourier restriction norm is equivalent to the same bound on its unweighted
pairing against every element of the reciprocal space, scaled by the norm of the test element. -/
theorem norm_le_iff_forall_norm_integral_inner_le (F : FourierRestrictionSpace E m h w b)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖F‖ ≤ C ↔ ∀ G : FourierRestrictionSpace E m h w⁻¹ (-b),
      ‖∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m)‖ ≤ ‖G‖ * C := by
  refine ⟨fun hF G => (norm_integral_inner_le (𝕜 := 𝕜) hd hw₀ G F).trans (by gcongr), ?_⟩
  intro htest
  by_cases hF : F = 0
  · simpa only [hF, norm_zero] using hC
  let U := unweight (𝕜 := 𝕜) (E := E) hd hw₀
  let V := unweight (𝕜 := 𝕜) (E := E) (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero)
  let G := V.symm (U F)
  -- This test vector has the same image as `F` in unweighted `L²`.
  have hG : V G = U F := V.apply_symm_apply (U F)
  have hnorm : ‖G‖ = ‖F‖ := (V.symm.norm_map (U F)).trans (U.norm_map F)
  have hbound := htest G
  rw [← inner_unweight_eq_integral hd hw₀ G F, hG, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.norm_of_nonneg (sq_nonneg _), U.norm_map, hnorm, sq] at hbound
  exact le_of_mul_le_mul_left hbound (norm_pos_iff.mpr hF)

variable [CompleteSpace E]

/-- The conjugate-linear isometric identification of the reciprocal Fourier restriction space
with the continuous dual, using the unweighted integral pairing (`dualEquiv_apply_apply`). -/
def dualEquiv :
    FourierRestrictionSpace E m h w⁻¹ (-b) ≃ₗᵢ⋆[𝕜]
      StrongDual 𝕜 (FourierRestrictionSpace E m h w b) :=
  ((unweight (aemeasurable_inv_neg hd) (hw₀.mono fun _ => inv_ne_zero)).trans
    (unweight hd hw₀).symm).trans (InnerProductSpace.toDual 𝕜 _)

/-- The dual functional is given by the unweighted integral pairing.
For complex-valued functions, the integrand is `F(p) * conj(G(p))`. -/
@[simp]
theorem dualEquiv_apply_apply (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    dualEquiv (𝕜 := 𝕜) hd hw₀ G F = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [dualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    InnerProductSpace.toDual_apply_apply, ← (unweight (𝕜 := 𝕜) hd hw₀).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]
  exact inner_unweight_eq_integral hd hw₀ G F

end FourierRestrictionSpace

end TauCeti
