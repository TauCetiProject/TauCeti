/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.RieszDerivative.L2
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Symmetries and scaling of the Riesz derivative

The Riesz derivative `D^s`, the Fourier multiplier with symbol `(2π‖ξ‖)^s`, has a radial
symbol that is homogeneous of degree `s`. It therefore commutes with the Euclidean motions and
scales like a derivative of order `s`. On Schwartz functions:

* translations: `D^s (f (· - a)) = (D^s f) (· - a)`
  (`SchwartzMap.rieszDeriv_compSubConstCLM`);
* linear isometries: `D^s (f ∘ A) = (D^s f) ∘ A`
  (`SchwartzMap.rieszDeriv_compCLMOfContinuousLinearEquiv`);
* dilations: `D^s (f (c • ·)) = |c| ^ s • (D^s f) (c • ·)` for `c ≠ 0`
  (`SchwartzMap.rieszDeriv_dilate`), and so, in dimension `d`,
  `‖D^s (f (c • ·))‖_p = |c| ^ (s - d / p) * ‖D^s f‖_p` (`SchwartzMap.eLpNorm_rieszDeriv_dilate`);
* complex conjugation: `D^s f` is real-valued if `f` is
  (`SchwartzMap.ofReal_re_rieszDeriv_postcompCLM`).

These identities hold at every real order `s`, with no integrability hypothesis.

The scaling law shows that `‖D^s f‖_p` is a homogeneous quantity of degree `s - d / p`, which is
what makes the Riesz derivative, rather than the Bessel derivative, the natural derivative in
scale-invariant estimates such as the fractional Leibniz rules and Sobolev embeddings.

On `L²`, where `D^s` is the relation `MeasureTheory.Lp.IsRieszDerivOf`, the Riesz derivative
commutes with every bounded Fourier multiplier
(`MeasureTheory.Lp.IsRieszDerivOf.fourierMultiplierCLM`): if `g = D^s f`, then
`T_m g = D^s (T_m f)`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §1
  (the Riesz potentials and their invariance under translations, rotations and dilations).
-/

public section

open FourierTransform MeasureTheory Module
open scoped ENNReal SchwartzMap RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace SchwartzMap

/-- **Riesz differentiation commutes with translations**:
`D^s (f (· - a)) = (D^s f) (· - a)`, for Schwartz functions with values in a complex
normed space and every real order `s`. -/
@[simp]
theorem rieszDeriv_compSubConstCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : 𝓢(E, F)) (s : ℝ) (a x : E) :
    (f.compSubConstCLM ℂ a).rieszDeriv s x = f.rieszDeriv s (x - a) := by
  have hf : 𝓕 ((f.compSubConstCLM ℂ a : 𝓢(E, F)) : E → F) =
      fun ξ ↦ 𝐞 (-⟪a, ξ⟫) • 𝓕 (f : E → F) ξ :=
    funext (TauCeti.fourier_comp_sub_const (f : E → F) a)
  simp only [rieszDeriv_apply, fourier_coe, hf, Real.fourierInv_eq]
  congr 1 with ξ
  -- The modulation by `𝐞 (-⟪a, ξ⟫)` combines with the character `𝐞 ⟪ξ, x⟫`.
  rw [smul_comm _ (𝐞 _), smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm a,
    sub_eq_add_neg]

/-- **Riesz differentiation commutes with linear isometries**: for a linear isometric equivalence
`A`, `D^s (f ∘ A) = (D^s f) ∘ A`, at every real order `s`. -/
@[simp]
theorem rieszDeriv_compCLMOfContinuousLinearEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (A : W ≃ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (s : ℝ) (x : W) :
    (compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f).rieszDeriv s x =
      f.rieszDeriv s (A x) := by
  have hf : 𝓕 ((compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f : 𝓢(W, ℂ)) :
      W → ℂ) = fun ξ ↦ 𝓕 (f : E → ℂ) (A ξ) :=
    funext (Real.fourier_comp_linearIsometry A (f : E → ℂ))
  have hw : (fun ξ : W ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 (f : E → ℂ) (A ξ)) =
      (fun η : E ↦ (2 * Real.pi * ‖η‖) ^ s • 𝓕 (f : E → ℂ) η) ∘ A := by
    funext ξ
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
  simp only [rieszDeriv_apply, fourier_coe, hf, hw, Real.fourierInv_comp_linearIsometry]

/-- **Scaling of the Riesz derivative**: for `c ≠ 0`,
`D^s (f (c • ·)) = |c| ^ s • (D^s f) (c • ·)`, at every real order `s`. The symbol is
homogeneous of degree `s`. -/
@[simp]
theorem rieszDeriv_dilate (f : 𝓢(E, ℂ)) (s : ℝ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    (f.dilate hc).rieszDeriv s x = |c| ^ s • f.rieszDeriv s (c • x) := by
  set H : E → ℂ := fun η ↦ (2 * Real.pi * ‖η‖) ^ s • 𝓕 (f : E → ℂ) η
  set k : ℝ := |c ^ finrank ℝ E|⁻¹ * |c| ^ s
  -- The weighted transform of the dilate is a multiple of the dilate of the weighted transform.
  have hw : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 ((f.dilate hc : 𝓢(E, ℂ)) : E → ℂ) ξ) =
      (k : ℂ) • fun ξ ↦ H (c⁻¹ • ξ) := by
    funext ξ
    have hξ : 2 * Real.pi * ‖ξ‖ = |c| * (2 * Real.pi * ‖c⁻¹ • ξ‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      field_simp
    rw [coe_dilate, TauCeti.fourier_comp_smul, hξ,
      Real.mul_rpow (abs_nonneg c) (by positivity)]
    simp only [Pi.smul_apply, H, k, Complex.coe_smul, smul_smul]
    congr 1
    ring
  have hk : k * |c⁻¹ ^ finrank ℝ E|⁻¹ = |c| ^ s := by
    simp only [k, abs_pow, inv_pow, abs_inv, inv_inv]
    field_simp
  -- Unfold `D^s` on the dilate and substitute the weighted transform `hw`.
  rw [rieszDeriv_apply, fourier_coe, hw]
  -- Pull the scalar `k` out of the inverse transform and undo the dilation by `c⁻¹`.
  rw [Real.fourierInv_const_smul, Pi.smul_apply, TauCeti.fourierInv_comp_smul, inv_inv]
  -- Combine the scalars into `|c| ^ s` and fold `D^s f`.
  rw [Complex.coe_smul, smul_smul, hk, rieszDeriv_apply, fourier_coe]

/-- **The `Lᵖ` norm of the Riesz derivative scales with degree `s - d / p`**: for `c ≠ 0`, in
dimension `d`, `‖D^s (f (c • ·))‖_p = |c| ^ (s - d / p) * ‖D^s f‖_p`. The exponent `d / p` is
`d / p.toReal`, which is `0` at `p = ∞`. -/
theorem eLpNorm_rieszDeriv_dilate (f : 𝓢(E, ℂ)) (s : ℝ) {c : ℝ} (hc : c ≠ 0) (p : ℝ≥0∞) :
    eLpNorm ((f.dilate hc).rieszDeriv s) p volume =
      ENNReal.ofReal (|c| ^ (s - finrank ℝ E / p.toReal)) * eLpNorm (f.rieszDeriv s) p volume := by
  have hfun : (f.dilate hc).rieszDeriv s =
      |c| ^ s • fun x ↦ f.rieszDeriv s (c⁻¹⁻¹ • x) := by
    funext x
    rw [rieszDeriv_dilate, inv_inv, Pi.smul_apply]
  have hc' : 0 < |c| := abs_pos.2 hc
  -- The only arithmetic fact: the two scaling factors combine into `|c| ^ (s - d / p)`.
  have hexp : |c| ^ s * |c⁻¹| ^ (finrank ℝ E / p.toReal) =
      |c| ^ (s - finrank ℝ E / p.toReal) := by
    rw [Real.rpow_sub hc', abs_inv, Real.inv_rpow hc'.le, ← div_eq_mul_inv]
  rw [hfun, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume _ (inv_ne_zero hc),
    ← mul_assoc, Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity), hexp]

/-- **The Riesz derivative of a real function is real**, at every real order `s`: the transform of a
real function is conjugate symmetric, and so is its product with the even symbol. -/
@[simp]
theorem ofReal_re_rieszDeriv_postcompCLM (f : 𝓢(E, ℝ)) (s : ℝ) (x : E) :
    (((f.postcompCLM Complex.ofRealCLM).rieszDeriv s x).re : ℂ) =
      (f.postcompCLM Complex.ofRealCLM).rieszDeriv s x := by
  set g : 𝓢(E, ℂ) := f.postcompCLM Complex.ofRealCLM
  rw [rieszDeriv_apply]
  refine (TauCeti.fourierInv_eq_re_of_map_neg_eq_conj _ (fun ξ ↦ ?_) x).symm
  have hstar : star (g : E → ℂ) = g := by
    ext y
    simp [g]
  have h := Real.fourier_star_apply (g : E → ℂ) (-ξ)
  rw [hstar, neg_neg] at h
  simp only [fourier_coe, h, norm_neg, Complex.real_smul, map_mul, Complex.conj_ofReal]

end SchwartzMap

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Riesz differentiation commutes with bounded Fourier multipliers on `L²`**: if `g` is the
order-`s` Riesz derivative of `f`, then `T_m g` is the order-`s` Riesz derivative of `T_m f`, for
every symbol `m ∈ L^∞`. -/
theorem IsRieszDerivOf.fourierMultiplierCLM {f g : Lp F 2 (volume : Measure E)} {s : ℝ}
    (h : IsRieszDerivOf f s g) (m : Lp ℂ ∞ (volume : Measure E)) :
    IsRieszDerivOf (fourierMultiplierCLM F m f) s (fourierMultiplierCLM F m g) := by
  rw [isRieszDerivOf_iff, fourier_fourierMultiplierCLM, fourier_fourierMultiplierCLM]
  filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 g), coeFn_lpSMul (r := 2) m (𝓕 f),
    (isRieszDerivOf_iff f s g).1 h]
    with ξ hg hf hξ
  rw [hg, hf, Pi.smul_apply', Pi.smul_apply', hξ, smul_comm]

end MeasureTheory.Lp
