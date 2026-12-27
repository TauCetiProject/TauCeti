/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.RingTheory.Norm.RCLike

/-!
# Two-sided multiplication of rectangular matrices and Lebesgue measure

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. For invertible square matrices `P` and `Q` over `𝕜`,
the substitution `A ↦ P * A * Q` on `ι × κ` matrices has the real Jacobian
`|det P| ^ (d |κ|) * |det Q| ^ (d |ι|)`. The determinant is that of the Kronecker product of `P`
and `Qᵀ` acting on arrays of entries, and passes from `𝕜` to `ℝ` through the field norm. No
measurability of the integrand is needed.

## Main results

* `MeasureTheory.lintegral_comp_matrix_mul_mul`: the substitution on `ι → κ → 𝕜`.
* `MeasureTheory.lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul`:
  the same substitution on `Matrix ι κ 𝕜`, in the form
  `∫⁻ Y, g Y = ‖P.det‖ₑ ^ (d |κ|) * ‖Q.det‖ₑ ^ (d |ι|) * ∫⁻ Y, g (P * Y * Q)`.
* `MeasureTheory.lintegral_inv_enorm_det_pow_mul_comp_matrix_mul_mul`: on square matrices
  `|det g| ^ (-(d |ι|)) dg` is invariant under multiplication by invertible matrices on both sides.

## Provenance

The two-sided multiplication formula is adapted from `New.lintegral_eq_det_mul_comp_mul_mul` in
`src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
field is `ℂ` and the integrand is assumed measurable; here the field is `ℝ` or `ℂ`, the integrand
is arbitrary, and the determinant comes from the Kronecker product on arrays of entries.
-/

public section

open Fintype Matrix Module
open scoped ENNReal

namespace MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜]
  [(volume : Measure 𝕜).IsAddHaarMeasure]

/-- **Change of variables for two-sided multiplication** on `ι → κ → 𝕜`: for invertible
matrices `P` and `Q` over `ℝ` or `ℂ`, the substitution `A ↦ P * A * Q` has the real Jacobian
`|det P| ^ (d |κ|) * |det Q| ^ (d |ι|)`, where `d = finrank ℝ 𝕜`. -/
theorem lintegral_comp_matrix_mul_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {P : Matrix ι ι 𝕜} {Q : Matrix κ κ 𝕜} (hP : P.det ≠ 0)
    (hQ : Q.det ≠ 0) (g : (ι → κ → 𝕜) → ENNReal) :
    ∫⁻ A : ι → κ → 𝕜, g (of.symm (P * of A * Q)) =
      ENNReal.ofReal
        ((‖P.det‖ ^ (finrank ℝ 𝕜 * card κ) * ‖Q.det‖ ^ (finrank ℝ 𝕜 * card ι))⁻¹) *
        ∫⁻ A : ι → κ → 𝕜, g A := by
  let e : (ι × κ → 𝕜) ≃ₗ[𝕜] (ι → κ → 𝕜) := LinearEquiv.curry 𝕜 𝕜 ι κ
  let f : (ι → κ → 𝕜) →ₗ[𝕜] (ι → κ → 𝕜) :=
    e.toLinearMap ∘ₗ (Matrix.kroneckerMap (· * ·) P Qᵀ).toLin' ∘ₗ e.symm.toLinearMap
  have hf (A : ι → κ → 𝕜) : f A = of.symm (P * of A * Q) := by
    ext a b
    simp only [f, e, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.coe_curry_symm, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      LinearEquiv.coe_curry,
      Function.curry_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Function.uncurry_apply_pair, Matrix.symm_of,
      Matrix.coe_rowEquiv, Matrix.row_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_det : |LinearMap.det (f.restrictScalars ℝ)| =
      ‖P.det‖ ^ (finrank ℝ 𝕜 * card κ) * ‖Q.det‖ ^ (finrank ℝ 𝕜 * card ι) := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_conj, Matrix.toLin'_apply',
      Matrix.det_mulVecLin, det_kronecker, det_transpose,
      TauCeti.RCLike.abs_algebraNorm_eq_norm_pow, norm_mul, norm_pow, norm_pow]
    ring
  have h_pos : 0 < ‖P.det‖ ^ (finrank ℝ 𝕜 * card κ) * ‖Q.det‖ ^ (finrank ℝ 𝕜 * card ι) := by
    have := norm_pos_iff.2 hP
    have := norm_pos_iff.2 hQ
    positivity
  have : (volume : Measure (κ → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (ι → κ → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [lintegral_congr fun A ↦ by rw [← hf]]
  refine (lintegral_comp_linearMap (volume : Measure (ι → κ → 𝕜)) (f := f.restrictScalars ℝ)
    (abs_ne_zero.1 (h_det.trans_ne h_pos.ne')) g).trans ?_
  rw [abs_inv, h_det]

/-- **Change of variables for two-sided multiplication** on `Matrix ι κ 𝕜` with its product
Lebesgue measure: for invertible `P` and `Q` over `ℝ` or `ℂ`,
`∫⁻ Y, g Y = |det P| ^ (d |κ|) * |det Q| ^ (d |ι|) * ∫⁻ Y, g (P * Y * Q)`, where
`d = finrank ℝ 𝕜`. -/
theorem lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix ι ι 𝕜} {Q : Matrix κ κ 𝕜} (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (g : Matrix ι κ 𝕜 → ENNReal) :
    ∫⁻ Y : Matrix ι κ 𝕜, g Y =
      ‖P.det‖ₑ ^ (finrank ℝ 𝕜 * card κ) * ‖Q.det‖ₑ ^ (finrank ℝ 𝕜 * card ι) *
        ∫⁻ Y : Matrix ι κ 𝕜, g (P * Y * Q) := by
  have hmp := Matrix.volume_preserving_ofMeasurableEquiv ι κ 𝕜
  rw [← hmp.lintegral_comp_emb (Matrix.ofMeasurableEquiv ι κ 𝕜).measurableEmbedding,
    ← hmp.lintegral_comp_emb (Matrix.ofMeasurableEquiv ι κ 𝕜).measurableEmbedding]
  have h := lintegral_comp_matrix_mul_mul hP hQ (fun A ↦ g (Matrix.of A))
  simp only [Matrix.ofMeasurableEquiv_apply, Equiv.apply_symm_apply] at h ⊢
  -- The Jacobian factor cancels against the inverse factor of `lintegral_comp_matrix_mul_mul`.
  have hP' := norm_pos_iff.2 hP
  have hQ' := norm_pos_iff.2 hQ
  rw [h, ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hP'.le, ENNReal.ofReal_pow hQ'.le, ofReal_norm, ofReal_norm,
    ENNReal.mul_inv_cancel (by simp [hP, hQ]) (ENNReal.mul_ne_top (by simp) (by simp)), one_mul]

/-- Integration against `|det g| ^ (-(d |ι|)) dg` over the square matrices is invariant under left
and right multiplication by invertible matrices: this is the Haar integral of the general linear
group over `ℝ` or `ℂ`, written on all matrices. -/
theorem lintegral_inv_enorm_det_pow_mul_comp_matrix_mul_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P Q : Matrix ι ι 𝕜} (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (F : Matrix ι ι 𝕜 → ℝ≥0∞) :
    ∫⁻ g : Matrix ι ι 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * card ι))⁻¹ * F (P * g * Q) =
      ∫⁻ g : Matrix ι ι 𝕜, (‖g.det‖ₑ ^ (finrank ℝ 𝕜 * card ι))⁻¹ * F g := by
  have hne {C : Matrix ι ι 𝕜} (hC : C.det ≠ 0) : ‖C.det‖ₑ ^ (finrank ℝ 𝕜 * card ι) ≠ 0 :=
    pow_ne_zero _ (eNorm_ne_zero.2 hC)
  have htop (C : Matrix ι ι 𝕜) : ‖C.det‖ₑ ^ (finrank ℝ 𝕜 * card ι) ≠ ∞ :=
    ENNReal.pow_ne_top eNorm_ne_top
  conv_rhs => rw [lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul
    hP hQ, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (htop P) (htop Q))]
  refine lintegral_congr fun g ↦ ?_
  rw [Matrix.det_mul, Matrix.det_mul, eNorm_mul, eNorm_mul, mul_pow, mul_pow,
    ENNReal.mul_inv (.inr (htop Q)) (.inr (hne hQ)),
    ENNReal.mul_inv (.inl (hne hP)) (.inl (htop P)), ← mul_assoc]
  congr 1
  rw [mul_right_comm (‖P.det‖ₑ ^ (finrank ℝ 𝕜 * card ι))⁻¹, ← mul_assoc, mul_mul_mul_comm,
    ENNReal.mul_inv_cancel (hne hP) (htop P), ENNReal.mul_inv_cancel (hne hQ) (htop Q), one_mul,
    one_mul]

end MeasureTheory
