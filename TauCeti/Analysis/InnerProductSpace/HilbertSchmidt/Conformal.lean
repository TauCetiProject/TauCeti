/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.TwoSlotInner
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Conformal changes of variable in bilinear Hilbert–Schmidt inner products

Let `L` be a conformal linear map between real inner product spaces of the same finite dimension,
that is `‖L‖` times a linear isometry. Substituting `L` into both arguments of two vector-valued
bilinear maps multiplies their Hilbert–Schmidt inner product by `‖L‖ ^ 4`. For an endomorphism of a
space of dimension four this factor is `|det L|`, which is the reason for the conformal invariance
of the Yang–Mills energy in that dimension.

## Main results

* `IsConformalMap.bilinearHilbertSchmidtInner_bilinearComp`,
  `IsConformalMap.bilinearHilbertSchmidtEnergy_bilinearComp`: the factor `‖L‖ ^ 4`.
* `IsConformalMap.abs_det_eq_norm_pow`: a conformal endomorphism has `|det L| = ‖L‖ ^ dim E`.
* `IsConformalMap.of_comp_eq_id`: the inverse of a conformal map is conformal.
-/

public section

open Module

namespace ContinuousLinearMap

variable {E E₂ E' E₂' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E₂'] [InnerProductSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Precomposing the arguments of two bilinear maps with linear isometric equivalences preserves
their two-slot inner product. -/
@[simp]
theorem bilinearHilbertSchmidtInner_bilinearComp_linearIsometryEquiv
    (T T' : E' →L[ℝ] E₂' →L[ℝ] F) (e₁ : E ≃ₗᵢ[ℝ] E') (e₂ : E₂ ≃ₗᵢ[ℝ] E₂') :
    (T.bilinearComp (e₁ : E →L[ℝ] E') (e₂ : E₂ →L[ℝ] E₂')).bilinearHilbertSchmidtInner
      (T'.bilinearComp (e₁ : E →L[ℝ] E') (e₂ : E₂ →L[ℝ] E₂')) =
        T.bilinearHilbertSchmidtInner T' := by
  let b₁ := stdOrthonormalBasis ℝ E
  let b₂ := stdOrthonormalBasis ℝ E₂
  rw [bilinearHilbertSchmidtInner_eq_sum b₁ b₂,
    bilinearHilbertSchmidtInner_eq_sum (b₁.map e₁) (b₂.map e₂)]
  simp

end ContinuousLinearMap

namespace IsConformalMap

variable {E E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E →L[ℝ] E'}

/-- **Conformal substitution in a bilinear Hilbert–Schmidt inner product.** If `L` is a conformal
map between spaces of the same dimension, then `⟪T(L ·, L ·), T'(L ·, L ·)⟫ = ‖L‖⁴ ⟪T, T'⟫`. -/
theorem bilinearHilbertSchmidtInner_bilinearComp (hL : IsConformalMap L)
    (hd : finrank ℝ E = finrank ℝ E') (T T' : E' →L[ℝ] E' →L[ℝ] F) :
    (T.bilinearComp L L).bilinearHilbertSchmidtInner (T'.bilinearComp L L) =
      ‖L‖ ^ 4 * T.bilinearHilbertSchmidtInner T' := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton E' := finrank_zero_iff.1 (hd ▸ finrank_zero_of_subsingleton)
    simp [Subsingleton.elim T 0]
  obtain ⟨c, -, li, rfl⟩ := hL
  let e : E ≃ₗᵢ[ℝ] E' := li.toLinearIsometryEquiv hd
  have h (R : E' →L[ℝ] E' →L[ℝ] F) :
      R.bilinearComp (c • li.toContinuousLinearMap) (c • li.toContinuousLinearMap) =
        c ^ 2 • R.bilinearComp (e : E →L[ℝ] E') (e : E →L[ℝ] E') := by
    ext v w
    simp [e, smul_smul, sq]
  rw [h, h, ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_left,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_right,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_bilinearComp_linearIsometryEquiv, norm_smul,
    li.norm_toContinuousLinearMap, mul_one, Real.norm_eq_abs, Even.pow_abs (by decide)]
  ring

/-- **Conformal substitution in a bilinear Hilbert–Schmidt energy.** If `L` is a conformal map
between spaces of the same dimension, then `|T(L ·, L ·)|² = ‖L‖⁴ |T|²`. -/
theorem bilinearHilbertSchmidtEnergy_bilinearComp (hL : IsConformalMap L)
    (hd : finrank ℝ E = finrank ℝ E') (T : E' →L[ℝ] E' →L[ℝ] F) :
    (T.bilinearComp L L).bilinearHilbertSchmidtEnergy =
      ‖L‖ ^ 4 * T.bilinearHilbertSchmidtEnergy := by
  simpa only [ContinuousLinearMap.bilinearHilbertSchmidtInner_self] using
    hL.bilinearHilbertSchmidtInner_bilinearComp hd T T

/-- The determinant of a conformal endomorphism `L` has absolute value `‖L‖ ^ dim E`. -/
theorem abs_det_eq_norm_pow {L : E →L[ℝ] E} (hL : IsConformalMap L) :
    |L.det| = ‖L‖ ^ finrank ℝ E := by
  rw [← hL.normDet_eq_norm_pow, LinearMap.normDet_eq_abs_det]

/-- A conformal endomorphism has nonzero determinant. -/
theorem det_ne_zero {L : E →L[ℝ] E} (hL : IsConformalMap L) : L.det ≠ 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton]
  · rw [← abs_pos, hL.abs_det_eq_norm_pow]
    exact pow_pos (norm_pos_iff.2 hL.ne_zero) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The inverse of a conformal map is conformal. -/
theorem of_comp_eq_id {L' : E' →L[ℝ] E} (hL : IsConformalMap L) (h : L ∘L L' = .id ℝ E') :
    IsConformalMap L' := by
  obtain ⟨c, hc, hcL⟩ := (isConformalMap_iff L).1 hL
  have h' (v : E') : L (L' v) = v := DFunLike.congr_fun h v
  refine (isConformalMap_iff L').2 ⟨c⁻¹, inv_pos.2 hc, fun u v => ?_⟩
  rw [← h' u, ← h' v, hcL, h', h', inv_mul_cancel_left₀ hc.ne']

end IsConformalMap
