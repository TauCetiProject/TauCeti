/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.TwoSlotInner

/-!
# Conformal changes of variable in bilinear Hilbert–Schmidt inner products

Let `L` be a conformal linear map between real inner product spaces of the same finite dimension,
that is `‖L‖` times a linear isometry. Substituting `L` into both arguments of two vector-valued
bilinear maps multiplies their Hilbert–Schmidt inner product by `‖L‖ ^ 4`. For an endomorphism of a
space of dimension four this factor is `|det L|` (`IsConformalMap.norm_det_eq_norm_pow`), which is
the reason for the conformal invariance of the Yang–Mills energy in that dimension.

## Main results

* `IsConformalMap.bilinearHilbertSchmidtInner_bilinearComp`,
  `IsConformalMap.bilinearHilbertSchmidtEnergy_bilinearComp`: the factor `‖L‖ ^ 4`.
-/

public section

open Module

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

end IsConformalMap
