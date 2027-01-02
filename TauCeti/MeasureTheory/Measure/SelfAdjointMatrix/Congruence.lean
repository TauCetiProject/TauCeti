/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.RingTheory.Norm.NormedField

/-!
# The congruence change of variables on self-adjoint matrices

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. This file computes the determinant of the congruence
`X ↦ C * X * Cᴴ` on the real space of self-adjoint `m × m` matrices over `𝕜`, for both fields at
once, and deduces the change of variables `d(C X Cᴴ) = |det C| ^ (2 + d (m - 1)) dX` for every
additive Haar measure. The exponent is `m + 1` for real symmetric and `2 m` for complex Hermitian
matrices. The dimension of the space, `m + d m (m - 1) / 2`, is also computed for both fields.

## Main declarations

* `TauCeti.finrank_selfAdjointMatrix`: the real dimension of the self-adjoint `m × m` matrices is
  `m + d m (m - 1) / 2`.
* `Matrix.abs_det_selfAdjointConjugate`: the real-linear congruence `X ↦ C * X * Cᴴ` has
  determinant of absolute value `‖det C‖ ^ (2 + d (m - 1))`, for `𝕜 = ℝ` and `𝕜 = ℂ` at once.
* `MeasureTheory.lintegral_comp_selfAdjointConjugate`: the congruence change of variables for every
  additive Haar measure, over `ℝ` and `ℂ` at once.

## Provenance

`MeasureTheory.lintegral_comp_selfAdjointConjugate` generalises from `ℂ` to `RCLike` a statement
adapted from `New.lintegral_eq_det_mul_comp_congruence` in
`src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.6, p. 58.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.5 and 1.6a.5, p. 44.
-/

public section

open MeasureTheory Module
open scoped ENNReal TauCeti.SelfAdjointMatrix

/-- The self-adjoint `m × m` matrices over `𝕜` have the real dimension `m + d m (m - 1) / 2`, with
`d = finrank ℝ 𝕜`: this is `m (m + 1) / 2` over `ℝ` and `m ^ 2` over `ℂ`. -/
theorem TauCeti.finrank_selfAdjointMatrix (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) =
      m + finrank ℝ 𝕜 * m.choose 2 := by
  rw [selfAdjointCoordinates.toLinearEquiv.finrank_eq, finrank_prod, finrank_pi,
    finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_finStrictUpper, Fintype.card_fin,
    smul_eq_mul, mul_comm]

namespace Matrix

open TauCeti (selfAdjointRealEquiv coe_selfAdjointRealEquiv_apply)

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- **The determinant of the congruence on self-adjoint matrices**, over `ℝ` and `ℂ` at once:
the real-linear map `X ↦ C * X * Cᴴ` has determinant of absolute value
`‖det C‖ ^ (2 + d (m - 1))`, where `d = finrank ℝ 𝕜`. This is `|det C| ^ (m + 1)` over `ℝ` and
`|det C| ^ (2 m)` over `ℂ`. -/
theorem abs_det_selfAdjointConjugate (C : Matrix (Fin m) (Fin m) 𝕜) :
    |LinearMap.det (selfAdjointConjugate ℝ C)| = ‖C.det‖ ^ (2 + finrank ℝ 𝕜 * (m - 1)) := by
  rcases m with _ | m
  · rw [LinearMap.det_eq_one_of_subsingleton, det_fin_zero, abs_one, norm_one, one_pow]
  obtain h | h := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · -- Over `ℝ`: transport the congruence to the real symmetric matrices.
    have hd : finrank ℝ 𝕜 = 1 := by
      rw [(RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq, finrank_self]
    -- When `I = 0`, the real part `RCLike.re` is the ring isomorphism `RCLike.realRingEquiv h`.
    have hre : ⇑(RCLike.realRingEquiv h : 𝕜 →+* ℝ) = RCLike.re :=
      funext fun z ↦ by rw [RingHom.coe_coe, RCLike.realRingEquiv_apply]
    have hmul (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
        (M * N).map RCLike.re = M.map RCLike.re * N.map RCLike.re := by
      rw [← hre]
      exact Matrix.map_mul
    have hct : Cᴴ.map RCLike.re = (C.map RCLike.re)ᵀ := by
      ext i j
      simp [RCLike.star_def, RCLike.conj_re]
    have hconj : (selfAdjointRealEquiv (ι := Fin (m + 1)) h).toLinearMap ∘ₗ
        selfAdjointConjugate ℝ C ∘ₗ (selfAdjointRealEquiv (ι := Fin (m + 1)) h).symm.toLinearMap =
          symmetricCongruenceLinearMap (C.map RCLike.re) := by
      refine LinearMap.ext fun B ↦ Subtype.ext ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, coe_selfAdjointRealEquiv_apply, coe_selfAdjointConjugate_apply,
        coe_symmetricCongruenceLinearMap_apply, hmul, hmul, hct,
        ← coe_selfAdjointRealEquiv_apply h, LinearEquiv.apply_symm_apply]
    have hdet : (C.map RCLike.re).det = RCLike.re C.det := by
      rw [← hre]
      exact (RingHom.map_det _ C).symm
    have hnorm : |RCLike.re C.det| = ‖C.det‖ := by
      -- When `I = 0`, the real part is also the isometry `RCLike.realLinearIsometryEquiv h`.
      simpa using (RCLike.realLinearIsometryEquiv h).norm_map C.det
    rw [← LinearMap.det_conj _ (selfAdjointRealEquiv h), hconj, det_symmetricCongruenceLinearMap,
      hdet, abs_pow, hnorm, hd]
    congr 1
    omega
  · -- Over `ℂ`: the congruence determinant is a power of the norm of `det C`.
    have hI : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hd : finrank ℝ 𝕜 = 2 := by
      rw [(RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq,
        Complex.finrank_real_complex]
    have hfix (c : 𝕜) (hc : IsSelfAdjoint c) : c ∈ Set.range (algebraMap ℝ 𝕜) :=
      ⟨RCLike.re c, RCLike.conj_eq_iff_re.1 hc.star_eq⟩
    have ht : ((Units.mk0 _ hI : 𝕜ˣ) : 𝕜) ∈ skewAdjoint 𝕜 := by
      rw [skewAdjoint.mem_iff, Units.val_mk0, RCLike.star_def, RCLike.conj_I]
    rw [det_selfAdjointConjugate hfix ht, abs_pow, TauCeti.abs_algebraNorm_eq_norm_pow, hd,
      ← pow_mul, Fintype.card_fin]
    congr 1
    omega

end Matrix

namespace MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p : ℕ}

/-- **Change of variables for the congruence of self-adjoint matrices**: for an invertible matrix
`C` over `𝕜` and an additive Haar measure `μ` on the self-adjoint matrices of size `p`, the
substitution `T ↦ C * T * Cᴴ` has the real Jacobian `|det C| ^ (2 + d (p - 1))`, with
`d = finrank ℝ 𝕜`: that is, `d(C T Cᴴ) = |det C| ^ (2 + d (p - 1)) dT`, so
`∫⁻ g (C T Cᴴ) dT = |det C| ^ (-(2 + d (p - 1))) ∫⁻ g dT`. -/
theorem lintegral_comp_selfAdjointConjugate
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜))) [μ.IsAddHaarMeasure]
    {C : Matrix (Fin p) (Fin p) 𝕜} (hC : C.det ≠ 0)
    (g : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜) → ℝ≥0∞) :
    ∫⁻ T, g (Matrix.selfAdjointConjugate ℝ C T) ∂μ =
      ENNReal.ofReal ((‖C.det‖ ^ (2 + finrank ℝ 𝕜 * (p - 1)))⁻¹) * ∫⁻ T, g T ∂μ := by
  have habs := Matrix.abs_det_selfAdjointConjugate C
  have hne : LinearMap.det (Matrix.selfAdjointConjugate ℝ C) ≠ 0 := by
    rw [← abs_ne_zero, habs]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hC)
  rw [lintegral_comp_linearMap μ hne g, abs_inv, habs]

end MeasureTheory
