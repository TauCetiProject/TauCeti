/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
import TauCeti.RingTheory.Norm.RCLike

/-!
# The coordinate measure and the invariant measure on self-adjoint matrices

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. The real space of self-adjoint `m × m` matrices
over `𝕜` has dimension `n = m + d m (m - 1) / 2` and carries the Frobenius volume. The measure of
the matrix calculus of Muirhead and of Mathai, Provost and Haubold is instead the coordinate
measure `dX`, the product of the Lebesgue measures in the real diagonal entries and in the real
and imaginary parts of the entries below the diagonal. Each off-diagonal coordinate direction has
Frobenius norm `√2`, so `dX` is `2 ^ (-(n - m) / 2)` times the Frobenius volume; this file takes
that as the definition of `TauCeti.SelfAdjointMatrix.coordVolume`, and identifies it with
`TauCeti.symmetricLebesgue` over `ℝ` and with `TauCeti.hermitianLebesgue` over `ℂ`.

The congruence `X ↦ C * X * Cᴴ` by an invertible matrix `C` scales the coordinate measure as
`d(C X Cᴴ) = |det C| ^ (2 h) dX`, that is, `∫⁻ f (C X Cᴴ) dX = |det C| ^ (-(2 h)) ∫⁻ f dX`,
where `h = n / m = 1 + d (m - 1) / 2` (`TauCeti.SelfAdjointMatrix.dimDivRank`): the factor
`|det C| ^ (2 h)` is `|det C| ^ (m + 1)` for real symmetric and `|det C| ^ (2 m)` for complex
Hermitian matrices.
Since the congruence multiplies the determinant by `|det C| ^ 2`, the measure
`d_* X = (det X) ^ (-h) dX` on the cone of positive definite matrices
(`TauCeti.SelfAdjointMatrix.invMeasure`) is invariant under every invertible congruence.

## Main declarations

* `Matrix.abs_det_selfAdjointConjugate`: the real-linear congruence `X ↦ C * X * Cᴴ` has
  determinant of absolute value `‖det C‖ ^ (2 + d (m - 1))`, for `𝕜 = ℝ` and `𝕜 = ℂ` at once.
* `Matrix.re_det_coe_selfAdjointConjugate_apply`: it multiplies the determinant by `‖det C‖ ^ 2`.
* `MeasureTheory.lintegral_comp_selfAdjointConjugate`: the congruence change of variables for every
  additive Haar measure, over `ℝ` and `ℂ` at once.
* `TauCeti.SelfAdjointMatrix.coordVolume`, `TauCeti.SelfAdjointMatrix.coordVolume_real`,
  `TauCeti.SelfAdjointMatrix.coordVolume_complex`: the coordinate measure.
* `TauCeti.SelfAdjointMatrix.lintegral_comp_selfAdjointConjugate_coordVolume`: the congruence
  Jacobian.
* `TauCeti.SelfAdjointMatrix.invMeasure`,
  `TauCeti.SelfAdjointMatrix.map_selfAdjointConjugate_invMeasure`: the invariant measure of the
  cone and its invariance under congruence.

## Provenance

`MeasureTheory.lintegral_comp_selfAdjointConjugate` generalises from `ℂ` to `RCLike` a statement
adapted from `New.lintegral_eq_det_mul_comp_congruence` in
`src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.6, p. 58.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, §1.6 and Theorems 1.6.5 and 1.6a.5, p. 44.
* Y. Chikuse, *Statistics on Special Manifolds*, Lecture Notes in Statistics 174, Springer, 2003,
  Lemma 1.5.1 (ii), p. 19.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace Matrix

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
    have hre : ⇑(RCLike.realRingEquiv h : 𝕜 →+* ℝ) = RCLike.re := rfl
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
      -- The real part is the isometry `RCLike.realLinearIsometryEquiv h`, by `hre`.
      rw [← Real.norm_eq_abs]
      exact (RCLike.realLinearIsometryEquiv h).norm_map C.det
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
    rw [det_selfAdjointConjugate hfix ht, abs_pow, TauCeti.RCLike.abs_algebraNorm_eq_norm_pow, hd,
      ← pow_mul, Fintype.card_fin]
    congr 1
    omega

/-- Congruence by `C` multiplies the (real) determinant of a self-adjoint matrix by
`‖det C‖ ^ 2`. -/
theorem re_det_coe_selfAdjointConjugate_apply {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n 𝕜) (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    RCLike.re (selfAdjointConjugate ℝ C X : Matrix n n 𝕜).det =
      ‖C.det‖ ^ 2 * RCLike.re (X : Matrix n n 𝕜).det := by
  rw [coe_selfAdjointConjugate_apply, det_mul, det_mul, det_conjTranspose, mul_right_comm,
    RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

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

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

variable (𝕜 m) in
/-- The exponent `h = n / m = 1 + d (m - 1) / 2` of the self-adjoint `m × m` matrices over `𝕜`,
where `d = finrank ℝ 𝕜` and `n = m + d m (m - 1) / 2` is their real dimension. It is
`(m + 1) / 2` for real symmetric and `m` for complex Hermitian matrices. -/
def dimDivRank : ℝ :=
  1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2

/-- The defining formula of `dimDivRank`. -/
theorem dimDivRank_def : dimDivRank 𝕜 m = 1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2 :=
  (rfl)

/-- For real symmetric matrices, `h = (m + 1) / 2`. -/
@[simp]
theorem dimDivRank_real : dimDivRank ℝ m = (m + 1) / 2 := by
  rw [dimDivRank_def, finrank_self, Nat.cast_one]
  ring

/-- For complex Hermitian matrices, `h = m`. -/
@[simp]
theorem dimDivRank_complex : dimDivRank ℂ m = m := by
  rw [dimDivRank_def, Complex.finrank_real_complex, Nat.cast_ofNat]
  ring

/-- The real power `‖det C‖ ^ (2 h)`, with `h = dimDivRank 𝕜 m`, is the natural power
`‖det C‖ ^ (2 + d (m - 1))` of `Matrix.abs_det_selfAdjointConjugate`; for `m = 0` both are `1`. -/
theorem norm_det_rpow_two_mul_dimDivRank (C : Matrix (Fin m) (Fin m) 𝕜) :
    ‖C.det‖ ^ (2 * dimDivRank 𝕜 m) = ‖C.det‖ ^ (2 + finrank ℝ 𝕜 * (m - 1)) := by
  rcases m with _ | m
  · rw [Matrix.det_fin_zero, norm_one, Real.one_rpow, one_pow]
  rw [← Real.rpow_natCast, dimDivRank_def]
  congr 1
  push_cast
  ring

section Measure

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

variable (𝕜 m) in
/-- The coordinate measure `dX` on the self-adjoint `m × m` matrices over `𝕜`: the product of the
Lebesgue measures in the real diagonal entries and in the real and imaginary parts of the entries
below the diagonal. It is defined as `2 ^ (-d m (m - 1) / 4)` times the Frobenius volume, with
`d = finrank ℝ 𝕜`, since each of the `d m (m - 1) / 2` off-diagonal coordinate directions has
Frobenius norm `√2` (`coordVolume_real`, `coordVolume_complex`). -/
def coordVolume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ENNReal.ofReal (2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4))) • volume

/-- The defining formula of `coordVolume`. -/
theorem coordVolume_def :
    coordVolume 𝕜 m =
      ENNReal.ofReal (2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4))) • volume :=
  (rfl)

/-- The coordinate measure is an additive Haar measure. -/
instance isAddHaarMeasure_coordVolume : (coordVolume 𝕜 m).IsAddHaarMeasure := by
  rw [coordVolume_def]
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top

/-- If the Frobenius volume is `2 ^ e` times `μ`, where `e = d m (m - 1) / 4` is the exponent in
the definition of `coordVolume`, then `μ` is the coordinate measure. -/
private theorem coordVolume_eq_of_volume_eq_smul
    {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))} {e : ℝ}
    (hμ : volume = ENNReal.ofReal (2 ^ e) • μ)
    (he : finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4 = e) :
    coordVolume 𝕜 m = μ := by
  rw [coordVolume_def, hμ, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add two_pos, he, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_smul]

/-- Over `ℝ`, the coordinate measure is `TauCeti.symmetricLebesgue`. -/
theorem coordVolume_real : coordVolume ℝ m = symmetricLebesgue m :=
  coordVolume_eq_of_volume_eq_smul (volume_symmetricMatrix_eq_smul_symmetricLebesgue m) <| by
    rw [finrank_self, Nat.cast_one, one_mul]

/-- Over `ℂ`, the coordinate measure is `TauCeti.hermitianLebesgue`. -/
theorem coordVolume_complex : coordVolume ℂ m = hermitianLebesgue m :=
  coordVolume_eq_of_volume_eq_smul (volume_hermitianMatrix_eq_smul_hermitianLebesgue m) <| by
    rw [Complex.finrank_real_complex]
    push_cast
    ring

/-- **The congruence Jacobian.** For an invertible matrix `C`, the substitution `X ↦ C * X * Cᴴ`
scales the coordinate measure as `d(C X Cᴴ) = |det C| ^ (2 h) dX`, where `h = dimDivRank 𝕜 m`, so
`∫⁻ f (C X Cᴴ) dX = |det C| ^ (-(2 h)) ∫⁻ f dX`. The exponent `2 h` is `m + 1` over `ℝ` and
`2 m` over `ℂ`. -/
theorem lintegral_comp_selfAdjointConjugate_coordVolume {C : Matrix (Fin m) (Fin m) 𝕜}
    (hC : C.det ≠ 0) (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X, f (Matrix.selfAdjointConjugate ℝ C X) ∂coordVolume 𝕜 m =
      ENNReal.ofReal (‖C.det‖ ^ (-(2 * dimDivRank 𝕜 m))) * ∫⁻ X, f X ∂coordVolume 𝕜 m := by
  rw [lintegral_comp_selfAdjointConjugate _ hC, Real.rpow_neg (norm_nonneg _),
    norm_det_rpow_two_mul_dimDivRank]

variable (𝕜 m) in
/-- The invariant measure `d_* X = (det X) ^ (-h) dX` of the cone of positive definite matrices,
with `h = dimDivRank 𝕜 m` and `dX = coordVolume 𝕜 m`; it vanishes off the cone. It is invariant
under every invertible congruence (`map_selfAdjointConjugate_invMeasure`). -/
def invMeasure : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ((coordVolume 𝕜 m).restrict {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity
    fun X ↦ ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m))

/-- The defining formula of `invMeasure`. -/
theorem invMeasure_def :
    invMeasure 𝕜 m =
      ((coordVolume 𝕜 m).restrict {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity
        fun X ↦ ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^
          (-dimDivRank 𝕜 m)) :=
  (rfl)

/-- The invariant measure is σ-finite. -/
instance sigmaFinite_invMeasure : SigmaFinite (invMeasure 𝕜 m) := by
  rw [invMeasure_def]
  infer_instance

/-- Integration against the invariant measure is integration over the cone against
`(det X) ^ (-h) dX`. -/
theorem lintegral_invMeasure (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X, f X ∂invMeasure 𝕜 m =
      ∫⁻ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef},
        ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m)) * f X
          ∂coordVolume 𝕜 m := by
  have hmeas : Measurable fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m)) :=
    (RCLike.continuous_re.comp (continuous_subtypeVal.matrix_det)).measurable.pow_const
      _ |>.ennreal_ofReal
  rw [invMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- **Invariance of `d_* X` under congruence.** For an invertible matrix `C`, the invariant
measure of the cone is preserved by the congruence `X ↦ C * X * Cᴴ`. -/
theorem map_selfAdjointConjugate_invMeasure {C : Matrix (Fin m) (Fin m) 𝕜} (hC : C.det ≠ 0) :
    (invMeasure 𝕜 m).map (Matrix.selfAdjointConjugate ℝ C) = invMeasure 𝕜 m := by
  set P := {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
    (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}
  set ρ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞ := fun X ↦
    ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m))
  have hpos : 0 < ‖C.det‖ := norm_pos_iff.2 hC
  have hunit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).2 (isUnit_iff_ne_zero.2 hC)
  have hP (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      Matrix.selfAdjointConjugate ℝ C X ∈ P ↔ X ∈ P := by
    simp only [P, Set.mem_ofPred_eq, Matrix.coe_selfAdjointConjugate_apply,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff hunit
  -- On the cone, the density at `X` is `|det C| ^ (2 h)` times the density at `C * X * Cᴴ`.
  have hρ (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) (hX : X ∈ P) :
      ρ X = ENNReal.ofReal (‖C.det‖ ^ (2 * dimDivRank 𝕜 m)) *
        ρ (Matrix.selfAdjointConjugate ℝ C X) := by
    have hdet : 0 ≤ RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
      Matrix.PosSemidef.re_det_nonneg (Matrix.PosDef.posSemidef hX)
    simp only [ρ, Matrix.re_det_coe_selfAdjointConjugate_apply]
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hdet, ← mul_assoc,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, Nat.cast_ofNat,
      mul_neg, add_neg_cancel, Real.rpow_zero, one_mul]
  have hPm : MeasurableSet P :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin m) (𝕜 := 𝕜)).measurableSet
  -- The congruence is a linear bijection whose derivative is itself.
  have habs := Matrix.abs_det_selfAdjointConjugate C
  set L := Matrix.selfAdjointConjugate ℝ C
  have hne : LinearMap.det L ≠ 0 := by
    rw [← abs_ne_zero, habs]
    exact pow_ne_zero _ hpos.ne'
  rw [invMeasure_def, ← withDensity_indicator hPm]
  refine (LinearMap.toContinuousLinearMap L).differentiable.map_withDensity_eq_withDensity _
    (LinearMap.equivOfDetNeZero L hne).bijective fun X ↦ ?_
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap', habs, ← norm_det_rpow_two_mul_dimDivRank]
  by_cases hX : X ∈ P
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hP X).2 hX)]
    exact hρ X hX
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (hP X).1 hX), mul_zero]

end Measure

end TauCeti.SelfAdjointMatrix
