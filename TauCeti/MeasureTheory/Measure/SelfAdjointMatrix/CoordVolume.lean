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
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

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

The congruence `X ↦ C * X * Cᴴ` by an invertible matrix `C` multiplies `dX` by `|det C| ^ (2 h)`,
where `h = n / m = 1 + d (m - 1) / 2` (`TauCeti.SelfAdjointMatrix.dimDivRank`): this is
`|det C| ^ (m + 1)` for real symmetric and `|det C| ^ (2 m)` for complex Hermitian matrices.
Since the congruence multiplies the determinant by `|det C| ^ 2`, the measure
`d_* X = (det X) ^ (-h) dX` on the cone of positive definite matrices
(`TauCeti.SelfAdjointMatrix.invMeasure`) is invariant under every invertible congruence.

## Main declarations

* `Matrix.abs_det_selfAdjointConjugate`: the real-linear congruence `X ↦ C * X * Cᴴ` has
  determinant of absolute value `‖det C‖ ^ (2 + d (m - 1))`, for `𝕜 = ℝ` and `𝕜 = ℂ` at once.
* `Matrix.re_det_coe_selfAdjointConjugate_apply`: it multiplies the determinant by `‖det C‖ ^ 2`.
* `TauCeti.SelfAdjointMatrix.coordVolume`, `TauCeti.SelfAdjointMatrix.coordVolume_real`,
  `TauCeti.SelfAdjointMatrix.coordVolume_complex`: the coordinate measure.
* `TauCeti.SelfAdjointMatrix.lintegral_comp_selfAdjointConjugate_coordVolume`: the congruence
  Jacobian.
* `TauCeti.SelfAdjointMatrix.invMeasure`,
  `TauCeti.SelfAdjointMatrix.map_selfAdjointConjugate_invMeasure`: the invariant measure of the
  cone and its invariance under congruence.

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

/-- When `RCLike.I = 0`, reading the real parts of the entries identifies the self-adjoint
matrices over `𝕜` with the real symmetric matrices. -/
private def selfAdjointRealEquiv (h : (RCLike.I : 𝕜) = 0) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  toFun A := ⟨(A : Matrix (Fin m) (Fin m) 𝕜).map RCLike.re, isHermitian_iff_isSelfAdjoint.1 <|
    (selfAdjoint.isHermitian_coe A).map _ fun z ↦ by
      rw [RCLike.star_def, RCLike.conj_re, star_trivial]⟩
  invFun B := ⟨(B : Matrix (Fin m) (Fin m) ℝ).map (↑), isHermitian_iff_isSelfAdjoint.1 <|
    (selfAdjoint.isHermitian_coe B).map _ fun r ↦ by
      rw [star_trivial, RCLike.star_def, RCLike.conj_ofReal]⟩
  map_add' A B := by
    ext1
    simp only [Submodule.coe_add, Matrix.map_add _ (map_add RCLike.re)]
  map_smul' c A := by
    ext i j
    simp [RCLike.smul_re]
  left_inv A := by
    ext i j
    exact (RCLike.realRingEquiv h).symm_apply_apply _
  right_inv B := by
    ext i j
    exact RCLike.ofReal_re _

private theorem coe_selfAdjointRealEquiv_apply (h : (RCLike.I : 𝕜) = 0)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (selfAdjointRealEquiv h A : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) 𝕜).map RCLike.re :=
  rfl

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
    have hmul (M N : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
        (M * N).map RCLike.re = M.map RCLike.re * N.map RCLike.re :=
      Matrix.map_mul (f := (RCLike.realRingEquiv h : 𝕜 →+* ℝ))
    have hct : Cᴴ.map RCLike.re = (C.map RCLike.re)ᵀ := by
      ext i j
      simp [RCLike.star_def, RCLike.conj_re]
    have hconj : (selfAdjointRealEquiv (m := m + 1) h).toLinearMap ∘ₗ selfAdjointConjugate ℝ C ∘ₗ
        (selfAdjointRealEquiv (m := m + 1) h).symm.toLinearMap =
          symmetricCongruenceLinearMap (C.map RCLike.re) := by
      refine LinearMap.ext fun B ↦ Subtype.ext ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, coe_selfAdjointRealEquiv_apply, coe_selfAdjointConjugate_apply,
        coe_symmetricCongruenceLinearMap_apply, hmul, hmul, hct,
        ← coe_selfAdjointRealEquiv_apply h, LinearEquiv.apply_symm_apply]
    have hdet : (C.map RCLike.re).det = RCLike.re C.det :=
      ((RCLike.realRingEquiv h : 𝕜 →+* ℝ).map_det C).symm
    have hnorm : |RCLike.re C.det| = ‖C.det‖ := by
      rw [← RCLike.norm_ofReal (K := 𝕜)]
      exact congrArg norm ((RCLike.realRingEquiv h).symm_apply_apply C.det)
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
    have hnorm : Algebra.norm ℝ C.det = ‖C.det‖ ^ 2 := by
      apply (algebraMap ℝ 𝕜).injective
      rw [TauCeti.algebraMap_norm_eq_star_mul_self hfix ht, RCLike.star_def, RCLike.conj_mul,
        RCLike.algebraMap_eq_ofReal, RCLike.ofReal_pow]
    rw [det_selfAdjointConjugate hfix ht, hnorm, Fintype.card_fin, ← pow_mul,
      abs_of_nonneg (by positivity), hd]
    congr 1
    omega

/-- Congruence by `C` multiplies the (real) determinant of a self-adjoint matrix by
`‖det C‖ ^ 2`. -/
theorem re_det_coe_selfAdjointConjugate_apply (C : Matrix (Fin m) (Fin m) 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    RCLike.re (selfAdjointConjugate ℝ C X : Matrix (Fin m) (Fin m) 𝕜).det =
      ‖C.det‖ ^ 2 * RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det := by
  rw [coe_selfAdjointConjugate_apply, det_mul, det_mul, det_conjTranspose, mul_right_comm,
    RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

end Matrix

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

/-- The real power `‖det C‖ ^ (2 h)` is the natural power of `Matrix.abs_det_selfAdjointConjugate`;
for `m = 0` both are `1`. -/
private theorem rpow_two_mul_dimDivRank (C : Matrix (Fin m) (Fin m) 𝕜) :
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

/-- Over `ℝ`, the coordinate measure is `TauCeti.symmetricLebesgue`. -/
theorem coordVolume_real : coordVolume ℝ m = symmetricLebesgue m := by
  have h : (2 : ℝ) ^ (-(finrank ℝ ℝ * (m : ℝ) * ((m : ℝ) - 1) / 4)) *
      2 ^ ((m : ℝ) * ((m : ℝ) - 1) / 4) = 1 := by
    rw [← Real.rpow_add two_pos, finrank_self, Nat.cast_one, one_mul, neg_add_cancel,
      Real.rpow_zero]
  rw [coordVolume_def, volume_symmetricMatrix_eq_smul_symmetricLebesgue, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one, one_smul]

/-- Over `ℂ`, the coordinate measure is `TauCeti.hermitianLebesgue`. -/
theorem coordVolume_complex : coordVolume ℂ m = hermitianLebesgue m := by
  have h : (2 : ℝ) ^ (-(finrank ℝ ℂ * (m : ℝ) * ((m : ℝ) - 1) / 4)) *
      2 ^ ((m : ℝ) * ((m : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, Complex.finrank_real_complex]
    have : -((2 : ℕ) * (m : ℝ) * ((m : ℝ) - 1) / 4) + (m : ℝ) * ((m : ℝ) - 1) / 2 = 0 := by
      push_cast
      ring
    rw [this, Real.rpow_zero]
  rw [coordVolume_def, volume_hermitianMatrix_eq_smul_hermitianLebesgue, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one, one_smul]

/-- **The congruence Jacobian.** For an invertible matrix `C`, the substitution `X ↦ C * X * Cᴴ`
multiplies the coordinate measure by `|det C| ^ (2 h)`, where `h = dimDivRank 𝕜 m`: by
`|det C| ^ (m + 1)` over `ℝ` and by `|det C| ^ (2 m)` over `ℂ`. -/
theorem lintegral_comp_selfAdjointConjugate_coordVolume {C : Matrix (Fin m) (Fin m) 𝕜}
    (hC : C.det ≠ 0) (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X, f (Matrix.selfAdjointConjugate ℝ C X) ∂coordVolume 𝕜 m =
      ENNReal.ofReal (‖C.det‖ ^ (-(2 * dimDivRank 𝕜 m))) * ∫⁻ X, f X ∂coordVolume 𝕜 m := by
  have hpos : 0 < ‖C.det‖ := norm_pos_iff.2 hC
  have habs := Matrix.abs_det_selfAdjointConjugate C
  have hne : LinearMap.det (Matrix.selfAdjointConjugate ℝ C) ≠ 0 := by
    rw [← abs_ne_zero, habs]
    positivity
  rw [lintegral_comp_linearMap _ hne, abs_inv, habs, Real.rpow_neg hpos.le,
    rpow_two_mul_dimDivRank]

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
      (RCLike.pos_iff.1 hX.det_pos).1.le
    simp only [ρ, Matrix.re_det_coe_selfAdjointConjugate_apply]
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hdet, ← mul_assoc,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, Nat.cast_ofNat,
      mul_neg, add_neg_cancel, Real.rpow_zero, one_mul]
  have hPm : MeasurableSet P :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin m) (𝕜 := 𝕜)).measurableSet
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (LinearMap.continuous_of_finiteDimensional _).measurable,
    lintegral_invMeasure, lintegral_invMeasure, ← lintegral_indicator hPm,
    ← lintegral_indicator hPm]
  have hind : P.indicator (fun X ↦ ρ X * f (Matrix.selfAdjointConjugate ℝ C X)) =
      fun X ↦ ENNReal.ofReal (‖C.det‖ ^ (2 * dimDivRank 𝕜 m)) *
        P.indicator (fun Y ↦ ρ Y * f Y) (Matrix.selfAdjointConjugate ℝ C X) := by
    ext X
    by_cases hX : X ∈ P
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hP X).2 hX), hρ X hX, mul_assoc]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (hP X).1 hX), mul_zero]
  rw [hind, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_selfAdjointConjugate_coordVolume hC, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

end Measure

end TauCeti.SelfAdjointMatrix
