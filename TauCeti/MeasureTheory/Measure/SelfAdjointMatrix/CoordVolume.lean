/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Congruence
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Function.Jacobian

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

* `TauCeti.SelfAdjointMatrix.coordVolume`, `TauCeti.SelfAdjointMatrix.coordVolume_real`,
  `TauCeti.SelfAdjointMatrix.coordVolume_complex`: the coordinate measure.
* `TauCeti.SelfAdjointMatrix.lintegral_comp_selfAdjointConjugate_coordVolume`: the congruence
  Jacobian.
* `TauCeti.SelfAdjointMatrix.invMeasure`,
  `TauCeti.SelfAdjointMatrix.map_selfAdjointConjugate_invMeasure`: the invariant measure of the
  cone and its invariance under congruence.

The determinant of the congruence and its change of variables for a general additive Haar measure
are in `TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Congruence`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.6, p. 58.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, §1.6 and Theorems 1.6.5 and 1.6a.5, p. 44.
* Y. Chikuse, *Statistics on Special Manifolds*, Lecture Notes in Statistics 174, Springer, 2003,
  Lemma 1.5.1 (ii), p. 19.
-/

public section

noncomputable section

open MeasureTheory Module Matrix
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- Half the real dimension of the scalar field: `1 / 2` for `ℝ` and `1` for `ℂ`. -/
def theta : ℝ := (finrank ℝ 𝕜 : ℝ) / 2

/-- The constant `θ` is half the real dimension of the field. -/
theorem theta_def : theta 𝕜 = (finrank ℝ 𝕜 : ℝ) / 2 :=
  (rfl)

/-- Over the real numbers `θ = 1 / 2`. -/
@[simp]
theorem theta_real : theta ℝ = 1 / 2 := by
  rw [theta_def, finrank_self, Nat.cast_one]

/-- Over the complex numbers `θ = 1`. -/
@[simp]
theorem theta_complex : theta ℂ = 1 := by
  rw [theta_def, Complex.finrank_real_complex, Nat.cast_ofNat, div_self two_ne_zero]

/-- The cone of positive definite matrices, in the real space of self-adjoint matrices. -/
def posCone : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- The cone of positive definite matrices as a set. -/
theorem posCone_def :
    posCone 𝕜 m = {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} :=
  (rfl)

variable {𝕜 m}

/-- Membership in the cone is positive definiteness. -/
@[simp]
theorem mem_posCone {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
  Iff.rfl

/-- The cone of positive definite matrices is open. -/
theorem isOpen_posCone : IsOpen (posCone 𝕜 m) :=
  isOpen_setOfPred_posDef_selfAdjoint

/-- The cone of positive definite matrices is measurable. -/
theorem measurableSet_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (posCone 𝕜 m) :=
  isOpen_posCone.measurableSet

/-! ### The real determinant -/

/-- The determinant of a self-adjoint matrix, as a real number. -/
def hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det

/-- The defining formula of `hdet`. -/
theorem hdet_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet X = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (rfl)

/-- The determinant of a self-adjoint matrix is the real number `hdet X`. -/
@[simp]
theorem ofReal_hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (hdet X : 𝕜) = (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (selfAdjoint.isHermitian_coe X).ofReal_re_det

/-- The norm of the determinant of a self-adjoint matrix. -/
theorem norm_det_coe (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ = |hdet X| := by
  rw [← ofReal_hdet, RCLike.norm_ofReal]

/-- The determinant is positive on the cone. -/
theorem hdet_pos {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∈ posCone 𝕜 m) : 0 < hdet X := by
  rw [← RCLike.ofReal_pos (K := 𝕜), ofReal_hdet]
  exact (mem_posCone.1 hX).det_pos

/-- The congruence by `C` multiplies the determinant by `|det C| ^ 2`. -/
@[simp]
theorem hdet_selfAdjointConjugate (C : Matrix (Fin m) (Fin m) 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet (selfAdjointConjugate ℝ C X) = ‖C.det‖ ^ 2 * hdet X := by
  rw [hdet_def, hdet_def, re_det_coe_selfAdjointConjugate_apply]

/-- The determinant is continuous on the self-adjoint matrices. -/
@[fun_prop]
theorem continuous_hdet : Continuous (hdet (𝕜 := 𝕜) (m := m)) :=
  RCLike.continuous_re.comp continuous_subtypeVal.matrix_det

/-- Congruence by an invertible matrix preserves the cone. -/
theorem selfAdjointConjugate_mem_posCone_iff {C : Matrix (Fin m) (Fin m) 𝕜} (hC : C.det ≠ 0)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    selfAdjointConjugate ℝ C X ∈ posCone 𝕜 m ↔ X ∈ posCone 𝕜 m := by
  rw [mem_posCone, mem_posCone, coe_selfAdjointConjugate_apply, ← star_eq_conjTranspose]
  exact ((isUnit_iff_isUnit_det C).2 hC.isUnit).posDef_star_right_conjugate_iff

variable (𝕜 m) in
/-- The exponent `h = n / m = 1 + d (m - 1) / 2` of the self-adjoint `m × m` matrices over `𝕜`,
where `d = finrank ℝ 𝕜` and `n = m + d m (m - 1) / 2` is their real dimension. It is
`(m + 1) / 2` for real symmetric and `m` for complex Hermitian matrices. -/
def dimDivRank : ℝ :=
  1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2

/-- The defining formula of `dimDivRank`. -/
theorem dimDivRank_def : dimDivRank 𝕜 m = 1 + finrank ℝ 𝕜 * ((m : ℝ) - 1) / 2 :=
  (rfl)

/-- The exponent of the determinant density in terms of the field constant. -/
theorem dimDivRank_eq_one_add_theta_mul :
    dimDivRank 𝕜 m = 1 + theta 𝕜 * (m - 1) := by
  rw [dimDivRank_def, theta_def]
  ring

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
  ((coordVolume 𝕜 m).restrict (posCone 𝕜 m)).withDensity
    fun X ↦ ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m))

/-- The defining formula of `invMeasure`. -/
theorem invMeasure_def :
    invMeasure 𝕜 m =
      ((coordVolume 𝕜 m).restrict (posCone 𝕜 m)).withDensity
        fun X ↦ ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m)) :=
  (rfl)

/-- The invariant measure is σ-finite. -/
instance sigmaFinite_invMeasure : SigmaFinite (invMeasure 𝕜 m) := by
  rw [invMeasure_def]
  infer_instance

/-- Integration against the invariant measure is integration over the cone against
`(det X) ^ (-h) dX`. -/
theorem lintegral_invMeasure (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X, f X ∂invMeasure 𝕜 m =
      ∫⁻ X in posCone 𝕜 m,
        ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m)) * f X
          ∂coordVolume 𝕜 m := by
  have hmeas : Measurable fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m)) :=
    continuous_hdet.measurable.pow_const _ |>.ennreal_ofReal
  rw [invMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- **Invariance of `d_* X` under congruence.** For an invertible matrix `C`, the invariant
measure of the cone is preserved by the congruence `X ↦ C * X * Cᴴ`. -/
theorem map_selfAdjointConjugate_invMeasure {C : Matrix (Fin m) (Fin m) 𝕜} (hC : C.det ≠ 0) :
    (invMeasure 𝕜 m).map (Matrix.selfAdjointConjugate ℝ C) = invMeasure 𝕜 m := by
  set P := posCone 𝕜 m
  set ρ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞ := fun X ↦
    ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m))
  have hpos : 0 < ‖C.det‖ := norm_pos_iff.2 hC
  have hP (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      Matrix.selfAdjointConjugate ℝ C X ∈ P ↔ X ∈ P :=
    selfAdjointConjugate_mem_posCone_iff hC
  -- On the cone, the density at `X` is `|det C| ^ (2 h)` times the density at `C * X * Cᴴ`.
  have hρ (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) (hX : X ∈ P) :
      ρ X = ENNReal.ofReal (‖C.det‖ ^ (2 * dimDivRank 𝕜 m)) *
        ρ (Matrix.selfAdjointConjugate ℝ C X) := by
    have hnonneg := (hdet_pos hX).le
    simp only [ρ, hdet_selfAdjointConjugate]
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hnonneg,
      ← mul_assoc,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, Nat.cast_ofNat,
      mul_neg, add_neg_cancel, Real.rpow_zero, one_mul]
  have hPm : MeasurableSet P := measurableSet_posCone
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
