/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Integral.Selberg.Exponential
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Topology.Order.FiniteFamily

/-!
# The constant of spectral integration on self-adjoint matrices

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. In spectral coordinates `X = U diag(x) U⋆`, with `x`
strictly decreasing, `V` the Vandermonde determinant and `dU` the Haar probability measure on the
unitary group of `𝕜`, the coordinate measure `dX = TauCeti.SelfAdjointMatrix.coordVolume 𝕜 m` is
`∫⁻ f dX = C ∫⁻_{x₁ > ⋯ > xₘ} |V(x)| ^ d ∫⁻ f(U diag(x) U⋆) dU dx`, with
`C = m! π ^ (d m (m - 1) / 4) ∏_{j=1}^m Γ(1 + d / 2) / Γ(1 + j d / 2)`.

`TauCeti.exists_lintegral_selfAdjoint_spectral` gives such a formula with an unspecified constant.
The constant is found by integrating `exp (-‖X‖ ^ 2 / 2)`: on the left this is a Gaussian integral
over a Euclidean space, and on the right it is the Mehta integral divided by `m!`.

## Main declarations

* `TauCeti.SelfAdjointMatrix.spectralConstant`: the constant `C`.
* `TauCeti.SelfAdjointMatrix.spectralConstant_eq_prod_Gamma_div_Gamma`,
  `TauCeti.SelfAdjointMatrix.spectralConstant_real`,
  `TauCeti.SelfAdjointMatrix.spectralConstant_complex`: simpler forms, without the factorial.
* `TauCeti.SelfAdjointMatrix.lintegral_coordVolume_spectral`: integration in spectral coordinates.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 3.2.17,
  p. 104, for the real case.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module Set selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### The constant -/

variable (𝕜 m) in
/-- The constant `m! π ^ (d m (m - 1) / 4) ∏_{j=1}^m Γ(1 + d / 2) / Γ(1 + j d / 2)`, with
`d = finrank ℝ 𝕜`, of integration in spectral coordinates over the strictly decreasing chamber
(`lintegral_coordVolume_spectral`). -/
def spectralConstant : ℝ :=
  m ! * Real.pi ^ (finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4) *
    ∏ j : Fin m, Real.Gamma (1 + finrank ℝ 𝕜 / 2) / Real.Gamma (1 + (j + 1) * (finrank ℝ 𝕜 / 2))

/-- The defining formula of `spectralConstant`. -/
theorem spectralConstant_def :
    spectralConstant 𝕜 m = m ! * Real.pi ^ (finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4) *
      ∏ j : Fin m,
        Real.Gamma (1 + finrank ℝ 𝕜 / 2) / Real.Gamma (1 + (j + 1) * (finrank ℝ 𝕜 / 2)) :=
  (rfl)

/-- The spectral constant is positive. -/
theorem spectralConstant_pos : 0 < spectralConstant 𝕜 m := by
  rw [spectralConstant_def]
  positivity

/-- The spectral constant without the factorial:
`π ^ (d m (m - 1) / 4) ∏_{j=1}^m Γ(d / 2) / Γ(j d / 2)`, with `d = finrank ℝ 𝕜`. -/
theorem spectralConstant_eq_prod_Gamma_div_Gamma :
    spectralConstant 𝕜 m = Real.pi ^ (finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4) *
      ∏ j : Fin m, Real.Gamma (finrank ℝ 𝕜 / 2) / Real.Gamma ((j + 1) * (finrank ℝ 𝕜 / 2)) := by
  have hd0 : (finrank ℝ 𝕜 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hd : (finrank ℝ 𝕜 / 2 : ℝ) ≠ 0 := div_ne_zero hd0 two_ne_zero
  have hj (j : Fin m) :
      Real.Gamma (1 + finrank ℝ 𝕜 / 2) / Real.Gamma (1 + (j + 1) * (finrank ℝ 𝕜 / 2)) =
        ((j : ℝ) + 1)⁻¹ *
          (Real.Gamma (finrank ℝ 𝕜 / 2) / Real.Gamma ((j + 1) * (finrank ℝ 𝕜 / 2))) := by
    rw [add_comm 1, add_comm 1, Real.Gamma_add_one hd, Real.Gamma_add_one (by positivity)]
    field_simp
  have hfac : ∏ j : Fin m, ((j : ℝ) + 1) = m ! := by
    rw [Fin.prod_univ_eq_prod_range fun j ↦ (j : ℝ) + 1]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  rw [spectralConstant_def, Finset.prod_congr rfl fun j _ ↦ hj j, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, hfac]
  field_simp

/-- For real symmetric matrices the spectral constant is
`π ^ (m (m + 1) / 4) / ∏_{j=1}^m Γ(j / 2)`. -/
theorem spectralConstant_real :
    spectralConstant ℝ m =
      Real.pi ^ ((m : ℝ) * (m + 1) / 4) / ∏ j : Fin m, Real.Gamma ((j + 1) / 2) := by
  rw [spectralConstant_eq_prod_Gamma_div_Gamma, finrank_self, Nat.cast_one, one_mul,
    Real.Gamma_one_half_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.pow_sqrt_eq_rpow Real.pi_pos.le, ← mul_div_assoc,
    ← Real.rpow_add Real.pi_pos]
  simp only [mul_one_div]
  congr 2
  ring

/-- For complex Hermitian matrices the spectral constant is
`π ^ (m (m - 1) / 2) / ∏_{j=0}^{m-1} j!`. -/
theorem spectralConstant_complex :
    spectralConstant ℂ m = Real.pi ^ ((m : ℝ) * (m - 1) / 2) / ∏ j : Fin m, ((j : ℕ) ! : ℝ) := by
  rw [spectralConstant_eq_prod_Gamma_div_Gamma, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self two_ne_zero, Real.Gamma_one]
  simp only [mul_one, Real.Gamma_nat_eq_factorial, one_div, Finset.prod_inv_distrib]
  rw [← div_eq_mul_inv]
  congr 2
  ring

/-- For `0 × 0` matrices the spectral constant is `1`. -/
@[simp]
theorem spectralConstant_zero : spectralConstant 𝕜 0 = 1 := by
  simp [spectralConstant_def]

/-- For `1 × 1` matrices the spectral constant is `1`. -/
@[simp]
theorem spectralConstant_one : spectralConstant 𝕜 1 = 1 := by
  have hd : (0 : ℝ) < finrank ℝ 𝕜 := Nat.cast_pos.2 finrank_pos
  simp [spectralConstant_eq_prod_Gamma_div_Gamma, (Real.Gamma_pos_of_pos (half_pos hd)).ne']

/-! ### Integration in spectral coordinates -/

section Measure

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The integral of the standard Gaussian `exp (-‖X‖ ^ 2 / 2)` against the Frobenius volume. -/
private theorem lintegral_exp_neg_norm_sq :
    ∫⁻ X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜),
        ENNReal.ofReal (Real.exp (-(1 / 2 * ‖X‖ ^ 2))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (m / 2 : ℝ) *
        (2 * Real.pi) ^ (finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4)) := by
  have hdim : (finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ) / 2 =
      m / 2 + finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4 := by
    rw [selfAdjointCoordinates.toLinearEquiv.finrank_eq, finrank_prod, finrank_pi,
      finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_finStrictUpper,
      Fintype.card_fin, smul_eq_mul]
    push_cast [Nat.cast_choose_two]
    ring
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) (b := 1 / 2) (by norm_num)
  rw [hdim, div_div_eq_mul_div, div_one, mul_comm Real.pi, Real.rpow_add (by positivity)] at h
  simp only [neg_mul] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (by rw [h]; positivity)) (.of_forall fun _ ↦ Real.exp_nonneg _)]

/-- The integral of the eigenvalue weight of the standard Gaussian over the strictly decreasing
chamber is the Mehta integral divided by `m!`. -/
private theorem factorial_mul_setLIntegral_strictAnti (d m : ℕ) :
    (m ! : ℝ≥0∞) * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
        ENNReal.ofReal (|(vandermonde x).det| ^ d) *
          ENNReal.ofReal (Real.exp (-(1 / 2 * ∑ i, x i ^ 2))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (m / 2 : ℝ) *
        ∏ j : Fin m, Real.Gamma (1 + (j + 1) * (d / 2)) / Real.Gamma (1 + d / 2)) := by
  have h := lintegral_mehta one_pos (by positivity : (0 : ℝ) ≤ d / 2) m
  rw [Real.one_rpow, one_mul, ← Fin.prod_univ_eq_prod_range fun j ↦
    Real.Gamma (1 + (j + 1) * (d / 2)) / Real.Gamma (1 + d / 2)] at h
  rw [← h, volume_pi]
  simp only [mul_div_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast, ← ENNReal.ofReal_mul,
    pow_nonneg, abs_nonneg, mul_comm (Real.exp _)]
  refine (Probability.lintegral_pi_eq_factorial_mul_setLIntegral_setOf_strictAnti measurableSet_lt'
    fun σ x ↦ ?_).symm
  rw [abs_det_vandermonde_comp_perm]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun i ↦ x i ^ 2]

/-- **Integration in spectral coordinates with its constant.** For a nonnegative function `f`,
measurable almost everywhere, on the self-adjoint `m × m` matrices over `𝕜`, with
`d = finrank ℝ 𝕜`, `V` the Vandermonde determinant and `dU` the Haar probability measure,
`∫⁻ f dX = spectralConstant 𝕜 m · ∫⁻_{x₁ > ⋯ > xₘ} |V(x)| ^ d ∫⁻ f(U diag(x) U⋆) dU dx`. -/
theorem lintegral_coordVolume_spectral
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞}
    (hf : AEMeasurable f (coordVolume 𝕜 m)) :
    ∫⁻ X, f X ∂coordVolume 𝕜 m =
      ENNReal.ofReal (spectralConstant 𝕜 m) * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
        ENNReal.ofReal (|(vandermonde x).det| ^ finrank ℝ 𝕜) *
          ∫⁻ U, f (selfAdjointConj U (selfAdjointDiagonal x))
            ∂haarProb (unitaryGroup (Fin m) 𝕜) := by
  obtain ⟨c, -, hc⟩ := exists_lintegral_selfAdjoint_spectral (n := m) (𝕜 := 𝕜)
  set e : ℝ := finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4 with he
  set P : ℝ := ∏ j : Fin m,
    Real.Gamma (1 + (j + 1) * (finrank ℝ 𝕜 / 2)) / Real.Gamma (1 + finrank ℝ 𝕜 / 2) with hP
  have hPpos : 0 < P := Finset.prod_pos fun j _ ↦ by positivity
  -- Evaluate both sides at the standard Gaussian.
  have hgauss : ENNReal.ofReal ((2 * Real.pi) ^ (m / 2 : ℝ) * (2 * Real.pi) ^ e) =
      c * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
        ENNReal.ofReal (|(vandermonde x).det| ^ finrank ℝ 𝕜) *
          ENNReal.ofReal (Real.exp (-(1 / 2 * ∑ i, x i ^ 2))) := by
    rw [← lintegral_exp_neg_norm_sq (𝕜 := 𝕜), hc _ (by fun_prop)]
    congr 1
    refine setLIntegral_congr_fun isOpen_setOf_strictAnti.measurableSet fun x hx ↦ ?_
    simp only [← sum_orderedEigenvalues_sq, orderedEigenvalues_selfAdjointConj,
      orderedEigenvalues_selfAdjointDiagonal hx.antitone, lintegral_const, measure_univ, mul_one]
  have hcK : c = ENNReal.ofReal (m ! * (2 * Real.pi) ^ e * P⁻¹) := by
    have hM : 0 < (2 * Real.pi) ^ (m / 2 : ℝ) * P := by positivity
    refine (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [← factorial_mul_setLIntegral_strictAnti (finrank ℝ 𝕜) m, mul_left_comm, ← hgauss,
      factorial_mul_setLIntegral_strictAnti, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← hP]
    congr 1
    field_simp
  have hconst : ENNReal.ofReal (2 ^ (-e)) * c = ENNReal.ofReal (spectralConstant 𝕜 m) := by
    rw [hcK, ← ENNReal.ofReal_mul (by positivity), spectralConstant_def, ← he, hP,
      ← Finset.prod_inv_distrib, Real.mul_rpow two_pos.le Real.pi_pos.le, Real.rpow_neg two_pos.le]
    simp only [inv_div]
    field_simp
  rw [coordVolume_def, aemeasurable_smul_measure_iff
    (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hf
  rw [coordVolume_def, lintegral_smul_measure, smul_eq_mul, hc f hf, ← mul_assoc, hconst]

end Measure

end TauCeti.SelfAdjointMatrix
