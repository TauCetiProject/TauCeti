/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Coordinates
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Triangular
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The gamma integral on the positive definite cone

For a real symmetric or complex Hermitian matrix, integrate the generalized power
`vectorPower s` times the exponential of the negative trace against `invMeasure`.
Write `d` for the real dimension of the field and index the exponents from zero.
The integral converges absolutely exactly when `Re (s i) > d i / 2` for every `i`.
Its value there is `π ^ (d m (m - 1) / 4) ∏ᵢ Γ(s i - d i / 2)`, with product Lebesgue
measure on the independent entries. This extends the method of
`TauCeti.integral_lowerTriangle_det_rpow_mul_exp_neg_trace` to vector exponents, using
`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_Ioi` for the diagonal factors.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Theorem VII.1.1, p. 123
  (with trace-form volume).
* S. G. Gindikin, *Analysis in homogeneous domains*, Theorem 2.1, p. 22.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal Real TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

private def diagKernel (z : ℂ) : ℝ → ℂ := fun t ↦
  2 * ((t : ℂ) ^ (2 * z - 1) * Complex.exp (-(t : ℂ) ^ 2))

private def diagFactor (z : ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (diagKernel z)

private theorem integral_diagFactor {z : ℂ} (hz : 0 < z.re) :
    ∫ t, diagFactor z t = Complex.Gamma z := by
  have h := integral_cpow_mul_cexp_neg_mul_sq_Ioi (b := 1) (by simp)
    (s := 2 * z) (by simpa [two_mul] using add_pos hz hz)
  simp only [neg_one_mul, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
    Complex.one_cpow, one_mul] at h
  unfold diagFactor diagKernel
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, h]
  ring

private theorem re_pos_of_integrable_diagFactor {z : ℂ}
    (h : Integrable (diagFactor z)) : 0 < z.re := by
  unfold diagFactor diagKernel at h
  rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_ne_zero)] at h
  have h' := (integrableOn_cpow_mul_cexp_neg_mul_sq_Ioi_iff (b := 1) (s := 2 * z)).mp
    (by simpa [IntegrableOn] using h)
  simpa using h'.1

private theorem diagKernel_eq (i : Fin m) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    diagKernel (z - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) t =
      2 * (t : ℂ) ^ (1 + finrank ℝ 𝕜 * (m - 1 - i.val)) *
        Complex.exp (2 * (z + ↑(-dimDivRank 𝕜 m)) * Real.log t) * Real.exp (-t ^ 2) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hi : ((m - 1 - i.val : ℕ) : ℂ) = (m : ℂ) - 1 - i.val := by
    have := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : (t : ℂ) ^ (2 * (z - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) - 1) =
      (t : ℂ) ^ (1 + finrank ℝ 𝕜 * (m - 1 - i.val) : ℕ) *
        Complex.exp (2 * (z + ↑(-dimDivRank 𝕜 m)) * Real.log t) := by
    rw [← Complex.cpow_natCast]
    simp only [Complex.cpow_def_of_ne_zero ht', ← Complex.ofReal_log ht.le, ← Complex.exp_add,
      dimDivRank_def]
    push_cast
    rw [hi]
    congr 1
    ring
  rw [diagKernel, hpow, Complex.ofReal_exp]
  push_cast
  ring

-- Absorb the density of the invariant measure into the common shift of the exponents.
private theorem weighted_vectorPower_lowerGram
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : A ∈ lowerChart 𝕜 m) (s : Fin m → ℂ) :
    (ENNReal.ofReal (RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^
      (-dimDivRank 𝕜 m))).toReal • vectorPower s (lowerGram A) =
      ∏ i, Complex.exp (2 * (s i + ↑(-dimDivRank 𝕜 m)) *
        Real.log (RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i))) := by
  have hd := fun i ↦ ((mem_lowerChart.mp hA) i).ne'
  have hpos : 0 < RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det := by
    rw [← leadingMinor_last]
    exact leadingMinor_pos (posDef_lowerGram hd) _
  have hw : (↑(RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^
      (-dimDivRank 𝕜 m) : ℝ) : ℂ) =
      vectorPower (fun _ ↦ ↑(-dimDivRank 𝕜 m)) (lowerGram A) := by
    rw [vectorPower_const, Real.rpow_def_of_pos hpos, Complex.ofReal_exp, Complex.ofReal_mul,
      mul_comm]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _), Complex.real_smul, hw,
    mul_comm, ← vectorPower_add, vectorPower_lowerGram hd]
  simp only [Pi.add_apply]

-- The triangular Jacobian times the pullback of the invariant density.
private def chartWeight (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  ENNReal.ofReal (lowerJacobian A) *
    ENNReal.ofReal (RCLike.re (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m))

private def gammaPullback (s : Fin m → ℂ) :=
  (lowerChart 𝕜 m).indicator fun A ↦
    (chartWeight A).toReal • ((etr (lowerGram A) : ℂ) * vectorPower s (lowerGram A))

private theorem gammaPullback_eq (s : Fin m → ℂ) (x : SelfAdjointCoordinates m 𝕜) :
    gammaPullback s (selfAdjointCoordinates.symm x) =
      (∏ i, diagFactor (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) (x.1 i)) *
        ↑(Real.exp (-(∑ ij, ‖x.2 ij‖ ^ 2))) := by
  let p (i : Fin m) (y : SelfAdjointCoordinates m 𝕜) := y.1 i
  let g (i : Fin m) := diagKernel (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) ∘ p i
  have hmem : (⋂ i ∈ Finset.univ, p i ⁻¹' Ioi 0) =
      selfAdjointCoordinates.symm ⁻¹' lowerChart 𝕜 m := by
    ext y
    simp [p, mem_lowerChart]
  have hprod := prod_indicator_apply Finset.univ (fun i ↦ p i ⁻¹' Ioi 0) g x
  simp only [g, indicator_comp_right, hmem] at hprod
  simp only [diagFactor]
  rw [gammaPullback, ← indicator_comp_right selfAdjointCoordinates.symm, hprod,
    ← indicator_mul_left _ _ (fun y : SelfAdjointCoordinates m 𝕜 ↦
      (Real.exp (-(∑ ij, ‖y.2 ij‖ ^ 2)) : ℂ))]
  refine congrFun (indicator_congr ?_) x
  intro y hy
  have ha : selfAdjointCoordinates.symm y ∈ lowerChart 𝕜 m := hy
  have hx : ∀ i, 0 < y.1 i := by simpa [mem_lowerChart] using ha
  have htrace : etr (lowerGram (selfAdjointCoordinates.symm y)) =
      Real.exp (-(∑ ij, ‖y.2 ij‖ ^ 2)) * ∏ i, Real.exp (-(y.1 i) ^ 2) := by
    rw [etr_def, re_trace_lowerGram_selfAdjointCoordinates_symm, neg_add_rev, Real.exp_add,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hjac : (ENNReal.ofReal (lowerJacobian (selfAdjointCoordinates.symm y))).toReal =
      2 ^ m * ∏ i, y.1 i ^ (1 + finrank ℝ 𝕜 * (m - 1 - i.val)) := by
    rw [ENNReal.toReal_ofReal (lowerJacobian_pos ha).le]
    simp [lowerJacobian_def]
  simp only [Function.comp_apply, chartWeight, ENNReal.toReal_mul,
    mul_smul, ← mul_smul_comm, weighted_vectorPower_lowerGram ha, htrace, hjac,
    Finset.prod_apply, p]
  rw [Finset.prod_congr rfl (fun i _ ↦ diagKernel_eq (𝕜 := 𝕜) i (s i) (hx i))]
  simp only [Complex.real_smul, coe_selfAdjointCoordinates_symm_apply_diag, RCLike.ofReal_re,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

private theorem measurable_chartWeight :
    Measurable (chartWeight (𝕜 := 𝕜) (m := m)) := by
  have h : Continuous (lowerGram (𝕜 := 𝕜) (m := m)) :=
    continuous_iff_continuousAt.mpr fun A ↦ (hasFDerivAt_lowerGram A).continuousAt
  have hj : Continuous (lowerJacobian (𝕜 := 𝕜) (m := m)) := by
    change Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ lowerJacobian A
    simp only [lowerJacobian_def]
    exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      (RCLike.continuous_re.comp (continuous_subtypeVal.matrix_elem i i)).pow _)
  exact hj.measurable.ennreal_ofReal.mul
    (((RCLike.continuous_re.comp (continuous_subtypeVal.comp h).matrix_det).measurable.pow_const
      _).ennreal_ofReal)

private theorem measurePreserving_lowerGram :
    MeasurePreserving lowerGram
      (((coordVolume 𝕜 m).restrict (lowerChart 𝕜 m)).withDensity chartWeight) (invMeasure 𝕜 m) := by
  have hg : Measurable (lowerGram (𝕜 := 𝕜) (m := m)) :=
    (continuous_iff_continuousAt.mpr fun A ↦ (hasFDerivAt_lowerGram A).continuousAt).measurable
  refine ⟨hg, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hg, lintegral_withDensity_eq_lintegral_mul _
    (g := fun A ↦ f (lowerGram A)) measurable_chartWeight (hf.comp hg),
    lintegral_invMeasure, lintegral_posCone_eq_lowerChart]
  simp only [Pi.mul_apply, chartWeight, mul_assoc]

/-- **The gamma integral of the cone** for complex vector exponents, in the normalization
where the independent entries carry product Lebesgue measure. The shift at index `i`
is `i / 2` over the reals and `i` over the complex numbers, starting at index zero. -/
theorem integral_vectorPower {s : Fin m → ℂ}
    (hs : ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re) :
    ∫ X, (etr X : ℂ) * vectorPower s X ∂invMeasure 𝕜 m = coneGammaVec 𝕜 m s := by
  have hpull : ∫ X, (etr X : ℂ) * vectorPower s X ∂invMeasure 𝕜 m =
      ∫ A, gammaPullback s A ∂coordVolume 𝕜 m := by
    have hg := measurePreserving_lowerGram (𝕜 := 𝕜) (m := m)
    rw [← hg.map_eq, integral_map hg.measurable.aemeasurable,
      integral_withDensity_eq_integral_toReal_smul measurable_chartWeight
        (ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    · exact (integral_indicator (isOpen_lowerChart 𝕜 m).measurableSet).symm
    · apply Measurable.aestronglyMeasurable
      simp only [vectorPower_def, leadingMinor_def, Matrix.leadingBlock_eq_submatrix]
      fun_prop
  have he : MeasurableEmbedding (selfAdjointCoordinates (n := m) (𝕜 := 𝕜)).symm :=
    selfAdjointCoordinates.symm.toHomeomorph.measurableEmbedding
  rw [hpull, ← measurePreserving_selfAdjointCoordinates_symm.integral_comp he]
  simp_rw [gammaPullback_eq]
  let z (i : Fin m) := s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)
  have hz (i : Fin m) : 0 < (z i).re := by simpa [z] using sub_pos.mpr (hs i)
  have hg := integral_gaussian_finStrictUpper (m := m) (𝕜 := 𝕜) zero_lt_one
  simp only [neg_one_mul, div_one] at hg
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun y : Fin m → ℝ ↦ ∏ i, diagFactor (z i) (y i))
    (fun y : FinStrictUpper m → 𝕜 ↦ (Real.exp (-(∑ ij, ‖y ij‖ ^ 2)) : ℂ)),
    integral_fintype_prod_volume_eq_prod (fun i ↦ diagFactor (z i)),
    integral_complex_ofReal, hg, coneGammaVec_def, mul_comm]
  simp_rw [integral_diagFactor (hz _), z]

/-- **Sharp absolute convergence of the gamma integral.** Each shifted exponent must
have strictly positive real part. Even one equality at the boundary gives divergence. -/
theorem integrable_vectorPower_iff (s : Fin m → ℂ) :
    Integrable (fun X ↦ (etr X : ℂ) * vectorPower s X) (invMeasure 𝕜 m) ↔
      ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ Integrable.of_integral_ne_zero ?_⟩
  · have hp := measurePreserving_lowerGram.integrable_comp_of_integrable h
    rw [integrable_withDensity_iff_integrable_smul' measurable_chartWeight
      (ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)] at hp
    have hpull : Integrable (gammaPullback s) (coordVolume 𝕜 m) :=
      (integrable_indicator_iff (isOpen_lowerChart 𝕜 m).measurableSet).mpr hp
    have hprod := measurePreserving_selfAdjointCoordinates_symm.integrable_comp_of_integrable hpull
    simp only [Measure.volume_eq_prod, Function.comp_def, gammaPullback_eq] at hprod
    let z (i : Fin m) := s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)
    have hd : Integrable (fun y : Fin m → ℝ ↦ ∏ i, diagFactor (z i) (y i)) :=
      integrable_left_of_mul_prod_of_ae_ne_zero
        (g := fun y : FinStrictUpper m → 𝕜 ↦ (Real.exp (-(∑ ij, ‖y ij‖ ^ 2)) : ℂ))
        hprod (ae_of_all _ fun _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    intro i
    have hi : Integrable (diagFactor (z i)) := by
      refine integrable_of_integrable_fin_prod (μ := fun _ ↦ volume) (f := fun j ↦ diagFactor (z j))
        hd i fun j _ ↦ ⟨Ioi 0, measurableSet_Ioi, (by simp), fun t ht ↦ ?_⟩
      rw [diagFactor, indicator_of_mem ht, diagKernel]
      exact mul_ne_zero two_ne_zero (mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne')))
        (Complex.exp_ne_zero _))
    simpa [z] using re_pos_of_integrable_diagFactor hi
  · rw [integral_vectorPower hs]
    exact coneGammaVec_ne_zero hs

end TauCeti.SelfAdjointMatrix
