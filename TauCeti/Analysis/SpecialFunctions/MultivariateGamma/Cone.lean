/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Coordinates
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Triangular
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The gamma integral on the positive definite cone

For a real symmetric or complex Hermitian matrix, integrate the generalized power
`vectorPower s` times the exponential of the negative trace against `invMeasure`.
Writing `d` for the real dimension of the field, the diagonal entries in triangular
coordinates give half-line Mellin integrals with parameters `s i - d i / 2` (zero-based).
The strict upper coordinates contribute independent Gaussians. This is the vector
analogue of `TauCeti.integral_lowerTriangle_det_rpow_mul_exp_neg_trace`, with complex
exponents and coordinate Lebesgue normalization. The diagonal integral uses
`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_Ioi`. Nonvanishing of the product gives
integrability in the stated region. Conversely, an integrable product has integrable
sections through almost every choice of the other coordinates.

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

variable (𝕜 m) in
/-- The gamma function of the cone for a vector of complex exponents, normalized using
the independent entries. The product defines it also outside the convergence region,
with the same convention at poles as `Complex.Gamma`. -/
def coneGammaVec (s : Fin m → ℂ) : ℂ :=
  (↑(π ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) : ℝ) : ℂ) *
    ∏ i, Complex.Gamma (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val))

/-- The product formula for the vector gamma function of the cone. -/
theorem coneGammaVec_def (s : Fin m → ℂ) :
    coneGammaVec 𝕜 m s = (↑(π ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) : ℝ) : ℂ) *
      ∏ i, Complex.Gamma (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) := (rfl)

/-- The empty product in rank zero is one. -/
@[simp] theorem coneGammaVec_zero (s : Fin 0 → ℂ) : coneGammaVec 𝕜 0 s = 1 := by
  simp [coneGammaVec_def]

/-- The gamma constant does not vanish in the region of absolute convergence. -/
theorem coneGammaVec_ne_zero {s : Fin m → ℂ}
    (hs : ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re) :
    coneGammaVec 𝕜 m s ≠ 0 := by
  rw [coneGammaVec_def]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos ?_)
  simpa using sub_pos.mpr (hs i)

variable (𝕜 m) in
/-- The scalar gamma function of the cone, given by a constant exponent vector. -/
def coneGamma (a : ℂ) : ℂ := coneGammaVec 𝕜 m fun _ ↦ a

/-- A constant exponent vector gives the scalar gamma function. -/
@[simp] theorem coneGammaVec_const (a : ℂ) :
    coneGammaVec 𝕜 m (fun _ ↦ a) = coneGamma 𝕜 m a := (rfl)

/-- The scalar gamma function in rank zero. -/
@[simp] theorem coneGamma_zero (a : ℂ) : coneGamma 𝕜 0 a = 1 := by
  rw [← coneGammaVec_const, coneGammaVec_zero]

/-- On real symmetric matrices with a real parameter this is the multivariate gamma function. -/
theorem coneGamma_real (a : ℝ) :
    coneGamma ℝ m a = (multivariateGamma m a : ℂ) := by
  rw [← coneGammaVec_const, coneGammaVec_def, multivariateGamma_def]
  simp only [finrank_self, Nat.cast_one, one_mul, one_div, inv_mul_eq_div,
    Complex.ofReal_mul, Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.Gamma_ofReal]

/-- The scalar gamma recurrence away from the initial pole of each factor. -/
theorem coneGamma_add_one {a : ℂ}
    (ha : ∀ i : Fin m, a ≠ ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) :
    coneGamma 𝕜 m (a + 1) =
      coneGamma 𝕜 m a * ∏ i : Fin m, (a - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) := by
  simp only [← coneGammaVec_const, coneGammaVec_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_sub_right_comm, Complex.Gamma_add_one _ (sub_ne_zero.mpr (ha i)), mul_comm]

/-- The exponential of the negative real trace, the damping factor of the gamma integral. -/
def etr (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  Real.exp (-RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace)

/-- The trace formula for `etr`. -/
theorem etr_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    etr X = Real.exp (-RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace) := (rfl)

/-- The damping factor is strictly positive everywhere. -/
theorem etr_pos (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : 0 < etr X := by
  rw [etr_def]
  exact Real.exp_pos _

/-- The damping factor converts sums to products. -/
theorem etr_add (X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    etr (X + Y) = etr X * etr Y := by
  simp [etr_def, Real.exp_add, mul_comm]

/-- The damping factor at zero. -/
@[simp] theorem etr_zero :
    etr (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) = 1 := by
  simp [etr_def]

private def diagFactor (z : ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun t ↦ 2 * ((t : ℂ) ^ (2 * z - 1) * Complex.exp (-(t : ℂ) ^ 2))

private theorem integral_diagFactor {z : ℂ} (hz : 0 < z.re) :
    ∫ t, diagFactor z t = Complex.Gamma z := by
  have h := integral_cpow_mul_cexp_neg_mul_sq_Ioi (b := 1) (by simp)
    (s := 2 * z) (by simpa [two_mul] using add_pos hz hz)
  simp only [neg_one_mul, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
    Complex.one_cpow, one_mul] at h
  rw [diagFactor, integral_indicator measurableSet_Ioi, integral_const_mul, h]
  ring

private theorem re_pos_of_integrable_diagFactor {z : ℂ}
    (h : Integrable (diagFactor z)) : 0 < z.re := by
  rw [diagFactor, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_ne_zero)] at h
  have h' := (integrableOn_Icc_iff_integrableOn_Ioc (b := 1)).2
    (IntegrableOn.mono_set h Ioc_subset_Ioi_self)
  have hc : ContinuousOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) ^ 2)) (Icc 0 1) := by fun_prop
  have hp : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * z - 1)) (Icc 0 1) := by
    refine (h'.mul_continuousOn hc isCompact_Icc).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    simp [mul_assoc, ← Complex.exp_add]
  have := (intervalIntegral.integrableOn_Ioo_cpow_iff one_pos).mp
    (hp.mono_set Ioo_subset_Icc_self)
  simp only [Complex.sub_re, two_mul, Complex.add_re, Complex.one_re] at this
  linarith

private theorem diagFactor_eq (i : Fin m) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    diagFactor (z - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) t =
      2 * (t : ℂ) ^ (1 + finrank ℝ 𝕜 * (m - 1 - i.val)) *
        Complex.exp (2 * (z + ↑(-dimDivRank 𝕜 m)) * Real.log t) * Real.exp (-t ^ 2) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hi : ((m - 1 - i.val : ℕ) : ℂ) = (m : ℂ) - 1 - i.val := by
    have := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : (t : ℂ) ^ (2 * (z - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) - 1) =
      (t : ℂ) ^ (1 + finrank ℝ 𝕜 * (m - 1 - i.val) : ℕ) *
        Complex.exp (2 * (z + ↑(-dimDivRank 𝕜 m)) * Real.log t) := by
    rw [← Complex.cpow_natCast, Complex.cpow_def_of_ne_zero ht', Complex.cpow_def_of_ne_zero ht',
      ← Complex.ofReal_log ht.le, ← Complex.exp_add, dimDivRank_def]
    push_cast
    rw [hi]
    congr 1
    ring
  rw [diagFactor, indicator_of_mem (mem_Ioi.mpr ht), hpow, Complex.ofReal_exp]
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

private def gammaPullback (s : Fin m → ℂ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ℂ :=
  (lowerChart 𝕜 m).indicator (fun B ↦ |(lowerGramPolar B).det| •
    ((ENNReal.ofReal (RCLike.re (lowerGram B : Matrix (Fin m) (Fin m) 𝕜).det ^
      (-dimDivRank 𝕜 m))).toReal • ((etr (lowerGram B) : ℂ) * vectorPower s (lowerGram B)))) A

private theorem gammaPullback_eq (s : Fin m → ℂ) (x : SelfAdjointCoordinates m 𝕜) :
    gammaPullback s (selfAdjointCoordinates.symm x) =
      (∏ i, diagFactor (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) (x.1 i)) *
        ↑(Real.exp (-(∑ ij, ‖x.2 ij‖ ^ 2))) := by
  have hmem : selfAdjointCoordinates.symm x ∈ lowerChart 𝕜 m ↔ ∀ i, 0 < x.1 i := by
    simp [mem_lowerChart]
  rw [gammaPullback]
  by_cases hx : ∀ i, 0 < x.1 i
  · have ha := hmem.mpr hx
    -- Separate the exponential of the trace before collecting powers of each diagonal.
    rw [indicator_of_mem ha, det_lowerGramPolar, abs_of_pos (lowerJacobian_pos ha),
      mul_comm (↑(etr _) : ℂ), ← smul_mul_assoc, weighted_vectorPower_lowerGram ha,
      Complex.real_smul, lowerJacobian_def, etr_def, re_trace_lowerGram_selfAdjointCoordinates_symm,
      neg_add_rev, Real.exp_add, ← Finset.sum_neg_distrib (f := fun i ↦ x.1 i ^ 2),
      Real.exp_sum]
    rw [Finset.prod_congr rfl (fun i _ ↦ diagFactor_eq (𝕜 := 𝕜) i (s i) (hx i))]
    simp only [coe_selfAdjointCoordinates_symm_apply_diag, RCLike.ofReal_re, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    rw [indicator_of_notMem (mt hmem.mp hx),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagFactor, hi]), zero_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **The gamma integral of the cone** for complex vector exponents, in the normalization
where the independent entries carry product Lebesgue measure. The shift at index `i`
is `i / 2` over the reals and `i` over the complex numbers, starting at index zero. -/
theorem integral_vectorPower {s : Fin m → ℂ}
    (hs : ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re) :
    ∫ X, (etr X : ℂ) * vectorPower s X ∂invMeasure 𝕜 m = coneGammaVec 𝕜 m s := by
  have hmeas := (isOpen_lowerChart 𝕜 m).measurableSet
  have hpull : ∫ X, (etr X : ℂ) * vectorPower s X ∂invMeasure 𝕜 m =
      ∫ A, gammaPullback s A ∂coordVolume 𝕜 m := by
    rw [invMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← (bijOn_lowerGram 𝕜 m).image_eq,
      integral_image_eq_integral_abs_det_fderiv_smul _ hmeas
        (fun A _ ↦ (hasFDerivAt_lowerGram A).hasFDerivWithinAt) (bijOn_lowerGram 𝕜 m).injOn]
    exact (integral_indicator hmeas).symm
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

-- Fix all diagonal entries except the one under test at a positive tuple where the
-- section is integrable. At such a tuple none of the other factors vanishes.
private theorem re_pos_of_integrable_prod_diagFactor {z : Fin m → ℂ}
    (h : Integrable fun y : Fin m → ℝ ↦ ∏ i, diagFactor (z i) (y i)) (i : Fin m) :
    0 < (z i).re := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    have hsep :=
      (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).symm.integrable_comp_of_integrable h
    rw [Measure.volume_eq_prod] at hsep
    simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove] at hsep
    have ho : IsOpen {y : Fin n → ℝ | ∀ j, 0 < y j} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
    have hpos := ho.measure_pos volume ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    obtain ⟨y, hy, hint⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae hsep.prod_left_ae)
    have hne : (∏ j, diagFactor (z (i.succAbove j)) (y j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [diagFactor, indicator_of_mem (mem_Ioi.mpr (hy j))]
      exact mul_ne_zero two_ne_zero (mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (hy j).ne')))
        (Complex.exp_ne_zero _))
    exact re_pos_of_integrable_diagFactor
      ((integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hne) _).mp hint)

/-- **Sharp absolute convergence of the gamma integral.** Each shifted exponent must
have strictly positive real part. Even one equality at the boundary gives divergence. -/
theorem integrable_vectorPower_iff (s : Fin m → ℂ) :
    Integrable (fun X ↦ (etr X : ℂ) * vectorPower s X) (invMeasure 𝕜 m) ↔
      ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ Integrable.of_integral_ne_zero ?_⟩
  · have hmeas := (isOpen_lowerChart 𝕜 m).measurableSet
    rw [invMeasure_def, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← IntegrableOn,
      ← (bijOn_lowerGram 𝕜 m).image_eq, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _
        hmeas (fun A _ ↦ (hasFDerivAt_lowerGram A).hasFDerivWithinAt)
        (bijOn_lowerGram 𝕜 m).injOn] at h
    have hp : Integrable (gammaPullback s) (coordVolume 𝕜 m) :=
      (integrable_indicator_iff hmeas).mpr h
    have hprod := measurePreserving_selfAdjointCoordinates_symm.integrable_comp_of_integrable hp
    simp only [Measure.volume_eq_prod, Function.comp_def, gammaPullback_eq] at hprod
    let z (i : Fin m) := s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)
    have hd : Integrable (fun y : Fin m → ℝ ↦ ∏ i, diagFactor (z i) (y i)) :=
      integrable_left_of_mul_prod_of_ae_ne_zero
        (g := fun y : FinStrictUpper m → 𝕜 ↦ (Real.exp (-(∑ ij, ‖y ij‖ ^ 2)) : ℂ))
        hprod (ae_of_all _ fun _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    intro i
    simpa [z] using re_pos_of_integrable_prod_diagFactor hd i
  · rw [integral_vectorPower hs]
    exact coneGammaVec_ne_zero hs

end TauCeti.SelfAdjointMatrix
