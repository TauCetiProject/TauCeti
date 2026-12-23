/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Inhomogeneous
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.ODE.ScalarLinear.Forcing
public import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Truncation
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Maximal regularity of forced diagonal heat in ℓ²

For integrable forcing and `1 ≤ p < ∞`, the Duhamel integral in `ℓᵖ` has scalar
convolution coordinates. For time-`L²` forcing in `ℓ²`, it has an almost-everywhere time
derivative and negated generator value in `L²`. Their sum equals the forcing, and the
sum of their squared norms integrates to at most the forcing energy.

The proof assembles the derivative and negated generator from their square-summable
coordinates and identifies the integral of the derivative with the Duhamel response.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Set Filter TauCeti.ScalarLinear lp
open scoped ENNReal NNReal Interval lp

namespace TauCeti.Semigroups

variable {iota : Type*}

namespace DiagonalHeat

/-- Coefficients of the zero-initial-data heat response. -/
def responseCoeff {p : ℝ≥0∞} (lambda : iota → NNReal) (F : ℝ → lp (fun _ : iota ↦ ℝ) p)
    (t : ℝ) (i : iota) : ℝ :=
  spectralMode (lambda i) 0 0 (fun s ↦ F s i) t

/-- The scalar integrating-factor formula for the response coordinate. -/
theorem responseCoeff_def {p : ℝ≥0∞} (lambda : iota → NNReal) (F : ℝ → lp (fun _ : iota ↦ ℝ) p)
    (t : ℝ) (i : iota) :
    responseCoeff lambda F t i = spectralMode (lambda i) 0 0 (fun s ↦ F s i) t := (rfl)

/-- The zero-initial-data response vanishes at time zero in each coordinate. -/
@[simp] theorem responseCoeff_zero {p : ℝ≥0∞} (lambda : iota → NNReal)
    (F : ℝ → lp (fun _ : iota ↦ ℝ) p) (i : iota) : responseCoeff lambda F 0 i = 0 := by
  rw [responseCoeff_def, spectralMode_self]

/-- The explicit scalar heat response multiplied by its nonnegative spectral parameter. -/
private def negGeneratorCoeff (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ))
    (t : ℝ) (i : iota) : ℝ :=
  (lambda i : ℝ) * responseCoeff lambda F t i

/-- The forcing coefficient minus the negated generator response. -/
private def derivativeCoeff (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ))
    (t : ℝ) (i : iota) : ℝ :=
  F t i - negGeneratorCoeff lambda F t i

/-- The scalar time derivative in terms of the integrating-factor solution. -/
private theorem derivativeCoeff_eq (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ))
    (t : ℝ) (i : iota) :
    derivativeCoeff lambda F t i = F t i - lambda i * spectralMode (lambda i) 0 0 (F · i) t :=
  rfl

/-- Decode the negated generator coefficients where square summable, and return zero otherwise. -/
private def negGeneratorState (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ))
    (t : ℝ) : ℓ²(iota, ℝ) :=
  lp.ofCoeffs 2 (negGeneratorCoeff lambda F t)

/-- Decode the derivative coefficients where square summable, with zero off that domain. -/
private def derivativeState (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ))
    (t : ℝ) : ℓ²(iota, ℝ) :=
  lp.ofCoeffs 2 (derivativeCoeff lambda F t)

/-- The zero-initial-value response, as an actual Bochner integral in the state space. -/
private def responseState (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ)) (t : ℝ) : ℓ²(iota, ℝ) :=
  ∫ s in (0 : ℝ)..t, derivativeState lambda F s

/-- The scalar response to time-integrable forcing is continuous at every closed-interval time. -/
theorem continuousOn_responseCoeff_of_integrableOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℝ} {F : ℝ → lp (fun _ : iota ↦ ℝ) p} (hF : IntegrableOn F (Ioc 0 T))
    (lambda : iota → NNReal) (i : iota) :
    ContinuousOn (fun t ↦ responseCoeff lambda F t i) (Icc (0 : ℝ) T) := by
  by_cases hT : 0 ≤ T
  swap
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hT)]
  have hfi : IntervalIntegrable (fun t ↦ F t i) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    simpa only [IntegrableOn, lp.evalCLM_apply] using
      ((lp.evalCLM ℝ (fun _ : iota ↦ ℝ) p i).integrable_comp hF)
  simpa only [responseCoeff, uIcc_of_le hT] using
    (absolutelyContinuousOnInterval_spectralMode
      (lambda := (lambda i : ℝ)) (a := 0) (c := 0) hfi).continuousOn

/-- For time-`L²` forcing, each negated generator coefficient is continuous on the closed
interval. -/
private theorem continuousOn_negGeneratorCoeff_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) (i : iota) :
    ContinuousOn (fun t ↦ negGeneratorCoeff lambda F t i) (Icc (0 : ℝ) T) :=
  continuousOn_const.mul (continuousOn_responseCoeff_of_integrableOn
    (hF.integrable (by norm_num)) lambda i)

/-- Each negated generator coefficient is almost everywhere strongly measurable in time. -/
private theorem aestronglyMeasurable_negGeneratorCoeff_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) (i : iota) :
    AEStronglyMeasurable (fun t ↦ negGeneratorCoeff lambda F t i) (volume.restrict (Ioc 0 T)) :=
  ((continuousOn_negGeneratorCoeff_of_memLp hF lambda i).mono
    Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

/-- Each derivative coefficient is almost everywhere strongly measurable for time-`L²` forcing. -/
private theorem aestronglyMeasurable_derivativeCoeff_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) (i : iota) :
    AEStronglyMeasurable (fun t ↦ derivativeCoeff lambda F t i) (volume.restrict (Ioc 0 T)) :=
  (hF.eval_lp i).aestronglyMeasurable.sub
    (aestronglyMeasurable_negGeneratorCoeff_of_memLp hF lambda i)

private theorem scalar_lintegral_energy_le_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) (i : iota) :
    (∫⁻ t, ENNReal.ofReal (derivativeCoeff lambda F t i ^ 2) ∂(volume.restrict (Ioc 0 T))) +
        (∫⁻ t, ENNReal.ofReal (negGeneratorCoeff lambda F t i ^ 2) ∂(volume.restrict (Ioc 0 T))) ≤
      ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂(volume.restrict (Ioc 0 T)) := by
  simp only [derivativeCoeff_eq, negGeneratorCoeff, responseCoeff_def]
  simpa only [zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero, add_zero] using
    (spectralMode_lintegral_energy_le_of_memLp (a := 0) (c := 0)
      (lambda i).coe_nonneg (hF.eval_lp i))

/-- The scalar response vanishes outside the almost everywhere support of the forcing. -/
theorem responseCoeff_eq_zero_of_ae_support {p : ℝ≥0∞}
    {T t : ℝ} {F : ℝ → lp (fun _ : iota ↦ ℝ) p} {s : Set iota}
    (hsupp : ∀ᵐ r ∂volume.restrict (Ioc 0 T), ∀ i ∉ s, F r i = 0)
    (lambda : iota → NNReal) (ht : t ∈ Icc (0 : ℝ) T) {i : iota} (hi : i ∉ s) :
    responseCoeff lambda F t i = 0 := by
  rw [responseCoeff_def, spectralMode_eq_exp_mul_add_integral, mul_zero, zero_add,
    intervalIntegral.integral_of_le ht.1]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hsupp]
    with r hr
  simp [hr i hi]

/-- The forcing and both response coefficient families have a common countable time-essential
support. Outside it, the scalar responses vanish throughout the forward interval. -/
private theorem exists_countable_coeff_support {T : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal) :
    ∃ s : Set iota, s.Countable ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i ∉ s, derivativeCoeff lambda F t i = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i ∉ s, negGeneratorCoeff lambda F t i = 0) := by
  obtain ⟨s, hs, hsupp⟩ := hF.aestronglyMeasurable.exists_countable_lp_support (by norm_num)
  have hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i ∉ s, negGeneratorCoeff lambda F t i = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro i hi
    rw [negGeneratorCoeff, responseCoeff_eq_zero_of_ae_support hsupp lambda
      (Ioc_subset_Icc_self ht) hi, mul_zero]
  refine ⟨s, hs, ?_, hG⟩
  filter_upwards [hsupp, hG] with t hFt hGt
  intro i hi
  rw [derivativeCoeff, hFt i hi, hGt i hi, sub_self]

/-- The integrated derivative and negated-generator coefficient energies are bounded by the
forcing energy. -/
private theorem lintegral_derivativeCoeff_add_negGeneratorCoeff_le
    {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    (∫⁻ t in Ioc 0 T, ∑' i, ‖derivativeCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal) +
        (∫⁻ t in Ioc 0 T, ∑' i, ‖negGeneratorCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal) ≤
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖F t‖ ^ 2) := by
  obtain ⟨s, hs, hD, hA⟩ := exists_countable_coeff_support hF lambda
  have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [hs.lintegral_tsum_of_ae_support
    (hD.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
    (fun i ↦ (aestronglyMeasurable_derivativeCoeff_of_memLp hF lambda i).eNorm.pow_const _),
    hs.lintegral_tsum_of_ae_support
      (hA.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
      (fun i ↦ (aestronglyMeasurable_negGeneratorCoeff_of_memLp hF lambda i).eNorm.pow_const _)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_sq_eq_ofReal_sq]
  calc
    _ = ∑' i, ((∫⁻ t in Ioc 0 T, ENNReal.ofReal (derivativeCoeff lambda F t i ^ 2)) +
        (∫⁻ t in Ioc 0 T, ENNReal.ofReal (negGeneratorCoeff lambda F t i ^ 2))) :=
      tsum_add.symm
    _ ≤ ∑' i, ∫⁻ t, ENNReal.ofReal (F t i ^ 2) ∂(volume.restrict (Ioc 0 T)) :=
      tsum_le_tsum (scalar_lintegral_energy_le_of_memLp hF lambda)
    _ = ∫⁻ t in Ioc 0 T, ‖F t‖ₑ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_sq_eq_ofReal_sq] using
        hF.aestronglyMeasurable.tsum_lintegral_enorm_rpow_eval (by norm_num)
    _ = _ := lintegral_congr fun _ ↦ by rw [← Real.enorm_sq_eq_ofReal_sq, eNorm_norm]

/-- The integrated square sum of negated-generator coefficients is finite. -/
private theorem lintegral_negGeneratorCoeff_lt_top {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    (∫⁻ t in Ioc 0 T, ∑' i, ‖negGeneratorCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal) < ∞ :=
  lt_of_le_of_lt
    ((le_add_left le_rfl).trans
      (lintegral_derivativeCoeff_add_negGeneratorCoeff_le hF lambda))
    (hF.norm.integrable_sq.lintegral_lt_top)

/-- The integrated square sum of derivative coefficients is finite. -/
private theorem lintegral_derivativeCoeff_lt_top {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    (∫⁻ t in Ioc 0 T, ∑' i, ‖derivativeCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal) < ∞ :=
  lt_of_le_of_lt
    ((le_add_right le_rfl).trans
      (lintegral_derivativeCoeff_add_negGeneratorCoeff_le hF lambda))
    (hF.norm.integrable_sq.lintegral_lt_top)

/-- Both sums of coefficient energies are a.e. measurable on the time interval. -/
private theorem aemeasurable_tsum_coeff_energy_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    AEMeasurable (fun t ↦ ∑' i, ‖derivativeCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (volume.restrict (Ioc 0 T)) ∧
    AEMeasurable (fun t ↦ ∑' i, ‖negGeneratorCoeff lambda F t i‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (volume.restrict (Ioc 0 T)) := by
  obtain ⟨s, hs, hD, hA⟩ := exists_countable_coeff_support hF lambda
  have hmeas {a : ℝ → iota → ℝ}
      (hsupp : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i ∉ s, a t i = 0)
      (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) (volume.restrict (Ioc 0 T))) :
      AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ (2 : ℝ≥0∞).toReal)
        (volume.restrict (Ioc 0 T)) :=
    hs.aemeasurable_tsum_of_ae_support
      (hsupp.mono fun t ht i hi ↦ by simp [ht i hi]) fun i ↦ (ha i).eNorm.pow_const _
  exact ⟨hmeas hD (aestronglyMeasurable_derivativeCoeff_of_memLp hF lambda),
    hmeas hA (aestronglyMeasurable_negGeneratorCoeff_of_memLp hF lambda)⟩

/-- The derivative coefficients are square summable outside one null set. -/
private theorem ae_memℓp_derivativeCoeff {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Memℓp (derivativeCoeff lambda F t) 2 :=
  ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top (by norm_num)
    (aemeasurable_tsum_coeff_energy_of_memLp hF lambda).1
    (lintegral_derivativeCoeff_lt_top hF lambda)

/-- The negated generator coefficients are square summable outside one null set. -/
private theorem ae_memℓp_negGeneratorCoeff {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Memℓp (negGeneratorCoeff lambda F t) 2 :=
  ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top (by norm_num)
    (aemeasurable_tsum_coeff_energy_of_memLp hF lambda).2
    (lintegral_negGeneratorCoeff_lt_top hF lambda)

/-- The decoded negated generator is square integrable in time. -/
private theorem memLp_negGeneratorState_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    MemLp (negGeneratorState lambda F) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨s, hs, _, hA⟩ := exists_countable_coeff_support hF lambda
  exact memLp_ofCoeffs (by norm_num) hs hA
    (aestronglyMeasurable_negGeneratorCoeff_of_memLp hF lambda)
    (lintegral_negGeneratorCoeff_lt_top hF lambda)

/-- The decoded derivative is square-integrable in time. -/
private theorem memLp_derivativeState_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) : MemLp (derivativeState lambda F) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨s, hs, hD, _⟩ := exists_countable_coeff_support hF lambda
  exact memLp_ofCoeffs (by norm_num) hs hD (aestronglyMeasurable_derivativeCoeff_of_memLp hF lambda)
    (lintegral_derivativeCoeff_lt_top hF lambda)

/-- On a finite forward interval the constructed time-L² derivative is Bochner integrable. -/
private theorem intervalIntegrable_derivativeState_of_memLp {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    IntervalIntegrable (derivativeState lambda F) volume 0 T :=
  (memLp_derivativeState_of_memLp hF lambda).intervalIntegrable_of_Ioc (by norm_num) hT

/-- Almost everywhere, every decoded derivative coordinate equals its scalar formula. -/
private theorem ae_derivativeState_apply_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ i,
      derivativeState lambda F t i = derivativeCoeff lambda F t i := by
  have hm := ae_memℓp_derivativeCoeff hF lambda
  filter_upwards [hm] with t ht
  intro i
  exact lp.ofCoeffs_apply ht i

/-- Every coordinate of the Bochner response is the actual scalar mode. -/
private theorem responseState_apply_of_memLp {T t : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    responseState lambda F t i = responseCoeff lambda F t i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hDt : IntervalIntegrable (derivativeState lambda F) volume 0 t :=
    (intervalIntegrable_derivativeState_of_memLp hT hF lambda).mono_set
      (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht))
  have hcoeff : (fun s ↦ derivativeState lambda F s i) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s ↦ derivativeCoeff lambda F s i) :=
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
      (ae_derivativeState_apply_of_memLp hF lambda)).mono (fun s hs => hs i)
  have hfi := (hF.eval_lp i).intervalIntegrable_of_Ioc (by norm_num) hT
  have hscalar := spectralMode_eq_add_integral_sub_mul
    (lambda := (lambda i : ℝ)) (a := 0) (c := 0)
    (hfi.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht)))
  calc
    responseState lambda F t i = ∫ s in (0 : ℝ)..t, derivativeState lambda F s i := by
      unfold responseState
      simpa only [lp.evalCLM_apply] using
        ((lp.evalCLM ℝ (fun _ : iota ↦ ℝ) 2 i).intervalIntegral_comp_comm hDt).symm
    _ = ∫ s in (0 : ℝ)..t, derivativeCoeff lambda F s i := by
      apply intervalIntegral.integral_congr_ae_restrict
      simpa only [uIoc_of_le ht.1] using hcoeff
    _ = responseCoeff lambda F t i := by
      simp only [derivativeCoeff_eq, responseCoeff_def]
      simpa only [zero_add] using hscalar.symm

/-- The derivative and negated generator states sum to the forcing outside one null set. -/
private theorem derivativeState_add_negGeneratorState_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      derivativeState lambda F t + negGeneratorState lambda F t = F t := by
  have hD := ae_memℓp_derivativeCoeff hF lambda
  have hA := ae_memℓp_negGeneratorCoeff hF lambda
  filter_upwards [hD, hA] with t htD htA
  apply lp.ext
  funext i
  rw [FunLike.coe_add, Pi.add_apply, derivativeState, negGeneratorState,
    lp.ofCoeffs_apply htD, lp.ofCoeffs_apply htA]
  exact sub_add_cancel _ _

/-- The negated generator value has the response coordinates times the multiplier. -/
private theorem ae_negGeneratorState_apply_of_memLp {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ i,
      negGeneratorState lambda F t i = (lambda i : ℝ) * responseState lambda F t i := by
  have hm := ae_memℓp_negGeneratorCoeff hF lambda
  filter_upwards [hm, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  intro i
  rw [negGeneratorState, lp.ofCoeffs_apply ht,
    responseState_apply_of_memLp hF lambda (Ioc_subset_Icc_self hmem), negGeneratorCoeff]

/-- Maximal regularity for actual state norms and arbitrary L2 forcing. -/
private theorem integral_sq_norm_derivativeState_add_negGeneratorState_le
    {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    (∫ t, ‖derivativeState lambda F t‖ ^ 2 ∂(volume.restrict (Ioc 0 T))) +
        (∫ t, ‖negGeneratorState lambda F t‖ ^ 2 ∂(volume.restrict (Ioc 0 T))) ≤
      ∫ t, ‖F t‖ ^ 2 ∂(volume.restrict (Ioc 0 T)) := by
  have hD := lintegral_derivativeCoeff_lt_top hF lambda
  have hA := lintegral_negGeneratorCoeff_lt_top hF lambda
  have hR := hF.norm.integrable_sq.lintegral_lt_top
  have he := ENNReal.toReal_mono hR.ne
    (lintegral_derivativeCoeff_add_negGeneratorCoeff_le hF lambda)
  rw [ENNReal.toReal_add hD.ne hA.ne] at he
  obtain ⟨hmD, hmA⟩ := aemeasurable_tsum_coeff_energy_of_memLp hF lambda
  have hd := integral_norm_rpow_ofCoeffs (p := 2) (by norm_num) hmD
    (ae_memℓp_derivativeCoeff hF lambda)
  have ha := integral_norm_rpow_ofCoeffs (p := 2) (by norm_num) hmA
    (ae_memℓp_negGeneratorCoeff hF lambda)
  rw [← hd, ← ha] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
    (hF.aestronglyMeasurable.norm.pow 2)]
  simpa only [derivativeState, negGeneratorState, ENNReal.toReal_ofNat, Real.rpow_two] using he
end DiagonalHeat

open DiagonalHeat

/-- The Duhamel integral of a diagonal heat semigroup has the scalar heat convolution as each
coordinate. -/
theorem ContractionSemigroup.ofLpMultiplication_duhamel_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (m : iota → ℝ≥0) {F : ℝ → lp (fun _ : iota => ℝ) p} {t : ℝ}
    (ht : 0 ≤ t) (hF : IntegrableOn F (Ioc 0 t)) (i : iota) :
    ((ofLpMultiplication hp m).toStronglyContinuousSemigroup.duhamel F t) i =
      ∫ s in (0 : ℝ)..t, Real.exp (-(m i : ℝ) * (t - s)) * F s i := by
  let S := (ofLpMultiplication hp m).toStronglyContinuousSemigroup
  let ev := lp.evalCLM ℝ (fun _ : iota ↦ ℝ) p i
  rw [StronglyContinuousSemigroup.duhamel_def, intervalIntegral.integral_of_le ht]
  have hcomm := (ev.integral_comp_comm (S.integrableOn_realOperator_sub_apply hF)).symm
  simp only [ev, lp.evalCLM_apply] at hcomm
  refine hcomm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [S, StronglyContinuousSemigroup.realOperator_def]
  rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ofLpMultiplication_apply_apply_apply,
    Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
  congr 2
  ring

/-- The scalar response is the corresponding coordinate of the Duhamel integral. -/
theorem DiagonalHeat.responseCoeff_eq_duhamel_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (m : iota → ℝ≥0) {t : ℝ} {F : ℝ → lp (fun _ : iota ↦ ℝ) p}
    (ht : 0 ≤ t) (hF : IntegrableOn F (Ioc 0 t)) (i : iota) :
    responseCoeff m F t i =
      ((ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup.duhamel
        F t) i := by
  rw [responseCoeff_def, spectralMode_eq_exp_mul_add_integral, mul_zero, zero_add,
    ContractionSemigroup.ofLpMultiplication_duhamel_apply hp m ht hF]

/-- The response to a forcing supported on a finite coordinate set vanishes outside that
set at every interval time. -/
theorem DiagonalHeat.duhamel_apply_eq_zero_of_coordinateTruncation_eq_self [DecidableEq iota]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) {T : ℝ}
    (m : iota → ℝ≥0) (s : Finset iota) (F : Lp ℓ^p(iota, ℝ) q (volume.restrict (Ioc 0 T)))
    (hF : Lp.coordinateTruncation s F = F) {t : ℝ} (ht : t ∈ Icc 0 T) {i : iota} (hi : i ∉ s) :
    ((ContractionSemigroup.ofLpMultiplication hp m).toStronglyContinuousSemigroup.duhamel F t) i =
      0 := by
  have hint : IntegrableOn F (Ioc 0 T) := (Lp.memLp F).integrable Fact.out
  rw [← DiagonalHeat.responseCoeff_eq_duhamel_apply hp m ht.1
    (hint.mono_set (Ioc_subset_Ioc le_rfl ht.2)) i]
  exact DiagonalHeat.responseCoeff_eq_zero_of_ae_support
    ((Lp.coordinateTruncation_eq_self_iff s F).mp hF) m ht hi

private theorem responseState_eq_duhamel (m : iota → ℝ≥0)
    {T : ℝ} {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) :
    EqOn (responseState m F)
      ((ContractionSemigroup.ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
        |>.toStronglyContinuousSemigroup.duhamel F)
      (Icc 0 T) := by
  intro t ht
  ext i
  have hFI : IntegrableOn F (Ioc 0 T) := hF.integrable (by norm_num)
  have hFt := hFI.mono_set (Ioc_subset_Ioc le_rfl ht.2)
  rw [responseState_apply_of_memLp hF m ht,
    responseCoeff_eq_duhamel_apply (ENNReal.ofNat_ne_top (n := 2)) m ht.1 hFt i]

/-- For time-`L²` forcing, the Duhamel integral for nonnegative diagonal heat on `ℓ²` is
the primitive of its almost-everywhere derivative `D` and lies almost everywhere in the
generator domain. The equation is `u′ − Au = F`; the sum of the derivative and negated
generator energies is bounded by the forcing energy. -/
theorem ContractionSemigroup.ofLpMultiplication_duhamel_exists_maximalRegularity
    (m : iota → ℝ≥0) {T : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) :
    ∃ D G : ℝ → ℓ²(iota, ℝ),
      MemLp D 2 (volume.restrict (Ioc 0 T)) ∧ MemLp G 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
          |>.toStronglyContinuousSemigroup.duhamel F t) = ∫ s in (0 : ℝ)..t, D s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt
        ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
          |>.toStronglyContinuousSemigroup.duhamel F) (D t) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ ht :
        ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
          |>.toStronglyContinuousSemigroup.duhamel F t) ∈
          ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
            |>.toStronglyContinuousSemigroup.generator.domain),
        ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
          |>.toStronglyContinuousSemigroup.generator ⟨_, ht⟩) = -G t ∧ D t + G t = F t) ∧
      (∫ t in Ioc 0 T, ‖D t‖ ^ 2) + (∫ t in Ioc 0 T, ‖G t‖ ^ 2) ≤
        ∫ t in Ioc 0 T, ‖F t‖ ^ 2 := by
  let S := (ofLpMultiplication (p := 2) ENNReal.ofNat_ne_top m).toStronglyContinuousSemigroup
  by_cases hT : 0 ≤ T
  swap
  · have he : Ioc (0 : ℝ) T = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hT)
    have hc : Icc (0 : ℝ) T = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hT)
    exact ⟨0, 0, by simp [he], by simp [he], by simp [hc], by simp [he], by simp [he], by simp [he]⟩
  have hresponse := responseState_eq_duhamel m hF
  have hprimitive (t : ℝ) (ht : t ∈ Icc 0 T) :
      S.duhamel F t = ∫ s in (0 : ℝ)..t, derivativeState m F s := by
    simpa only [responseState] using (hresponse ht).symm
  refine ⟨derivativeState m F, negGeneratorState m F,
    memLp_derivativeState_of_memLp hF m, memLp_negGeneratorState_of_memLp hF m, hprimitive, ?_, ?_,
    integral_sq_norm_derivativeState_add_negGeneratorState_le hF m⟩
  · rw [restrict_Ioc_eq_restrict_Icc]
    apply TauCeti.intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral hT (S.duhamel F)
      (intervalIntegrable_derivativeState_of_memLp hT hF m)
    intro t ht
    simpa only [S.duhamel_of_nonpos le_rfl, zero_add] using hprimitive t ht
  · filter_upwards [ae_negGeneratorState_apply_of_memLp hF m,
      derivativeState_add_negGeneratorState_of_memLp hF m, ae_restrict_mem measurableSet_Ioc]
      with t hG hsum ht
    have hc (i : iota) : negGeneratorState m F t i = (m i : ℝ) * (S.duhamel F t) i :=
      (hG i).trans (congrArg (fun y : ℓ²(iota, ℝ) ↦ (m i : ℝ) * y i)
        (hresponse (Ioc_subset_Icc_self ht)))
    have hw : Memℓp (fun i ↦ (m i : ℝ) * (S.duhamel F t) i) 2 := by
      simpa only [← hc] using lp.memℓp (negGeneratorState m F t)
    have hdom : S.duhamel F t ∈ S.generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain]
      exact (ContractionSemigroup.ofLpMultiplication_mem_domain_iff _ _ _).mpr hw
    refine ⟨hdom, ?_, hsum⟩
    ext i
    rw [ContractionSemigroup.ofLpMultiplication_generator_apply_apply]
    simp only [FunLike.coe_neg, Pi.neg_apply, hc i, neg_mul, S]

end TauCeti.Semigroups
