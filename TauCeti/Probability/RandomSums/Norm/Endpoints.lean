/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Distributions.Steinhaus.Moment
public import TauCeti.Analysis.Normed.Lp.Weak.Basic
import TauCeti.Probability.Independence.Sign

/-!
# Endpoint estimates for unimodular random sums

For coefficients of modulus at most one, the random norm is bounded by the sum of the
coordinate norms, at every moment. Over real or complex scalars it is even bounded by the weak
`L¹` norm of the tuple, since every combination with coefficients in the unit ball is. For a
sign-symmetric unimodular coefficient law, every coordinate norm is bounded by the random norm at
every moment at least one, including infinity. These are the finite-tuple estimates behind type
one and cotype infinity. In particular, for such a law a tuple whose random sum vanishes almost
surely is zero.

The lower estimate uses sign randomization, so it applies to real signs and complex Haar
phases alike. No completeness of the vector space is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Upper

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞}

/-- Coefficients of modulus at most one give the type-one bound at every moment,
including infinity. Symmetry of the coefficient law is unnecessary. -/
theorem lawNorm_le_sum_norm_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal (∑ i, ‖x i‖) := by
  rw [lawNorm_def]
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ i, ‖z i‖ ≤ 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hν
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)
      (Measure.pi fun _ : ι ↦ ν) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i)
  simpa using eLpNorm_le_of_ae_bound (p := s) hm (hunit.mono fun z hz ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa only [one_mul] using (norm_smul_le (z i) (x i)).trans
        (mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _))))

end Upper

section WeakUpper

variable {𝕜 E ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞}

/-- Coefficients of modulus at most one bound the random norm by the weak `L¹` norm of the tuple,
at every moment, including infinity. Symmetry of the coefficient law is unnecessary. -/
theorem lawNorm_le_ofReal_weakLpNorm_one_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (x : ι → E) : lawNorm ν s x ≤ ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x) := by
  rw [lawNorm_def]
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ i, ‖z i‖ ≤ 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hν
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)
      (Measure.pi fun _ : ι ↦ ν) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i)
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := s) hm (hunit.mono fun z hz ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (TauCeti.norm_sum_smul_le_weakLpNorm_one x hz))

end WeakUpper

section Lower

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞}

/-- For a sign-symmetric unimodular law, each coordinate norm is at most the first
absolute moment of the random sum. -/
theorem eNorm_le_lawNorm_one_of_ae_norm_eq_one
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : ι → E) (i : ι) :
    ‖x i‖ₑ ≤ lawNorm ν 1 x := by
  classical
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  have hi : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hsign (ε : ι → ℤˣ) := hi.map_units_smul_eq
    (fun j ↦ (measurable_pi_apply j).aemeasurable) (ε := ε)
    (fun j _ ↦ by simpa only [(measurePreserving_eval (fun _ : ι ↦ ν) j).map_eq]
      using ‹ν.IsNegInvariant›)
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ j, ‖z j‖ = 1 :=
    ae_all_iff.2 fun j ↦ (measurePreserving_eval (fun _ : ι ↦ ν) j).quasiMeasurePreserving.ae hν
  rw [lawNorm_def, eLpNorm_one_eq_lintegral_eNorm
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (measurable_pi_apply j).aestronglyMeasurable.smul_const (x j))]
  have hid := TauCeti.lintegral_enorm_sum_smul_rpow_eq_of_map_units_smul_eq
    (fun j ↦ (measurable_pi_apply j).aemeasurable) hsign x (p := 1) (by norm_num)
  simp only [ENNReal.rpow_one] at hid
  rw [hid]
  calc
    ‖x i‖ₑ = ∫⁻ _ : ι → 𝕜, ‖x i‖ₑ ∂Measure.pi (fun _ : ι ↦ ν) := by simp
    _ ≤ _ := lintegral_mono_ae (hunit.mono fun z hz ↦ by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_smul, hz i, one_mul] using
        TauCeti.norm_le_rademacherMoment (by norm_num : (1 : ℝ) ≤ 1)
          (fun j ↦ z j • x j) i)

/-- For a sign-symmetric unimodular law, each coordinate is bounded by every random
moment at least one, including the essential supremum. -/
theorem eNorm_le_lawNorm_of_ae_norm_eq_one
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s) (x : ι → E) (i : ι) :
    ‖x i‖ₑ ≤ lawNorm ν s x :=
  (eNorm_le_lawNorm_one_of_ae_norm_eq_one hν x i).trans (lawNorm_mono_exponent hs x)

/-- For a sign-symmetric unimodular law, a tuple whose random sum vanishes almost surely is
zero. -/
theorem eq_zero_of_ae_sum_smul_eq_zero (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {x : ι → E}
    (hx : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∑ i, z i • x i = 0) : x = 0 := by
  have h1 : lawNorm ν 1 x = 0 := by rw [lawNorm_def]; exact eLpNorm_eq_zero_of_ae_zero hx
  funext i
  simpa [h1] using eNorm_le_lawNorm_one_of_ae_norm_eq_one hν x i

end Lower

end MeasureTheory.Measure
