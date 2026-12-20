/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Independence.PhaseContraction
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Essential suprema of symmetric random sums

For a scalar law invariant under multiplication by every unit scalar, the
essential supremum of a finite vector sum is the scalar essential supremum times
the corresponding norm for independent Haar units. This applies to real signs and
to complex phases, in arbitrary normed spaces.

Lower semicontinuity of the random supremum norm permits testing it on the support
of the coefficient law. Constant tuples in that support give the lower estimate;
contraction gives the upper estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Semicontinuity

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

/-- The essential supremum norm of a finite random sum is lower semicontinuous in
its vector coefficients, including for laws without finite moments. -/
theorem lowerSemicontinuous_lawNorm_top (ν : Measure 𝕜) :
    LowerSemicontinuous (fun x : ι → E ↦ ν.lawNorm ∞ x) := by
  have hrepr (x : ι → E) : ν.lawNorm ∞ x =
      ⨆ z ∈ (Measure.pi fun _ : ι ↦ ν).support, ‖∑ i, z i • x i‖ₑ := by
    have hm : StronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) :=
      (by fun_prop : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)).stronglyMeasurable
    rw [lawNorm_def, eLpNorm_exponent_top hm.aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    exact TauCeti.essSup_eq_iSup_support _
      (by fun_prop : Continuous (fun z : ι → 𝕜 ↦ ‖∑ i, z i • x i‖ₑ)).lowerSemicontinuous
      support_mem_ae
  simp_rw [hrepr]
  exact lowerSemicontinuous_biSup fun z _ ↦
    (by fun_prop : Continuous (fun x : ι → E ↦ ‖∑ i, z i • x i‖ₑ)).lowerSemicontinuous

end Semicontinuity

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι]

/-- The scalar essential supremum times the random norm for almost surely unimodular
coefficients is a lower bound for the random norm of a field-symmetric law.
The scalar law may be unbounded. -/
theorem eLpNorm_mul_lawNorm_top_le_of_symmetricLaw {g u : Measure 𝕜}
    [IsProbabilityMeasure g] [IsProbabilityMeasure u]
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (x : ι → E) :
    eLpNorm id ∞ g * u.lawNorm ∞ x ≤ g.lawNorm ∞ x := by
  have hF : LowerSemicontinuous (fun z : ι → 𝕜 ↦ u.lawNorm ∞ (fun i ↦ z i • x i)) :=
    (lowerSemicontinuous_lawNorm_top u).comp (by fun_prop)
  rw [g.lawNorm_eq_eLpNorm_lawNorm_smul hg hu x,
    eLpNorm_exponent_top hF.measurable.aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  rw [eLpNorm_exponent_top aestronglyMeasurable_id, eLpNormEssSup_eq_essSup_eNorm]
  simp only [id_eq]
  rw [TauCeti.essSup_eq_iSup_support _ continuous_eNorm.lowerSemicontinuous support_mem_ae]
  simp only [ENNReal.iSup_mul]
  refine iSup₂_le fun a ha ↦ ?_
  have hmem : (fun _ : ι ↦ a) ∈ (Measure.pi fun _ : ι ↦ g).support := by
    rw [support_pi]
    exact fun _ _ ↦ ha
  have hle := TauCeti.le_essSup_of_lowerSemicontinuousAt (hF _) hmem
  simpa only [← Pi.smul_def, lawNorm_smul] using hle

/-- For a field-symmetric scalar law, the essential supremum of a finite
random sum is the scalar essential supremum times the Haar-unit sum norm.
The scalar law may be unbounded. Over `ℂ` the unit law is uniform phase measure;
over `ℝ` it is the fair-sign law. -/
theorem lawNorm_top_eq_mul_of_symmetricLaw {g u : Measure 𝕜}
    [IsProbabilityMeasure g] [IsProbabilityMeasure u]
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u)
    (x : ι → E) : g.lawNorm ∞ x = eLpNorm id ∞ g * u.lawNorm ∞ x := by
  classical
  refine le_antisymm ?_ (eLpNorm_mul_lawNorm_top_le_of_symmetricLaw hg hu.ae_norm_eq_one x)
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    let Q := Measure.pi fun _ : ι ↦ u
    let Z (i : ι) (w : ι → 𝕜) := w i • x i
    have hZ (i : ι) : AEStronglyMeasurable (Z i) Q := by
      exact (by fun_prop : StronglyMeasurable (Z i)).aestronglyMeasurable
    have hi : iIndepFun Z Q :=
      (iIndepFun_pi (fun _ : ι ↦ aemeasurable_id (μ := u))).comp
        (fun i c ↦ c • x i) (fun i ↦ by fun_prop)
    have hs (i : ι) (a : 𝕜) (ha : ‖a‖ = 1) :
        IdentDistrib (fun w ↦ a • Z i w) (Z i) Q Q := by
      have hid := (measurePreserving_eval (fun _ : ι ↦ u) i).hasLaw.identDistrib
        (MeasurePreserving.id u).hasLaw
      have hr := hu.symmetricLaw.of_identDistrib hid
      simpa only [Z, Q, Function.comp_def, Function.eval, smul_eq_mul, smul_smul] using
        ((TauCeti.symmetricLaw_iff.1 hr) a ha).comp (measurable_smul_const (x i))
    have hb : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ g), ∀ i, ‖z i‖ₑ ≤ eLpNorm id ∞ g :=
      Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ₑ ≤ eLpNorm id ∞ g) fun _ ↦ by
        rw [eLpNorm_exponent_top aestronglyMeasurable_id]
        exact ae_le_eLpNormEssSup
    have hF : LowerSemicontinuous (fun z : ι → 𝕜 ↦ u.lawNorm ∞ (fun i ↦ z i • x i)) :=
      (lowerSemicontinuous_lawNorm_top u).comp (by fun_prop)
    rw [g.lawNorm_eq_eLpNorm_lawNorm_smul hg hu.ae_norm_eq_one x,
      eLpNorm_exponent_top hF.measurable.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [hb] with z hz
    have hc := hi.eLpNorm_sum_smul_le_of_phase_invariant_except_one hZ
      (Classical.arbitrary ι) (fun i _ ↦ hs i) (M := ‖z‖₊)
      (fun i ↦ norm_le_pi_norm z i) (p := ∞) le_top
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i ↦ ‖z i‖₊)
    have hnorm : (‖z‖₊ : ℝ≥0∞) ≤ eLpNorm id ∞ g := by
      simpa only [Pi.nnNorm_def, hi, eNorm_eq_nnNorm] using hz i
    calc
      _ ≤ (‖z‖₊ : ℝ≥0∞) * u.lawNorm ∞ x := by
        simpa only [lawNorm_def, Z, eNorm_eq_self, smul_comm (z _) (_ : 𝕜)] using hc
      _ ≤ eLpNorm id ∞ g * u.lawNorm ∞ x := by gcongr

end MeasureTheory.Measure
