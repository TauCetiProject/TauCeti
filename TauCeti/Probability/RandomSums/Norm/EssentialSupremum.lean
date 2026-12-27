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
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Essential suprema of symmetric random sums

For a scalar law invariant under multiplication by every unit scalar, the
essential supremum of a finite vector sum is the scalar essential supremum times
the corresponding norm for independent Haar units. This applies to real signs and
to complex phases, in arbitrary normed spaces. In particular a circular law dominates real
signs, viewed as complex scalars, with multiplier its essential supremum
(`MeasureTheory.Measure.eLpNorm_mul_lawNorm_rademacherMeasure_top_le`).

Lower semicontinuity of the random supremum norm permits testing it on the support
of the coefficient law. Constant tuples in that support give the lower estimate;
contraction gives the upper estimate at every exponent at least one, including infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (rademacherMeasure ae_norm_eq_one_map_ofReal_rademacherMeasure)
open scoped ENNReal

namespace MeasureTheory.Measure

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
    (lowerSemicontinuous_lawNorm u ∞).comp (by fun_prop)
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

/-- For a field-symmetric scalar law and an exponent at least one, the random norm
is bounded by the scalar essential supremum times the Haar-unit sum norm.
The scalar law may be unbounded. -/
theorem lawNorm_le_eLpNorm_top_mul_of_symmetricLaw {g u : Measure 𝕜}
    [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u) (hp : 1 ≤ p) (x : ι → E) :
    g.lawNorm p x ≤ eLpNorm id ∞ g * u.lawNorm p x := by
  have hb : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ g), ∀ i, ‖z i‖ₑ ≤ eLpNorm id ∞ g :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ₑ ≤ eLpNorm id ∞ g) fun _ ↦ by
      rw [eLpNorm_exponent_top aestronglyMeasurable_id]
      exact ae_le_eLpNormEssSup
  rw [g.lawNorm_eq_eLpNorm_lawNorm_smul hg hu.ae_norm_eq_one x]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := eLpNorm id ∞ g * u.lawNorm p x)
    (measurable_lawNorm_smul x).aestronglyMeasurable ?_).trans_eq (by simp)
  filter_upwards [hb] with z hz
  have hnorm : (‖z‖₊ : ℝ≥0∞) ≤ eLpNorm id ∞ g := by
    rw [Pi.nnNorm_def, ENNReal.coe_finset_sup]
    exact Finset.sup_le fun i _ ↦ by simpa only [eNorm_eq_nnNorm] using hz i
  calc
    _ ≤ (‖z‖₊ : ℝ≥0∞) * u.lawNorm p x := by
      rw [eNorm_eq_self]
      exact lawNorm_smul_le_of_forall_norm_le hu.symmetricLaw hp (M := ‖z‖₊)
        (fun i ↦ norm_le_pi_norm z i) x
    _ ≤ eLpNorm id ∞ g * u.lawNorm p x := by gcongr

/-- For a field-symmetric scalar law, the essential supremum of a finite
random sum is the scalar essential supremum times the Haar-unit sum norm.
The scalar law may be unbounded. Over `ℂ` the unit law is uniform phase measure;
over `ℝ` it is the fair-sign law. -/
theorem lawNorm_top_eq_mul_of_symmetricLaw {g u : Measure 𝕜}
    [IsProbabilityMeasure g] [IsProbabilityMeasure u]
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u)
    (x : ι → E) : g.lawNorm ∞ x = eLpNorm id ∞ g * u.lawNorm ∞ x := by
  exact le_antisymm (lawNorm_le_eLpNorm_top_mul_of_symmetricLaw hg hu le_top x)
    (eLpNorm_mul_lawNorm_top_le_of_symmetricLaw hg hu.ae_norm_eq_one x)

/-- At the essential-supremum endpoint, a circular law dominates real signs with multiplier
equal to the scalar essential supremum. No boundedness assumption on the law is needed. -/
theorem eLpNorm_mul_lawNorm_rademacherMeasure_top_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν : TauCeti.SymmetricLaw ℂ id ν) (x : ι → E) :
    eLpNorm id ∞ ν * rademacherMeasure.lawNorm ∞ x ≤ ν.lawNorm ∞ x := by
  simpa only [lawNorm_map_ofReal] using
    eLpNorm_mul_lawNorm_top_le_of_symmetricLaw hν
      (ae_norm_eq_one_map_ofReal_rademacherMeasure (𝕜 := ℂ)) x

end MeasureTheory.Measure
