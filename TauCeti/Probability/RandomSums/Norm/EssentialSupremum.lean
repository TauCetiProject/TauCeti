/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.EssSup.Pi
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Essential suprema of symmetric random sums

For a scalar law invariant under multiplication by every unit scalar, the
essential supremum of a finite vector sum is the scalar essential supremum times
the corresponding norm for independent Haar units. This applies to real signs and
to complex phases, in arbitrary normed spaces. In particular a circular law dominates real
signs, viewed as complex scalars, with multiplier its essential supremum
(`MeasureTheory.Measure.eLpNorm_mul_lawNorm_rademacherMeasure_top_le`).

For scalar tuples the norm for independent Haar units is explicit: the essential supremum of
`∑ᵢ zᵢ cᵢ` is the `ℓ¹` norm `∑ᵢ ‖cᵢ‖`
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_top_eq_sum_eNorm`), and for a general field-symmetric
law it is that norm times the scalar essential supremum
(`MeasureTheory.Measure.lawNorm_top_eq_mul_sum_eNorm_of_symmetricLaw`). For complex phases the
tuple aligning all summands has probability zero, but every neighbourhood of it has positive
probability.

Lower semicontinuity of the random supremum norm permits testing it on the support
of the coefficient law. Constant tuples in that support give the lower estimates;
contraction gives the upper estimate at every exponent at least one, including infinity.
For scalar tuples, field symmetry first replaces each `cᵢ` by its modulus.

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

/-- A lower semicontinuous function on scalar tuples that is at least `‖a‖ₑ * C` at each
constant tuple `a` has essential supremum at least the scalar essential supremum times `C`. -/
private theorem eLpNorm_top_mul_le_essSup_pi {ν : Measure 𝕜} [SigmaFinite ν]
    {F : (ι → 𝕜) → ℝ≥0∞} (hF : LowerSemicontinuous F) {C : ℝ≥0∞}
    (hC : ∀ a : 𝕜, ‖a‖ₑ * C ≤ F fun _ ↦ a) :
    eLpNorm id ∞ ν * C ≤ essSup F (Measure.pi fun _ ↦ ν) := by
  rw [eLpNorm_exponent_top aestronglyMeasurable_id, eLpNormEssSup_eq_essSup_eNorm]
  rw [mul_comm, ← ENNReal.essSup_const_mul]
  refine le_trans (essSup_mono_ae ?_) (hF.essSup_diagonal_le_essSup_pi support_mem_ae)
  exact Filter.Eventually.of_forall fun a ↦ (mul_comm C ‖a‖ₑ).le.trans (hC a)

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
  exact eLpNorm_top_mul_le_essSup_pi hF fun a ↦ (lawNorm_smul a x).ge

/-- The essential supremum of a random sum is at least the scalar essential supremum of the
coefficient law times the norm of the sum of the vectors. The law need not be symmetric. -/
theorem eLpNorm_top_mul_eNorm_sum_le_lawNorm_top {ν : Measure 𝕜} [SigmaFinite ν] (x : ι → E) :
    eLpNorm id ∞ ν * ‖∑ i, x i‖ₑ ≤ ν.lawNorm ∞ x := by
  have hF : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i := by fun_prop
  rw [lawNorm_def, eLpNorm_exponent_top hF.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  exact eLpNorm_top_mul_le_essSup_pi hF.eNorm.lowerSemicontinuous fun a ↦ by
    rw [← Finset.smul_sum, eNorm_smul]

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

/-- For a field-symmetric scalar law, the essential supremum of a finite scalar random sum is
the scalar essential supremum of the law times the `ℓ¹` norm of the coefficients. The law may be
unbounded, and empty families and zero coefficients are included. -/
theorem lawNorm_top_eq_mul_sum_eNorm_of_symmetricLaw {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (c : ι → 𝕜) :
    ν.lawNorm ∞ c = eLpNorm id ∞ ν * ∑ i, ‖c i‖ₑ := by
  refine le_antisymm (aestronglyMeasurable_id.lawNorm_le_eLpNorm_mul_sum_eNorm le_top c) ?_
  let a : ι → 𝕜 := fun i ↦ (‖c i‖ : 𝕜)
  calc
    eLpNorm id ∞ ν * ∑ i, ‖c i‖ₑ = eLpNorm id ∞ ν * ‖∑ i, a i‖ₑ := by
      have ha : ∑ i, a i = ((∑ i, ‖c i‖ : ℝ) : 𝕜) := by simp [a]
      rw [ha, ← ofReal_norm, RCLike.norm_of_nonneg (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg (c i)]
      simp only [ofReal_norm]
    _ ≤ ν.lawNorm ∞ a := eLpNorm_top_mul_eNorm_sum_le_lawNorm_top a
    _ = ν.lawNorm ∞ c := by
      simpa only [smul_eq_mul, Pi.mul_def, mul_one, a] using
        lawNorm_ofReal_norm_smul (s := ∞) hν c (fun _ ↦ (1 : 𝕜))

/-- **The scalar supremum endpoint.** For independent real signs, or independent uniform complex
phases, the essential supremum of a finite scalar sum is the `ℓ¹` norm of its coefficients. -/
theorem IsUnitLaw.lawNorm_top_eq_sum_eNorm [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) (c : ι → 𝕜) :
    ν.lawNorm ∞ c = ∑ i, ‖c i‖ₑ := by
  -- The formula for symmetric laws is stated for the canonical Borel structure on `𝕜`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  rw [lawNorm_top_eq_mul_sum_eNorm_of_symmetricLaw hν.symmetricLaw,
    hν.eLpNorm_id ENNReal.top_ne_zero, one_mul]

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
