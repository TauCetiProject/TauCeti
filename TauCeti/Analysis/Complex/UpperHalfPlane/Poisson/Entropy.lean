/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
import TauCeti.InformationTheory.KullbackLeibler.Reciprocal

/-!
# The entropy of arc length relative to a measure on the real line

Let `C(x) = (x - i) / (x + i)` be the boundary Cayley map from the real line to the circle. It
carries the Cauchy distribution `dx / (π (1 + x²))` to normalised arc length `σ = dθ / 2π`. For a
Poisson-finite measure `μ` on the real line and a mass `β ≥ 0`, this file computes the
Kullback–Leibler divergence of `σ` from the finite measure `ν = C_*(dμ / (π (1 + x²))) + β δ₁`: with
`w` the density of `μ` relative to Lebesgue measure,
`klDiv σ ν = ν(X) - 1 - (1/π) ∫ log w(x) dx / (1 + x²)`
if `w > 0` almost everywhere and `log w` is integrable against `dx / (1 + x²)`, and
`klDiv σ ν = ∞` otherwise.

The map `C` is injective and misses the point `1`, so the atom and the image of the singular part of
`μ` are singular to `σ`, and the density of `ν` relative to `σ` is `w` carried by `C`.

## Main results

* `TauCeti.cayleyCircleMeasure`: the measure `ν = C_*(dμ / (π (1 + x²))) + β δ₁` on the circle,
  finite for a Poisson-finite `μ` and a finite `β` (`TauCeti.isFiniteMeasure_cayleyCircleMeasure`).
* `TauCeti.rnDeriv_cayleyCircleMeasure_normalizedCircleArcLength_comp_boundaryCayley`: the density
  of `ν` relative to `σ`.
* `TauCeti.klDiv_normalizedCircleArcLength_cayleyCircleMeasure`: the entropy formula.
* `TauCeti.klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff`: when the divergence is
  infinite.

## References

* R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*,
  Ann. of Math. 158 (2003), arXiv:math-ph/0112008, §5.
-/

public section

open Complex Filter InformationTheory MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The measure `ν = C_*(dμ / (π (1 + x²))) + β δ₁` on the circle, for a measure `μ` on the real
line, a mass `β` and the boundary Cayley map `C`. -/
noncomputable def cayleyCircleMeasure (μ : Measure ℝ) (β : ℝ≥0∞) : Measure Circle :=
  (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
    β • Measure.dirac 1

/-- The defining formula of `TauCeti.cayleyCircleMeasure`. -/
theorem cayleyCircleMeasure_def (μ : Measure ℝ) (β : ℝ≥0∞) :
    cayleyCircleMeasure μ β =
      (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
        β • Measure.dirac 1 :=
  (rfl)

variable {μ : Measure ℝ} {β : ℝ≥0∞}

/-- For a Poisson-finite measure `μ`, the measure `dμ / (π (1 + x²))` is finite. -/
private theorem isFiniteMeasure_withDensity_inv_pi_mul (hμ : IsPoissonFinite μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) := by
  have := hμ.isFiniteMeasure_withDensity
  rw [withDensity_inv_pi_mul_one_add_sq]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- For a Poisson-finite `μ` and a finite mass `β`, the measure `C_*(dμ / (π (1 + x²))) + β δ₁` is
finite. -/
theorem isFiniteMeasure_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    IsFiniteMeasure (cayleyCircleMeasure μ β) := by
  have := isFiniteMeasure_withDensity_inv_pi_mul hμ
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  rw [cayleyCircleMeasure_def]
  infer_instance

/-- The density of `C_*(dμ / (π (1 + x²))) + β δ₁` relative to normalised arc length is, in the
coordinate `x` of the real line, the density of `μ` relative to Lebesgue measure. The singular part
of `μ` and the atom do not contribute. -/
theorem rnDeriv_cayleyCircleMeasure_normalizedCircleArcLength_comp_boundaryCayley
    (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    (fun x ↦ (cayleyCircleMeasure μ β).rnDeriv normalizedCircleArcLength (boundaryCayley x))
      =ᵐ[volume] μ.rnDeriv volume := by
  have := hμ.isFiniteMeasureOnCompacts
  have := isFiniteMeasure_withDensity_inv_pi_mul hμ
  have := isFiniteMeasure_withDensity_inv_pi_mul isPoissonFinite_volume
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  rw [cayleyCircleMeasure_def, ← map_boundaryCayley_smul_upperHalfPlanePoissonMeasure,
    ← withDensity_volume_eq_smul_upperHalfPlanePoissonMeasure]
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹
  have hg : Measurable g := by fun_prop
  have hg0 (x : ℝ) : g x ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hgt (x : ℝ) : g x ≠ ∞ := ENNReal.ofReal_ne_top
  have hac : volume ≪ volume.withDensity g :=
    withDensity_absolutelyContinuous' hg.aemeasurable (.of_forall hg0)
  have he := measurableEmbedding_boundaryCayley
  have hsing : β • Measure.dirac (1 : Circle) ⟂ₘ (volume.withDensity g).map boundaryCayley :=
    (mutuallySingular_dirac_of_measure_eq_zero (Measure.map_boundaryCayley_apply_one _)).smul β
  have h1 := Measure.rnDeriv_add' ((μ.withDensity g).map boundaryCayley)
    (β • Measure.dirac (1 : Circle)) ((volume.withDensity g).map boundaryCayley)
  have h2 := (Measure.rnDeriv_eq_zero _ _).2 hsing
  have h3 := hac.ae_le (he.rnDeriv_map (μ.withDensity g) (volume.withDensity g))
  have h4 := Measure.rnDeriv_withDensity_right (μ.withDensity g) volume hg.aemeasurable
    (.of_forall hg0) (.of_forall hgt)
  have h5 := Measure.rnDeriv_withDensity_left (μ := μ) (ν := volume) hg.aemeasurable
    (.of_forall hgt)
  filter_upwards [hac.ae_le (ae_of_ae_map he.measurable.aemeasurable h1),
    hac.ae_le (ae_of_ae_map he.measurable.aemeasurable h2), h3, h4, h5] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero, h3, h4, h5, ← mul_assoc,
    ENNReal.inv_mul_cancel (hg0 x) (hgt x), one_mul]

/-- The total mass of `C_*(dμ / (π (1 + x²))) + β δ₁` is `(1/π) ∫ dμ / (1 + x²) + β`. -/
theorem measureReal_univ_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    (cayleyCircleMeasure μ β).real univ = π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ + β.toReal := by
  have := isFiniteMeasure_withDensity_inv_pi_mul hμ
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  -- The mass of the Cayley image is the mass of `dμ / (π (1 + x²))`.
  have hmap : ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map
      boundaryCayley).real univ = π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ := by
    rw [map_measureReal_apply continuous_boundaryCayley.measurable .univ, preimage_univ,
      withDensity_inv_pi_mul_one_add_sq, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), measureReal_def,
      withDensity_apply _ .univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity) (by fun_prop)]
  -- The atom has mass `β`.
  have hatom : (β • Measure.dirac (1 : Circle)).real univ = β.toReal := by
    simp [measureReal_ennreal_smul_apply]
  rw [cayleyCircleMeasure_def, measureReal_add_apply (by finiteness) (by finiteness), hmap, hatom]

/-- The three conditions on the density of `C_*(dμ / (π (1 + x²))) + β δ₁` that determine the
divergence, in terms of the density of `μ`: positivity, integrability of the logarithm, and its
integral. -/
private theorem ae_iff_and_integrable_iff (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    ((∀ᵐ ζ ∂normalizedCircleArcLength,
        0 < ((cayleyCircleMeasure μ β).rnDeriv normalizedCircleArcLength ζ).toReal) ↔
      ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
    (Integrable (fun ζ ↦ Real.log
        ((cayleyCircleMeasure μ β).rnDeriv normalizedCircleArcLength ζ).toReal)
        normalizedCircleArcLength ↔
      Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) upperHalfPlanePoissonMeasure) ∧
    ∫ ζ, Real.log ((cayleyCircleMeasure μ β).rnDeriv normalizedCircleArcLength ζ).toReal
        ∂normalizedCircleArcLength =
      π⁻¹ * ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂upperHalfPlanePoissonMeasure := by
  have h := rnDeriv_cayleyCircleMeasure_normalizedCircleArcLength_comp_boundaryCayley hμ hβ
  have hlog := upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (h.mono fun x hx ↦ congrArg (fun r : ℝ≥0∞ ↦ Real.log r.toReal) hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_normalizedCircleArcLength_iff_ae_boundaryCayley]
    exact Filter.eventually_congr (h.mono fun x hx ↦
      iff_of_eq (congrArg (fun r : ℝ≥0∞ ↦ 0 < r.toReal) hx))
  · rw [integrable_normalizedCircleArcLength_iff_integrable_comp_boundaryCayley]
    exact integrable_congr hlog
  · rw [integral_normalizedCircleArcLength_eq_integral_comp_boundaryCayley, smul_eq_mul]
    exact congrArg (π⁻¹ * ·) (integral_congr_ae hlog)

/-- **The entropy formula.** Let `μ` be a Poisson-finite measure with density `w` relative to
Lebesgue measure, and `β ≥ 0`. If `w > 0` almost everywhere and `log w` is integrable against
`dΠ = dx / (1 + x²)`, then the divergence of normalised arc length `dθ / 2π` from
`ν = C_*(dμ / (π (1 + x²))) + β δ₁` is `ν(X) - 1 - (1/π) ∫ log w dΠ`. The singular part of `μ`
and the atom enter only through the mass `ν(X) = (1/π) ∫ dμ / (1 + x²) + β`. -/
theorem klDiv_normalizedCircleArcLength_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞)
    (hpos : ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal)
    (hlog : Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
      upperHalfPlanePoissonMeasure) :
    klDiv normalizedCircleArcLength (cayleyCircleMeasure μ β) =
      ENNReal.ofReal (π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ + β.toReal - 1 -
        π⁻¹ * ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂upperHalfPlanePoissonMeasure) := by
  have := isFiniteMeasure_cayleyCircleMeasure hμ hβ
  obtain ⟨h1, h2, h3⟩ := ae_iff_and_integrable_iff hμ hβ
  rw [klDiv_of_ae_pos_reverse_rnDeriv (h1.2 hpos) (h2.2 hlog), h3,
    measureReal_univ_cayleyCircleMeasure hμ hβ, probReal_univ]

/-- **The infinite case of the entropy formula.** The divergence of normalised arc length from
`C_*(dμ / (π (1 + x²))) + β δ₁` is infinite exactly when the density `w` of `μ` fails to be positive
almost everywhere, or `log w` fails to be integrable against `dx / (1 + x²)`. -/
theorem klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff (hμ : IsPoissonFinite μ)
    (hβ : β ≠ ∞) :
    klDiv normalizedCircleArcLength (cayleyCircleMeasure μ β) = ∞ ↔
      ¬ ((∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
        Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
          upperHalfPlanePoissonMeasure) := by
  have := isFiniteMeasure_cayleyCircleMeasure hμ hβ
  obtain ⟨h1, h2, -⟩ := ae_iff_and_integrable_iff hμ hβ
  rw [klDiv_eq_top_iff_reverse_rnDeriv, h1, h2]

end TauCeti
