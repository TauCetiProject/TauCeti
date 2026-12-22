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
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Complex.Pick.Nevanlinna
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

* `TauCeti.map_boundaryCayley_withDensity_volume`: the Cayley image of the Cauchy distribution.
* `TauCeti.rnDeriv_map_boundaryCayley_add_smul_dirac_comp`: the density of `ν` relative to `σ`.
* `TauCeti.integral_smul_circleArcLength`: change of variables along the boundary Cayley map.
* `TauCeti.klDiv_circleArcLength_map_boundaryCayley`: the entropy formula.
* `TauCeti.klDiv_circleArcLength_map_boundaryCayley_eq_top_iff`: when the divergence is infinite.

## References

* R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*,
  Ann. of Math. 158 (2003), arXiv:math-ph/0112008, §5.
-/

public section

open Complex Filter InformationTheory MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The boundary Cayley map is injective. -/
theorem boundaryCayley_injective : Function.Injective boundaryCayley := fun x y h ↦ by
  simpa [coe_boundaryCayley, inverseCayleyCoord_cayley] using
    congrArg (fun ζ : Circle ↦ inverseCayleyCoord ζ) h

/-- The boundary Cayley map is a measurable embedding of the real line into the circle. -/
theorem measurableEmbedding_boundaryCayley : MeasurableEmbedding boundaryCayley :=
  continuous_boundaryCayley.measurableEmbedding boundaryCayley_injective

/-- **The Cayley image of the Cauchy distribution is normalised arc length**:
`C_*(dx / (π (1 + x²))) = dθ / 2π`. -/
theorem map_boundaryCayley_withDensity_volume :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley =
      ENNReal.ofReal (2 * π)⁻¹ • circleArcLength := by
  have hd : (fun x : ℝ ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) =
      ENNReal.ofReal (2 * π)⁻¹ • fun x : ℝ ↦ ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹| := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (by positivity)]
    congr 1
    field_simp
  have hcov := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (nullMeasurableSet_univ (α := ℝ))
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasFDerivAt.hasFDerivWithinAt)
    cayleyAngle_injective.injOn
  have hC := continuous_boundaryCayley.measurable
  have hexp := (measurePreserving_circleExp_restrict_Ioo 0).map_eq
  simp only [ContinuousLinearMap.det_toSpanSingleton, Measure.restrict_univ, image_univ,
    range_cayleyAngle] at hcov
  rw [hd, withDensity_smul _ (by fun_prop), Measure.map_smul, ← hexp, zero_add, ← hcov,
    Measure.map_map Circle.exp.continuous.measurable (continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_cayleyAngle x).continuousAt).measurable]
  rw [show ⇑Circle.exp ∘ cayleyAngle = boundaryCayley from funext exp_cayleyAngle]
  exact hC.aemeasurable

variable {μ : Measure ℝ} {β : ℝ≥0∞}

/-- For a Poisson-finite measure `μ`, the measure `dμ / (π (1 + x²))` is finite. -/
theorem IsPoissonFinite.isFiniteMeasure_withDensity (hμ : IsPoissonFinite μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) := by
  refine MeasureTheory.isFiniteMeasure_withDensity ?_
  simp_rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  rw [lintegral_const_mul _ (by fun_prop)]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((isPoissonFinite_iff_lintegral_lt_top μ).1 hμ)).ne

/-- The density of `C_*(dμ / (π (1 + x²))) + β δ₁` relative to normalised arc length is, in the
coordinate `x` of the real line, the density of `μ` relative to Lebesgue measure. The singular part
of `μ` and the atom do not contribute. -/
theorem rnDeriv_map_boundaryCayley_add_smul_dirac_comp (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    (fun x ↦ (((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
      β • Measure.dirac 1).rnDeriv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength))
        (boundaryCayley x)) =ᵐ[volume] μ.rnDeriv volume := by
  have := hμ.isFiniteMeasureOnCompacts
  have := hμ.isFiniteMeasure_withDensity
  have := isPoissonFinite_volume.isFiniteMeasure_withDensity
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹
  have hg : Measurable g := by fun_prop
  have hg0 (x : ℝ) : g x ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hgt (x : ℝ) : g x ≠ ∞ := ENNReal.ofReal_ne_top
  have hac : volume ≪ volume.withDensity g :=
    withDensity_absolutelyContinuous' hg.aemeasurable (.of_forall hg0)
  have he := measurableEmbedding_boundaryCayley
  rw [← map_boundaryCayley_withDensity_volume]
  have hsing : β • Measure.dirac (1 : Circle) ⟂ₘ (volume.withDensity g).map boundaryCayley := by
    refine Measure.MutuallySingular.mk (s := {1}ᶜ) (t := {1}) ?_ ?_ (by simp)
    · simp
    · rw [he.map_apply, preimage_singleton_eq_empty.2, measure_empty]
      rintro ⟨x, hx⟩
      exact boundaryCayley_ne_one x hx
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

/-- The weight `1 / (π (1 + x²))` as a multiple of the Poisson weight `1 / (1 + x²)`. -/
theorem withDensity_inv_pi_mul_one_add_sq (μ : Measure ℝ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) =
      ENNReal.ofReal π⁻¹ • μ.withDensity fun x ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹ := by
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  ext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), mul_inv]

/-- The total mass of `C_*(dμ / (π (1 + x²))) + β δ₁` is `(1/π) ∫ dμ / (1 + x²) + β`. -/
theorem measureReal_univ_map_boundaryCayley_add_smul_dirac (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
      β • Measure.dirac 1).real univ = π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ + β.toReal := by
  have := hμ.isFiniteMeasure_withDensity
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  rw [measureReal_add_apply (by finiteness) (by finiteness),
    map_measureReal_apply continuous_boundaryCayley.measurable .univ, preimage_univ,
    withDensity_inv_pi_mul_one_add_sq, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), measureReal_def (μ.withDensity _),
    withDensity_apply _ .univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity) (by fun_prop)]
  simp [measureReal_ennreal_smul_apply]

/-- The measure `dx / (π (1 + x²))` is `Π / π`, for the Poisson measure `Π`. -/
private theorem withDensity_volume_eq_smul_upperHalfPlanePoissonMeasure :
    volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) =
      ENNReal.ofReal π⁻¹ • upperHalfPlanePoissonMeasure := by
  rw [withDensity_inv_pi_mul_one_add_sq, upperHalfPlanePoissonMeasure_eq_withDensity]

/-- A property holds almost everywhere on the circle exactly when it holds at `C(x)` for almost
every real `x`. -/
theorem ae_smul_circleArcLength_iff {p : Circle → Prop} :
    (∀ᵐ ζ ∂(ENNReal.ofReal (2 * π)⁻¹ • circleArcLength), p ζ) ↔
      ∀ᵐ x : ℝ, p (boundaryCayley x) := by
  rw [← map_boundaryCayley_withDensity_volume, measurableEmbedding_boundaryCayley.ae_map_iff]
  exact ⟨fun h ↦ (withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne')).ae_le h,
    fun h ↦ (withDensity_absolutelyContinuous _ _).ae_le h⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- A function is integrable against normalised arc length exactly when its pullback along the
boundary Cayley map is integrable against `dx / (1 + x²)`. -/
theorem integrable_smul_circleArcLength_iff {f : Circle → E} :
    Integrable f (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) ↔
      Integrable (fun x ↦ f (boundaryCayley x)) upperHalfPlanePoissonMeasure := by
  rw [← map_boundaryCayley_withDensity_volume,
    measurableEmbedding_boundaryCayley.integrable_map_iff,
    withDensity_volume_eq_smul_upperHalfPlanePoissonMeasure,
    integrable_smul_measure (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top]
  rfl

/-- **Change of variables along the boundary Cayley map**: `(1/2π) ∫ f(e^{iθ}) dθ` is
`(1/π) ∫ f(C(x)) dx / (1 + x²)`. -/
theorem integral_smul_circleArcLength [NormedSpace ℝ E] (f : Circle → E) :
    ∫ ζ, f ζ ∂(ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) =
      π⁻¹ • ∫ x, f (boundaryCayley x) ∂upperHalfPlanePoissonMeasure := by
  rw [← map_boundaryCayley_withDensity_volume, measurableEmbedding_boundaryCayley.integral_map,
    withDensity_volume_eq_smul_upperHalfPlanePoissonMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le)]

/-- The three conditions on the density of `C_*(dμ / (π (1 + x²))) + β δ₁` that determine the
divergence, in terms of the density of `μ`: positivity, integrability of the logarithm, and its
integral. -/
private theorem ae_iff_and_integrable_iff (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    ((∀ᵐ ζ ∂(ENNReal.ofReal (2 * π)⁻¹ • circleArcLength),
        0 < (((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          β • Measure.dirac 1).rnDeriv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) ζ).toReal) ↔
      ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
    (Integrable (fun ζ ↦ Real.log
        (((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          β • Measure.dirac 1).rnDeriv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) ζ).toReal)
        (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) ↔
      Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) upperHalfPlanePoissonMeasure) ∧
    ∫ ζ, Real.log
        (((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          β • Measure.dirac 1).rnDeriv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) ζ).toReal
        ∂(ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) =
      π⁻¹ * ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂upperHalfPlanePoissonMeasure := by
  have h := rnDeriv_map_boundaryCayley_add_smul_dirac_comp hμ hβ
  have hPac : upperHalfPlanePoissonMeasure ≪ volume := by
    rw [upperHalfPlanePoissonMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hlog := hPac.ae_le (h.mono fun x hx ↦ congrArg (fun r : ℝ≥0∞ ↦ Real.log r.toReal) hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_smul_circleArcLength_iff]
    exact Filter.eventually_congr (h.mono fun x hx ↦
      iff_of_eq (congrArg (fun r : ℝ≥0∞ ↦ 0 < r.toReal) hx))
  · rw [integrable_smul_circleArcLength_iff]
    exact integrable_congr hlog
  · rw [integral_smul_circleArcLength, smul_eq_mul]
    exact congrArg (π⁻¹ * ·) (integral_congr_ae hlog)

/-- Normalised arc length has mass one. -/
theorem measureReal_univ_smul_circleArcLength :
    (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength).real univ = 1 := by
  rw [measureReal_ennreal_smul_apply, measureReal_def, circleArcLength_univ,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- **The entropy formula.** Let `μ` be a Poisson-finite measure with density `w` relative to
Lebesgue measure, and `β ≥ 0`. If `w > 0` almost everywhere and `log w` is integrable against
`dΠ = dx / (1 + x²)`, then the divergence of normalised arc length `dθ / 2π` from
`ν = C_*(dμ / (π (1 + x²))) + β δ₁` is `ν(X) - 1 - (1/π) ∫ log w dΠ`. The singular part of `μ`
and the atom enter only through the mass `ν(X) = (1/π) ∫ dμ / (1 + x²) + β`. -/
theorem klDiv_circleArcLength_map_boundaryCayley (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞)
    (hpos : ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal)
    (hlog : Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
      upperHalfPlanePoissonMeasure) :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
        ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          β • Measure.dirac 1) =
      ENNReal.ofReal (π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ + β.toReal - 1 -
        π⁻¹ * ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂upperHalfPlanePoissonMeasure) := by
  have := hμ.isFiniteMeasure_withDensity
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  have : IsFiniteMeasure (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨h1, h2, h3⟩ := ae_iff_and_integrable_iff hμ hβ
  rw [klDiv_of_ae_pos_reverse_rnDeriv (h1.2 hpos) (h2.2 hlog), h3,
    measureReal_univ_map_boundaryCayley_add_smul_dirac hμ hβ, measureReal_univ_smul_circleArcLength]

/-- **The infinite case of the entropy formula.** The divergence of normalised arc length from
`C_*(dμ / (π (1 + x²))) + β δ₁` is infinite exactly when the density `w` of `μ` fails to be positive
almost everywhere, or `log w` fails to be integrable against `dx / (1 + x²)`. -/
theorem klDiv_circleArcLength_map_boundaryCayley_eq_top_iff (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    klDiv (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength)
        ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
          β • Measure.dirac 1) = ∞ ↔
      ¬ ((∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
        Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
          upperHalfPlanePoissonMeasure) := by
  have := hμ.isFiniteMeasure_withDensity
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  have : IsFiniteMeasure (ENNReal.ofReal (2 * π)⁻¹ • circleArcLength) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨h1, h2, -⟩ := ae_iff_and_integrable_iff hμ hβ
  rw [klDiv_eq_top_iff_reverse_rnDeriv, h1, h2]

end TauCeti
