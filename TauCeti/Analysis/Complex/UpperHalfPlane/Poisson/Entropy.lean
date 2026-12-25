/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.CircleMeasure
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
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

* `MeasureTheory.Measure.cayleyCircleMeasure`: the measure
  `ν = C_*(dμ / (π (1 + x²))) + β δ₁` on the circle,
  finite for a Poisson-finite `μ` and a finite `β` (`TauCeti.isFiniteMeasure_cayleyCircleMeasure`).
* `MeasureTheory.Measure.cayleyCircleMeasure_apply_one` and
  `MeasureTheory.Measure.cayleyPushforward_cayleyCircleMeasure`: `ν` has mass `β` at `1`, and its
  Cayley pushforward to the real line is `dμ / (π (1 + x²))`.
* `MeasureTheory.Measure.cayleyCircleMeasure_apply`,
  `MeasureTheory.Measure.cayleyCircleMeasure_univ` and `TauCeti.integral_cayleyCircleMeasure`: the
  value of `ν` on a measurable set, its total mass, and integration against `ν`.
* `TauCeti.cayleyCircleMeasure_volume_zero`: for `μ = dx` and `β = 0`, `ν = σ`.
* `TauCeti.rnDeriv_cayleyCircleMeasure_normalizedCircleArcLength_comp_boundaryCayley`: the density
  of `ν` relative to `σ`.
* `TauCeti.klDiv_normalizedCircleArcLength_cayleyCircleMeasure`: the entropy formula.
* `TauCeti.klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff`: when the divergence is
  infinite.
* `TauCeti.IsPoissonFinite.coe_toCircle_eq_cayleyCircleMeasure`: `ν` is the finite measure
  `TauCeti.IsPoissonFinite.toCircle`; `TauCeti.klDiv_normalizedCircleArcLength_toCircle` and
  `TauCeti.klDiv_normalizedCircleArcLength_toCircle_eq_top_iff` state the entropy formula for it.

## References

* R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*,
  Ann. of Math. 158 (2003), arXiv:math-ph/0112008, §5.
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace TauCeti

/-- The measure `ν = C_*(dμ / (π (1 + x²))) + β δ₁` on the circle, for a measure `μ` on the real
line, a mass `β` and the boundary Cayley map `C`. The weight `1 / (π (1 + x²))` is Mathlib's
standard Cauchy density `ProbabilityTheory.cauchyPDF 0 1`. -/
noncomputable def _root_.MeasureTheory.Measure.cayleyCircleMeasure (μ : Measure ℝ) (β : ℝ≥0∞) :
    Measure Circle :=
  (μ.withDensity (cauchyPDF 0 1)).map boundaryCayley +
    β • Measure.dirac 1

/-- The defining formula of `MeasureTheory.Measure.cayleyCircleMeasure`. -/
theorem _root_.MeasureTheory.Measure.cayleyCircleMeasure_def (μ : Measure ℝ) (β : ℝ≥0∞) :
    μ.cayleyCircleMeasure β =
      (μ.withDensity (cauchyPDF 0 1)).map boundaryCayley +
        β • Measure.dirac 1 :=
  (rfl)

/-- The value of `C_*(dμ / (π (1 + x²))) + β δ₁` on a measurable set `s`: the integral of the
Cauchy density against `μ` over `C⁻¹(s)`, plus `β` times the point mass of `s` at `1`. -/
theorem _root_.MeasureTheory.Measure.cayleyCircleMeasure_apply (μ : Measure ℝ) (β : ℝ≥0∞)
    {s : Set Circle} (hs : MeasurableSet s) :
    μ.cayleyCircleMeasure β s =
      ∫⁻ x in boundaryCayley ⁻¹' s, cauchyPDF 0 1 x ∂μ + β * Measure.dirac 1 s := by
  rw [Measure.cayleyCircleMeasure_def, add_apply,
    Measure.map_apply continuous_boundaryCayley.measurable hs,
    withDensity_apply _ (continuous_boundaryCayley.measurable hs), smul_apply, smul_eq_mul]

/-- The total mass of `C_*(dμ / (π (1 + x²))) + β δ₁` is `∫ dμ / (π (1 + x²)) + β`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.cayleyCircleMeasure_univ (μ : Measure ℝ) (β : ℝ≥0∞) :
    μ.cayleyCircleMeasure β univ = ∫⁻ x, cauchyPDF 0 1 x ∂μ + β := by
  rw [Measure.cayleyCircleMeasure_apply _ _ .univ, preimage_univ, Measure.restrict_univ,
    measure_univ, mul_one]

/-- The measure `C_*(dμ / (π (1 + x²))) + β δ₁` has mass `β` at `1`, which the boundary Cayley map
misses. -/
@[simp]
theorem _root_.MeasureTheory.Measure.cayleyCircleMeasure_apply_one (μ : Measure ℝ) (β : ℝ≥0∞) :
    μ.cayleyCircleMeasure β {1} = β := by
  rw [Measure.cayleyCircleMeasure_def, add_apply, Measure.map_boundaryCayley_apply_one]
  simp

/-- The Cayley pushforward of `C_*(dμ / (π (1 + x²))) + β δ₁` to the real line is
`dμ / (π (1 + x²))`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.cayleyPushforward_cayleyCircleMeasure (μ : Measure ℝ)
    (β : ℝ≥0∞) : (μ.cayleyCircleMeasure β).cayleyPushforward = μ.withDensity (cauchyPDF 0 1) := by
  rw [Measure.cayleyCircleMeasure_def, Measure.cayleyPushforward_map_boundaryCayley_add_smul_dirac]

/-- **The free case.** For Lebesgue measure and no atom, `C_*(dx / (π (1 + x²)))` is normalised arc
length. -/
@[simp]
theorem cayleyCircleMeasure_volume_zero :
    (volume : Measure ℝ).cayleyCircleMeasure 0 = normalizedCircleArcLength := by
  rw [Measure.cayleyCircleMeasure_def, zero_smul, add_zero,
    ← cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, map_boundaryCayley_cauchyMeasure]

variable {μ : Measure ℝ} {β : ℝ≥0∞}

/-- For a Poisson-finite `μ` and a finite mass `β`, the measure `C_*(dμ / (π (1 + x²))) + β δ₁` is
finite. -/
theorem isFiniteMeasure_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    IsFiniteMeasure (μ.cayleyCircleMeasure β) := by
  have := hμ.isFiniteMeasure_withDensity_cauchyPDF
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  rw [Measure.cayleyCircleMeasure_def]
  infer_instance

/-- The density of `C_*(dμ / (π (1 + x²))) + β δ₁` relative to normalised arc length is, in the
coordinate `x` of the real line, the density of `μ` relative to Lebesgue measure. The singular part
of `μ` and the atom do not contribute. -/
theorem rnDeriv_cayleyCircleMeasure_normalizedCircleArcLength_comp_boundaryCayley
    (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    (fun x ↦ (μ.cayleyCircleMeasure β).rnDeriv normalizedCircleArcLength (boundaryCayley x))
      =ᵐ[volume] μ.rnDeriv volume := by
  have := hμ.isFiniteMeasureOnCompacts
  have := hμ.isFiniteMeasure_withDensity_cauchyPDF
  have := isPoissonFinite_volume.isFiniteMeasure_withDensity_cauchyPDF
  have : IsFiniteMeasure (β • Measure.dirac (1 : Circle)) := Measure.smul_finite _ hβ
  rw [Measure.cayleyCircleMeasure_def, ← map_boundaryCayley_cauchyMeasure,
    cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  set g : ℝ → ℝ≥0∞ := cauchyPDF 0 1
  have hg : Measurable g := by fun_prop
  have hg0 (x : ℝ) : g x ≠ 0 := (ENNReal.ofReal_pos.2 (cauchyPDF_pos 0 one_ne_zero x)).ne'
  have hgt (x : ℝ) : g x ≠ ∞ := ENNReal.ofReal_ne_top
  have hac : volume ≪ volume.withDensity g := by
    rw [← cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
      cauchyMeasure_zero_one_eq_smul_upperHalfPlanePoissonMeasure]
    exact volume_absolutelyContinuous_upperHalfPlanePoissonMeasure.smul_right
      (by simp [Real.pi_pos])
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

/-- Integration against `C_*(dμ / (π (1 + x²))) + β δ₁`: the integral of `f` is the integral of
`f ∘ C` against `dμ / (π (1 + x²))`, plus `β f(1)`. -/
theorem integral_cayleyCircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Circle → E} (hf : Integrable f (μ.cayleyCircleMeasure β)) :
    ∫ ζ, f ζ ∂μ.cayleyCircleMeasure β =
      ∫ x, cauchyPDFReal 0 1 x • f (boundaryCayley x) ∂μ + β.toReal • f 1 := by
  rw [Measure.cayleyCircleMeasure_def, integrable_add_measure] at hf
  rw [Measure.cayleyCircleMeasure_def, integral_add_measure hf.1 hf.2,
    measurableEmbedding_boundaryCayley.integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 1)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_smul_measure, integral_dirac]
  simp_rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le]

/-- The total mass of `C_*(dμ / (π (1 + x²))) + β δ₁` is `(1/π) ∫ dμ / (1 + x²) + β`. -/
theorem measureReal_univ_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    (μ.cayleyCircleMeasure β).real univ = π⁻¹ * ∫ x, (1 + x ^ 2)⁻¹ ∂μ + β.toReal := by
  have := isFiniteMeasure_cayleyCircleMeasure hμ hβ
  -- The total mass is the integral of the constant `1`.
  have h := integral_cayleyCircleMeasure (μ := μ) (β := β) (integrable_const (1 : ℝ))
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp_rw [h, smul_eq_mul, mul_one, cauchyPDFReal_def, integral_const_mul]
  simp [add_comm]

/-- The three conditions on the density of `C_*(dμ / (π (1 + x²))) + β δ₁` that determine the
divergence, in terms of the density of `μ`: positivity, integrability of the logarithm, and its
integral. -/
private theorem ae_iff_and_integrable_iff (hμ : IsPoissonFinite μ) (hβ : β ≠ ∞) :
    ((∀ᵐ ζ ∂normalizedCircleArcLength,
        0 < ((μ.cayleyCircleMeasure β).rnDeriv normalizedCircleArcLength ζ).toReal) ↔
      ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
    (Integrable (fun ζ ↦ Real.log
        ((μ.cayleyCircleMeasure β).rnDeriv normalizedCircleArcLength ζ).toReal)
        normalizedCircleArcLength ↔
      Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) upperHalfPlanePoissonMeasure) ∧
    ∫ ζ, Real.log ((μ.cayleyCircleMeasure β).rnDeriv normalizedCircleArcLength ζ).toReal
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
    klDiv normalizedCircleArcLength (μ.cayleyCircleMeasure β) =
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
    klDiv normalizedCircleArcLength (μ.cayleyCircleMeasure β) = ∞ ↔
      ¬ ((∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
        Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
          upperHalfPlanePoissonMeasure) := by
  have := isFiniteMeasure_cayleyCircleMeasure hμ hβ
  obtain ⟨h1, h2, -⟩ := ae_iff_and_integrable_iff hμ hβ
  rw [klDiv_eq_top_iff_reverse_rnDeriv, h1, h2]

/-! ### The entropy formula for `TauCeti.IsPoissonFinite.toCircle` -/

/-- The finite measure `TauCeti.IsPoissonFinite.toCircle` of `(β, μ)` is
`MeasureTheory.Measure.cayleyCircleMeasure μ β`. -/
theorem IsPoissonFinite.coe_toCircle_eq_cayleyCircleMeasure (hμ : IsPoissonFinite μ) (β : ℝ≥0) :
    (hμ.toCircle β : Measure Circle) = μ.cayleyCircleMeasure β := by
  rw [hμ.coe_toCircle, Measure.cayleyCircleMeasure_def]
  congr 3
  ext x
  simp [cauchyPDF_def, cauchyPDFReal_def, mul_comm, add_comm]

/-- **The entropy formula** for the circle measure `ν` of `(β, μ)`, in terms of its total mass: if
the density `w` of `μ` is positive almost everywhere and `log w` is integrable against
`dΠ = dx / (1 + x²)`, the divergence of normalised arc length from `ν` is
`ν(X) - 1 - (1/π) ∫ log w dΠ`. -/
theorem klDiv_normalizedCircleArcLength_toCircle (hμ : IsPoissonFinite μ) (β : ℝ≥0)
    (hpos : ∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal)
    (hlog : Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
      upperHalfPlanePoissonMeasure) :
    klDiv normalizedCircleArcLength (hμ.toCircle β : Measure Circle) =
      ENNReal.ofReal ((hμ.toCircle β).mass - 1 -
        π⁻¹ * ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂upperHalfPlanePoissonMeasure) := by
  have hmass : ((hμ.toCircle β).mass : ℝ) = (μ.cayleyCircleMeasure β).real univ := by
    rw [← hμ.coe_toCircle_eq_cayleyCircleMeasure, measureReal_def, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal]
  rw [hmass, measureReal_univ_cayleyCircleMeasure hμ ENNReal.coe_ne_top,
    hμ.coe_toCircle_eq_cayleyCircleMeasure,
    klDiv_normalizedCircleArcLength_cayleyCircleMeasure hμ ENNReal.coe_ne_top hpos hlog]

/-- The divergence of normalised arc length from the circle measure of `(β, μ)` is infinite exactly
when the density `w` of `μ` fails to be positive almost everywhere, or `log w` fails to be
integrable against `dx / (1 + x²)`. -/
theorem klDiv_normalizedCircleArcLength_toCircle_eq_top_iff (hμ : IsPoissonFinite μ) (β : ℝ≥0) :
    klDiv normalizedCircleArcLength (hμ.toCircle β : Measure Circle) = ∞ ↔
      ¬ ((∀ᵐ x, 0 < (μ.rnDeriv volume x).toReal) ∧
        Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
          upperHalfPlanePoissonMeasure) := by
  rw [hμ.coe_toCircle_eq_cayleyCircleMeasure,
    klDiv_normalizedCircleArcLength_cayleyCircleMeasure_eq_top_iff hμ ENNReal.coe_ne_top]

end TauCeti
