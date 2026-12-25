/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The shot-noise field of a random measure

A random measure `Φ` on centres and weights `S × ℝ≥0` and a kernel `k : S → S → ℝ≥0∞` define the
**shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))`, which is the sum of `γ k(c, x)` over the
points `(c, γ)` of `Φ` when `Φ` is a sum of Dirac masses. This file gives the definition and the
facts that hold for every random measure; the moments of the field of a Poisson random measure are
in `TauCeti.Probability.PointProcess.Poisson.ShotNoise.Field`.

## Main definitions

* `TauCeti.Probability.shotNoiseField Φ k x ω`: the shot-noise field `∫ γ k(c, x) (Φ ω)(d(c, γ))`.

## Main results

* `TauCeti.Probability.shotNoiseField_of_eq_sum_dirac`: for `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}` the field is
  `∑ᵢ γᵢ k(cᵢ, x)`.
* `TauCeti.Probability.measurable_shotNoiseField`: the field at a point is measurable in the
  sample.
* `TauCeti.Probability.measurable_shotNoiseField_left`: for s-finite `Φ ω`, the field is
  measurable in the point.
* `TauCeti.Probability.lintegral_shotNoiseField_eq`: for s-finite `Φ ω` and `ν`,
  `∫ Z dν = ∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 5.2.
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace S] {Φ : Ω → Measure (S × ℝ≥0)} {k : S → S → ℝ≥0∞}

/-- The **shot-noise field** `Z(x) = ∫ γ k(c, x) Φ(d(c, γ))` of a random measure `Φ` on centres
and weights, with kernel `k`; it is the sum of `γ k(c, x)` over the points `(c, γ)` of `Φ`. -/
def shotNoiseField (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω)

/-- The defining formula of the shot-noise field. -/
theorem shotNoiseField_def (Φ : Ω → Measure (S × ℝ≥0)) (k : S → S → ℝ≥0∞) (x : S) (ω : Ω) :
    shotNoiseField Φ k x ω = ∫⁻ p, (p.2 : ℝ≥0∞) * k p.1 x ∂(Φ ω) :=
  (rfl)

/-- The shot-noise field of a random measure with no points vanishes. -/
@[simp]
theorem shotNoiseField_zero_measure (k : S → S → ℝ≥0∞) :
    shotNoiseField (0 : Ω → Measure (S × ℝ≥0)) k = 0 := by
  funext x ω
  simp [shotNoiseField_def]

/-- A zero kernel gives the zero field for every driving measure. -/
@[simp]
theorem shotNoiseField_zero_kernel (Φ : Ω → Measure (S × ℝ≥0)) :
    shotNoiseField Φ (0 : S → S → ℝ≥0∞) = 0 := by
  funext x ω
  simp [shotNoiseField_def]

/-- For `Φ ω = ∑ᵢ δ_{(cᵢ, γᵢ)}`, a sum of Dirac masses, the shot-noise field is the sum
`∑ᵢ γᵢ k(cᵢ, x)` over the points. -/
theorem shotNoiseField_of_eq_sum_dirac {ι : Type*} {x : S} {ω : Ω}
    (hk : Measurable fun c ↦ k c x) {c : ι → S} {γ : ι → ℝ≥0}
    (hΦ : Φ ω = Measure.sum fun i ↦ Measure.dirac (c i, γ i)) :
    shotNoiseField Φ k x ω = ∑' i, (γ i : ℝ≥0∞) * k (c i) x := by
  simp only [shotNoiseField_def, hΦ, lintegral_sum_measure, lintegral_dirac' _
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x)]

/-- For a sample `ω` at which `Φ ω` is s-finite, the shot-noise field is a measurable function of
the point, for a jointly measurable kernel. -/
@[fun_prop]
theorem measurable_shotNoiseField_left {ω : Ω} [SFinite (Φ ω)] (hk : Measurable (uncurry k)) :
    Measurable fun x ↦ shotNoiseField Φ k x ω :=
  (by fun_prop : Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x)
    ).lintegral_prod_right'

/-- For a sample `ω` at which `Φ ω` is s-finite and an s-finite measure `ν` on `S`, the
`ν`-integral of the shot-noise field is `∫ γ (∫ k(c, x) ν(dx)) Φ(d(c, γ))`. -/
theorem lintegral_shotNoiseField_eq {ω : Ω} [SFinite (Φ ω)] (hk : Measurable (uncurry k))
    (ν : Measure S) [SFinite ν] :
    ∫⁻ x, shotNoiseField Φ k x ω ∂ν = ∫⁻ p, (p.2 : ℝ≥0∞) * ∫⁻ x, k p.1 x ∂ν ∂Φ ω := by
  simp only [shotNoiseField_def]
  rw [lintegral_lintegral_swap (by fun_prop :
    Measurable (uncurry fun (x : S) (p : S × ℝ≥0) ↦ (p.2 : ℝ≥0∞) * k p.1 x)).aemeasurable]
  exact lintegral_congr fun p ↦ lintegral_const_mul _ (hk.comp measurable_prodMk_left)

variable [MeasurableSpace Ω]

/-- The shot-noise field at a point is a measurable function of the sample, for a measurable
random measure. -/
@[fun_prop]
theorem measurable_shotNoiseField (hΦ : Measurable Φ) {x : S} (hk : Measurable fun c ↦ k c x) :
    Measurable (shotNoiseField Φ k x) :=
  (Measure.measurable_lintegral
    (by fun_prop : Measurable fun p : S × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * k p.1 x)).comp hΦ

end TauCeti.Probability
