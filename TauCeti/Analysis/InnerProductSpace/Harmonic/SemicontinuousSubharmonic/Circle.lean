/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex

/-!
# Integrability of upper semicontinuous subharmonic functions on circles of `ℂ`

Let `u : ℂ → EReal` be subharmonic on an open `U ⊆ ℂ` in the sense of `TauCeti.ESubharmonicOn`,
and finite somewhere on the connected component of `c` in `U`. On every circle of radius `R > 0`
about `c` whose closed disc lies in `U`:

* `TauCeti.ESubharmonicOn.ae_ne_bot_circleMap`: `u` is finite almost everywhere along the
  parametrization `θ ↦ circleMap c R θ`;
* `TauCeti.ESubharmonicOn.circleIntegrable_toReal`: the real part of `u` is circle integrable.

These come from the sphere statements of
`TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability`
(`TauCeti.ESubharmonicOn.erealIntegral_toSphere_eq_integral_toReal`) through the identification of
the surface measure of the unit circle with arc length
(`TauCeti.erealIntegral_toSphere_eq_erealIntegral_circleMap`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.17 (local
  integrability).
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Real

variable {u : ℂ → EReal} {U : Set ℂ} {c : ℂ} {R : ℝ}

/-- On the circle of radius `R > 0` about `c`, `θ ↦ u (circleMap c R θ)` is upper semicontinuous
when `closedBall c R ⊆ U`, hence measurable. -/
private theorem ESubharmonicOn.measurable_comp_circleMap (hu : ESubharmonicOn u U) (hR : 0 < R)
    (hcR : closedBall c R ⊆ U) : Measurable fun θ ↦ u (circleMap c R θ) :=
  (upperSemicontinuousOn_univ_iff.1 ((hu.upperSemicontinuousOn.mono hcR).comp
    (continuous_circleMap c R).continuousOn fun θ _ ↦
      sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))).measurable

/-- Along the parametrization `θ ↦ circleMap c R θ` of the circle over one period, the
extended-real integral of a subharmonic function is the integral of its real part over the unit
sphere; in particular it is finite. -/
private theorem ESubharmonicOn.erealIntegral_circleMap_eq (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    erealIntegral (volume.restrict (Ioc 0 (2 * π))) (fun θ ↦ u (circleMap c R θ)) =
      ((∫ θ, (u (c + R • (θ : ℂ))).toReal ∂(volume : Measure ℂ).toSphere : ℝ) : EReal) := by
  rw [← hu.erealIntegral_toSphere_eq_integral_toReal hU hfin hR hcR,
    erealIntegral_toSphere_eq_erealIntegral_circleMap fun z ↦ u (c + R • z)]
  simp [circleMap, Complex.real_smul]

/-- **A subharmonic function is finite almost everywhere on circles.** Let `u` be subharmonic on
an open `U ⊆ ℂ` and finite somewhere on the connected component of `c` in `U`. Then on every
circle of radius `R > 0` about `c` whose closed disc lies in `U`, `u (circleMap c R θ)` is not `⊥`
for almost every `θ ∈ (0, 2π]`. -/
theorem ESubharmonicOn.ae_ne_bot_circleMap (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), u (circleMap c R θ) ≠ ⊥ :=
  ae_ne_bot_of_erealIntegral_ne_bot (hu.measurable_comp_circleMap hR hcR).aemeasurable
    (hu.erealIntegral_circleMap_eq hU hfin hR hcR ▸ EReal.coe_ne_bot _)

/-- **A subharmonic function is integrable on circles.** Let `u` be subharmonic on an open
`U ⊆ ℂ` and finite somewhere on the connected component of `c` in `U`. Then on every circle of
radius `R > 0` about `c` whose closed disc lies in `U`, the real part of `u` is circle
integrable. -/
theorem ESubharmonicOn.circleIntegrable_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    CircleIntegrable (fun z ↦ (u z).toReal) c R := by
  have h := hu.erealIntegral_circleMap_eq hU hfin hR hcR
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  exact integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
    (hu.measurable_comp_circleMap hR hcR).aemeasurable (h ▸ EReal.coe_ne_bot _)
    (h ▸ EReal.coe_ne_top _)


end TauCeti
