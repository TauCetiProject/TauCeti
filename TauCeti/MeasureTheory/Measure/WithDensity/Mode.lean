/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Continuous densities and modes

A measure `μ` that is σ-finite and charges every nonempty open set determines a continuous density
with respect to it: if `μ.withDensity f = μ.withDensity g` for continuous `f` and `g`, then
`f = g`, since the two densities agree almost everywhere and the set where two continuous
functions differ is open.

A **mode** of a measure `ν` on a space with a reference measure `volume` is a point where some
continuous real density of `ν` with respect to `volume` attains its maximum. Measures without a
continuous density have no mode. If `volume` is σ-finite and charges every nonempty open set,
the continuous density is unique where it is positive, so for a measure with a nonnegative
continuous density `F` the modes are exactly the maximizers of `F`. Continuity is essential: the
standard Gaussian density changed to `1` at the point `5` is another density of the same
measure, maximized at `5`.

## Main definitions

* `MeasureTheory.Measure.IsMode ν u`: `u` is a mode of `ν`.

## Main results

* `MeasureTheory.withDensity_eq_iff_of_continuous`: continuous densities are unique.
* `MeasureTheory.Measure.isMode_withDensity_iff`: the modes of `volume.withDensity (ofReal ∘ F)`
  for a nonnegative continuous `F` are the maximizers of `F`.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  §5.3, p. 513.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- **Continuous densities are unique.** For a σ-finite measure that charges every nonempty open
set, two continuous densities that define the same measure are equal. -/
theorem withDensity_eq_iff_of_continuous {μ : Measure α} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {f g : α → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g) :
    μ.withDensity f = μ.withDensity g ↔ f = g := by
  rw [withDensity_eq_iff_of_sigmaFinite hf.measurable.aemeasurable hg.measurable.aemeasurable,
    hf.ae_eq_iff_eq μ hg]

namespace Measure

/-- A point `u` is a **mode** of the measure `ν` when some continuous real density of `ν` with
respect to `volume` attains its maximum at `u`. A measure without a continuous density has no
mode. -/
def IsMode {E : Type*} [TopologicalSpace E] [MeasureSpace E] (ν : Measure E) (u : E) : Prop :=
  ∃ f : E → ℝ, Continuous f ∧ ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ∀ v, f v ≤ f u

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E] {ν : Measure E} {u : E}

/-- Unfolding `MeasureTheory.Measure.IsMode`. -/
theorem isMode_iff : ν.IsMode u ↔ ∃ f : E → ℝ, Continuous f ∧
    ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧ ∀ v, f v ≤ f u :=
  Iff.rfl

/-- **The modes of a measure with a continuous density.** If `volume` is σ-finite and charges
every nonempty open set, and `F` is continuous and nonnegative, then the modes of
`volume.withDensity (ofReal ∘ F)` are exactly the maximizers of `F`. -/
theorem isMode_withDensity_iff [OpensMeasurableSpace E] [SigmaFinite (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] {F : E → ℝ} (hF : Continuous F) (hF₀ : ∀ x, 0 ≤ F x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (F x)).IsMode u ↔ ∀ v, F v ≤ F u := by
  refine ⟨fun ⟨f, hf, heq, hmax⟩ v ↦ ?_, fun h ↦ ⟨F, hF, rfl, h⟩⟩
  have hfF := (withDensity_eq_iff_of_continuous (f := fun x ↦ ENNReal.ofReal (F x))
    (g := fun x ↦ ENNReal.ofReal (f x)) (ENNReal.continuous_ofReal.comp hF)
    (ENNReal.continuous_ofReal.comp hf)).mp heq
  -- `F x = max (f x) 0`, read off from `ofReal (F x) = ofReal (f x)`.
  have hmaxF (x : E) : F x = max (f x) 0 := by
    rw [← ENNReal.toReal_ofReal (hF₀ x), ← ENNReal.toReal_ofReal', congrFun hfF x]
  rw [hmaxF, hmaxF]
  exact max_le_max_right 0 (hmax v)

end Measure

end MeasureTheory
