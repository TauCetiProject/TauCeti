/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.Average

/-!
# Sphere means by continuous minorants

This file defines the mean of an extended-real function over a sphere `sphere x r` of a normed
space, as the supremum of the averages of its continuous real minorants on that sphere. It is the
sphere counterpart of `TauCeti.ballMean`. Like the ball mean, it needs no integrability, so it
applies to lower semicontinuous functions with poles of value `⊤`, such as superharmonic
functions.

The sphere is parametrized by `θ ↦ x + r • θ` on the unit sphere, carrying the surface measure
`μ.toSphere` of `μ`, the convention of the mean-value property
`InnerProductSpace.HarmonicOnNhd.average_toSphere_eq`. For a real function continuous on the
sphere the sphere mean is its usual average (`ContinuousOn.sphereMean_coe_eq_average`).

## Main declarations

* `TauCeti.sphereMean`: the sphere mean by continuous minorants.
* `TauCeti.sphereMean_le`, `ContinuousMap.average_toSphere_le_sphereMean`: its defining upper and
  lower bounds.
* `TauCeti.le_sphereMean_of_forall_le`: a constant lower bound on the sphere bounds the mean.
* `ContinuousOn.sphereMean_coe_eq_average`: agreement with the average for continuous data.
* `TauCeti.sphereMean_le_average_toReal`: the mean is at most the average of the real part
  when that is integrable and the function is finite almost everywhere on the sphere.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {s t : E → EReal} {x : E} {r : ℝ} {a : EReal}

/-- The mean of `s` over the sphere `sphere x r`: the supremum of the averages of the continuous
real minorants of `s` on the sphere. The sphere is parametrized by `θ ↦ x + r • θ` on the unit
sphere with the surface measure `μ.toSphere`, which describes `sphere x r` for `0 ≤ r`. The
supremum is `⊥` if there are no such minorants. -/
noncomputable def sphereMean (s : E → EReal) (x : E) (r : ℝ) (μ : Measure E := by volume_tac) :
    EReal :=
  ⨆ (φ : C(E, ℝ)) (_ : ∀ y ∈ sphere x r, (φ y : EReal) ≤ s y),
    ((⨍ θ, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal)

/-- The defining supremum of the sphere mean. -/
theorem sphereMean_def (s : E → EReal) (x : E) (r : ℝ) (μ : Measure E) :
    sphereMean s x r μ = ⨆ (φ : C(E, ℝ)) (_ : ∀ y ∈ sphere x r, (φ y : EReal) ≤ s y),
      ((⨍ θ, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) := (rfl)

/-- Every continuous minorant on the sphere contributes a lower bound for the sphere mean. -/
theorem _root_.ContinuousMap.average_toSphere_le_sphereMean (φ : C(E, ℝ))
    (hφ : ∀ y ∈ sphere x r, (φ y : EReal) ≤ s y) :
    ((⨍ θ, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) ≤ sphereMean s x r μ := by
  rw [sphereMean_def]
  exact le_iSup₂ (f := fun (ψ : C(E, ℝ)) _ ↦
    ((⨍ θ, ψ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal)) φ hφ

/-- To bound the sphere mean from above it suffices to bound every test average. -/
theorem sphereMean_le (h : ∀ φ : C(E, ℝ), (∀ y ∈ sphere x r, (φ y : EReal) ≤ s y) →
    ((⨍ θ, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) ≤ a) : sphereMean s x r μ ≤ a := by
  rw [sphereMean_def]
  exact iSup₂_le h

/-- Comparing functions on the sphere suffices to compare their sphere means. -/
theorem sphereMean_mono (h : ∀ y ∈ sphere x r, s y ≤ t y) :
    sphereMean s x r μ ≤ sphereMean t x r μ :=
  sphereMean_le fun φ hφ ↦ φ.average_toSphere_le_sphereMean fun y hy ↦ (hφ y hy).trans (h y hy)

/-- A constant lower bound on the sphere bounds the sphere mean from below. -/
theorem le_sphereMean_of_forall_le [IsFiniteMeasure μ.toSphere] [NeZero μ.toSphere] {c : ℝ}
    (hc : ∀ y ∈ sphere x r, (c : EReal) ≤ s y) : (c : EReal) ≤ sphereMean s x r μ := by
  simpa only [ContinuousMap.const_apply, average_const] using
    (ContinuousMap.const E c).average_toSphere_le_sphereMean (μ := μ) hc

/-- For a real function continuous on the sphere, the sphere mean is its usual average. -/
theorem _root_.ContinuousOn.sphereMean_coe_eq_average [BorelSpace E] [FiniteDimensional ℝ E]
    [IsFiniteMeasure μ.toSphere] {f : E → ℝ}
    (hf : ContinuousOn f (sphere x r)) (hr : 0 ≤ r) :
    sphereMean (fun y ↦ (f y : EReal)) x r μ =
      ((⨍ θ, f (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) := by
  have hmem (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ sphere x r := by
    simp [norm_smul, abs_of_nonneg hr]
  have hint {g : E → ℝ} (hg : ContinuousOn g (sphere x r)) :
      Integrable (fun θ : sphere (0 : E) 1 ↦ g (x + r • (θ : E))) μ.toSphere :=
    (hg.comp_continuous (by fun_prop) hmem).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine le_antisymm (sphereMean_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · exact average_mono_ae (hint φ.continuous.continuousOn) (hint hf)
      (ae_of_all _ fun θ ↦ EReal.coe_le_coe_iff.1 (hφ _ (hmem θ)))
  · obtain ⟨φ, heq⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
      ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
    have hφ : EqOn φ f (sphere x r) := fun y hy ↦ DFunLike.congr_fun heq ⟨y, hy⟩
    have havg : ⨍ θ, φ (x + r • (θ : E)) ∂μ.toSphere = ⨍ θ, f (x + r • (θ : E)) ∂μ.toSphere :=
      congrArg (fun g ↦ ⨍ θ, g θ ∂μ.toSphere) (funext fun θ ↦ hφ (hmem θ))
    rw [← havg]
    exact φ.average_toSphere_le_sphereMean fun y hy ↦ (congrArg Real.toEReal (hφ hy)).le

/-- The mean of a function over the sphere `sphere x r`, `0 ≤ r`, is at most the average of its
real part, as soon as that real part is integrable on the sphere and the function is finite
almost everywhere there. -/
theorem sphereMean_le_average_toReal [BorelSpace E] [FiniteDimensional ℝ E]
    [IsFiniteMeasure μ.toSphere] (hr : 0 ≤ r)
    (hint : Integrable (fun θ : sphere (0 : E) 1 ↦ (s (x + r • (θ : E))).toReal) μ.toSphere)
    (hae : ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere, s (x + r • (θ : E)) ≠ ⊤) :
    sphereMean s x r μ ≤ ((⨍ θ, (s (x + r • (θ : E))).toReal ∂μ.toSphere : ℝ) : EReal) := by
  refine sphereMean_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 <| average_mono_ae ?_ hint ?_
  · exact (φ.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [hae] with θ hθ
  have hle := hφ (x + r • (θ : E)) (by simp [norm_smul, abs_of_nonneg hr])
  exact EReal.coe_le_coe_iff.1 (hle.trans_eq
    (EReal.coe_toReal hθ (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle)).symm)

end Normed

end TauCeti
