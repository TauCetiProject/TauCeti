/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.VervaatLimit
import TauCeti.Examples.Combinatorics.Tree.Plane.Interpolated.Path
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.BrownianMotion.Bridge.Minimum
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: limits of Łukasiewicz paths of size-conditioned trees

Let `b` be a Brownian bridge. The first examples take as a hypothesis that the interpolated
Łukasiewicz path of `n` independent offspring numbers of variance `σ²`, conditioned on adding up to
`n - 1` and divided by `σ √n`, converges in distribution to `b`, and deduce the limit of the
Łukasiewicz path of the size-conditioned tree.

* If the offspring law has finite positive variance and satisfies this hypothesis, the limit is the
  Vervaat transform of `b`.
* For geometric offspring of parameter `½`, the variance is `2` and the scale `σ √n` is `√(2 n)`.
  The conditioned tree with `n ≥ 1` vertices is uniform among the `catalan (n - 1)` plane trees with
  `n` vertices.
* The limit is nonnegative, almost surely positive on `(0, 1)`, and vanishes at `0` and `1`, while
  almost every path of `b` takes a negative value.
* The scales have to tend to infinity. For the constant word `[1, 0]` and the constant scale `1`,
  the rotation at the Vervaat index does not change the word, whose path ends at `-1`, while its
  Vervaat transform ends at `0`.
-/

public section

open ContinuousMap Filter MeasureTheory Measure ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti.Examples.VervaatLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)}

/-- Let `σ²` be the variance of the offspring law, finite and positive. If the interpolated path of
the conditioned offspring numbers divided by `σ √n` converges in distribution to a Brownian bridge,
then the interpolated path of the size-conditioned tree divided by `σ √n` converges in distribution
to the Vervaat transform of the bridge. (The variance is `0` in Lean when it is infinite, so `hσ`
implies that it is finite.) -/
theorem tendsto_integral_sizeConditionedLaw_of_isBrownianBridge {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hσ : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P))) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))
          ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ ω, F (vervaat (b ω)) ∂P)) :=
  have := hb.isProbabilityMeasure
  tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw ν
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.sqrt_pos.2 hσ)) hb.aemeasurable hb.ae_continuousAt_vervaat h F

/-- For geometric offspring of parameter `½` the scale is `√(2 n)`. -/
example (hb : IsBrownianBridge b P)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / √(2 * n))
          ∂(Measure.pi fun _ : Fin n ↦ geometricMeasure half)[|{x | ∑ j, x j + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P))) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / √(2 * n)) ∂(geometricMeasure half).sizeConditionedLaw n)
      atTop (𝓝 (∫ ω, F (vervaat (b ω)) ∂P)) := by
  have hscale (n : ℕ) : √Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] * √n = √(2 * n) := by
    rw [GaltonWatsonLocalLimit.variance_geometricMeasure_half, Real.sqrt_mul zero_le_two]
  have := tendsto_integral_sizeConditionedLaw_of_isBrownianBridge (ν := geometricMeasure half)
    (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half]) hb
    (by simpa only [hscale] using h) F
  simpa only [hscale] using this

/-- For geometric offspring of parameter `½` the conditioned tree is uniform. -/
example (t : PlaneTree Unit) : (geometricMeasure half).sizeConditionedLaw t.size {t} =
    ((catalan (t.size - 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  Probability.sizeConditionedLaw_geometricMeasure_singleton half_ne_zero
    (fun h ↦ by simpa using congrArg Subtype.val h) rfl

/-- The limit is nonnegative, vanishes at `0` and `1`, and is almost surely positive on `(0, 1)`. -/
example (hb : IsBrownianBridge b P) :
    (∀ ω, (∀ t, 0 ≤ vervaat (b ω) t) ∧ vervaat (b ω) 0 = 0 ∧ vervaat (b ω) 1 = 0) ∧
      ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < vervaat (b ω) t :=
  ⟨fun ω ↦ vervaat_nonneg_zero_one (b ω), hb.ae_pos_vervaat⟩

/-- Almost every path of the bridge takes a negative value, so it is not an excursion. -/
example (hb : IsBrownianBridge b P) : ∀ᵐ ω ∂P, ∃ t, b ω t < 0 :=
  (hb.ae_exists_neg zero_lt_one).mono fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩

/-- The scales have to tend to infinity in
`MeasureTheory.TendstoInDistribution.interpolate_lukasiewiczPath_rotate_vervaatIndex`: its other
hypotheses hold for the constant word `[1, 0]` and the constant scale `1`, but not its
conclusion. -/
example : ∃ (w : List ℕ) (x : C(I, ℝ)), w.sum + 1 = w.length ∧ ContinuousAt vervaat x ∧
    TendstoInDistribution (fun (_ : ℕ) (_ : Unit) ↦ interpolate w.length fun k ↦
      (w.lukasiewiczPath k : ℝ) / 1) atTop (fun _ ↦ x) (fun _ ↦ dirac ()) (dirac ()) ∧
    ¬ TendstoInDistribution (fun (_ : ℕ) (_ : Unit) ↦ interpolate w.length fun k ↦
      ((w.rotate w.vervaatIndex).lukasiewiczPath k : ℝ) / 1) atTop (vervaat ∘ fun _ ↦ x)
        (fun _ ↦ dirac ()) (dirac ()) := by
  refine ⟨[1, 0], interpolate 2 fun k ↦ (([1, 0] : List ℕ).lukasiewiczPath k : ℝ) / 1, by simp,
    by simpa only [div_one] using InterpolatedPath.continuousAt_vervaat_interpolate_one_zero,
    .const_const, fun h ↦ ?_⟩
  -- The two constant limits would agree, but at time `1` they are `-1` and `0`.
  rw [InterpolatedPath.vervaatIndex_one_zero] at h
  have hmap := tendstoInDistribution_unique _ h (.const_const (μ' := dirac ()))
  simp only [Function.comp_def, Measure.map_const, measure_univ, one_smul,
    dirac_eq_dirac_iff] at hmap
  simpa using DFunLike.congr_fun hmap 1

end TauCeti.Examples.VervaatLimit
