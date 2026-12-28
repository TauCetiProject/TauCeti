/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.VervaatLimit
import TauCeti.Examples.Combinatorics.Tree.Plane.Interpolated.Path
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.BrownianMotion.Bridge.Minimum
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: limits of Łukasiewicz paths of size-conditioned trees

Let `b` be a Brownian bridge.

* For the uniform plane tree with `n` vertices, which is the conditioned tree of geometric offspring
  of parameter `½`, the variance is `2`, the scale `σ √n` is `√(2 n)`, and the interpolated
  Łukasiewicz path divided by this scale converges in distribution to the Vervaat transform of `b`.
  For `n ≥ 1` there are `catalan (n - 1)` such trees.
* For the offspring law `½ δ₀ + ½ δ₂`, of mean `1`, variance `1` and span `2`, the law conditioned
  on an even number of vertices is the zero measure. So the paths do not converge in distribution
  along all `n`, for any scales, and the hypothesis of span `1` is needed.
* For an offspring law of finite positive variance `σ²`, not necessarily of mean `1`, the limit is
  the Vervaat transform of `b` as soon as the path of `n` independent offspring numbers conditioned
  on adding up to `n - 1`, divided by `σ √n`, converges in distribution to `b`. This hypothesis
  implies that the span is `1`.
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
to the Vervaat transform of the bridge. For a law of mean `1` and span `1` the hypothesis `h` holds
(`MeasureTheory.Measure.tendsto_integral_interpolate_lukasiewiczPath_cond`). (The variance is `0` in
Lean when it is infinite, so `hσ` implies that it is finite.) -/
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

/-- The Łukasiewicz path of the uniform plane tree with `n` vertices, divided by `√(2 n)`, converges
in distribution to the Vervaat transform of the Brownian bridge. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / √(2 * n)) ∂uniformOn {t : PlaneTree Unit | t.size = n})
      atTop (𝓝 (∫ ω, F (vervaat (b ω)) ∂P)) := by
  simpa [GaltonWatsonLocalLimit.variance_geometricMeasure_half,
    Probability.sizeConditionedLaw_geometric_eq_uniformOn] using
    tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half])
      GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half hb F

/-- For geometric offspring of parameter `½` the conditioned tree is uniform. -/
example (t : PlaneTree Unit) : (geometricMeasure half).sizeConditionedLaw t.size {t} =
    ((catalan (t.size - 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  Probability.sizeConditionedLaw_geometricMeasure_singleton half_ne_zero
    half_ne_one rfl

/-- The law `½ δ₀ + ½ δ₂` has mean `1` (`offspringMean_binary`), variance `1` (`variance_binary`)
and span `2` (`offspringSpan_binary`). For no scales `c n` do the means of every bounded continuous
`F` converge to its mean for a random path `X`: this fails for `F = 1`. So the hypothesis of span
`1` is needed. -/
example [IsProbabilityMeasure P] (X : Ω → C(I, ℝ)) (c : ℕ → ℝ) :
    ¬ ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / c n)
          ∂GaltonWatsonConditionedTree.binary.sizeConditionedLaw n)
        atTop (𝓝 (∫ ω, F (X ω) ∂P)) := by
  intro h
  have h1 := (h 1).comp (tendsto_id.const_mul_atTop' two_pos)
  simp [Function.comp_def,
    GaltonWatsonConditionedTree.sizeConditionedLaw_binary_eq_zero (even_two_mul _)] at h1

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
