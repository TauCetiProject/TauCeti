/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ContinuumRandomTree
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: large conditioned trees and the Brownian continuum random tree

Let `ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, let `b` be a
Brownian bridge and `V b` its Vervaat transform. The tree of offspring law `ν` conditioned to have
`n` vertices is taken with its root and the uniform measure on its vertices, and the limits are in
distribution, in the rooted Gromov–Hausdorff–Prokhorov space.

* With edges of length `1 / √n` the limit is the tree coded by `2 V b`, which is the Brownian
  continuum random tree, with distances divided by `σ`.
* With edges of length `σ / (2 √n)` the limit is the tree coded by `V b`, for every such `ν`.
* Without the roots and the measures, the trees with edges of length `1 / √n` converge in Mathlib's
  Gromov–Hausdorff space.
* With edges of length `1 / √n` the height converges in distribution to `(2 / σ) max V b`.
* For the uniform plane tree with `n` vertices, `σ² = 2`. The limit is the tree coded by `√2 V b`
  for edges of length `1 / √n`, and the tree coded by `V b` for edges of length `1 / √(2 n)`.
* For Poisson offspring of mean `1`, `σ = 1`, and with edges of length `1 / √n` the limit is the
  Brownian continuum random tree itself. Labelling the vertices of the conditioned tree uniformly at
  random and forgetting the order of siblings gives a uniform rooted Cayley tree.
* The span has to be `1`: for the offspring law `½ δ₀ + ½ δ₂`, of mean `1`, variance `1` and span
  `2`, the law conditioned on an even number of vertices is zero, and there is no limit in
  distribution along all `n`, for any edge lengths.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Theorem 2.5, p. 278, for the uniform plane tree with edges of length `1 / √(2 n)`, without the
  measures.
-/

public section

open ContinuousMap Filter MeasureTheory Measure ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.GaltonWatsonContinuumRandomTree

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → C(I, ℝ)}

section

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- With edges of length `1 / √n` the limit is the Brownian continuum random tree with distances
divided by `σ`. -/
example (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (hb : IsBrownianBridge b P) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((crtClass (vervaat (b ω))).scale (√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹) ∂P)) := by
  have hinv : 0 ≤ (√Var[fun k : ℕ ↦ (k : ℝ); ν])⁻¹ := by positivity
  simpa only [crtClass_def, ← codedTreeClass_smul hinv, smul_smul, inv_mul_eq_div] using
    tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat hcrit hvar hspan hb F

/-- With edges of length `σ / (2 √n)` the limit is the tree coded by `V b`, for every offspring law
of mean `1`, finite variance `σ² > 0` and span `1`. -/
theorem tendsto_integral_scaledTreeClass_sqrt_variance_div_two (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hspan : ν.offspringSpan = 1)
    (hb : IsBrownianBridge b P) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√Var[fun k : ℕ ↦ (k : ℝ); ν] / 2 * (√n)⁻¹))
      ∂ν.sizeConditionedLaw n) atTop (𝓝 (∫ ω, F (codedTreeClass (vervaat (b ω))) ∂P)) := by
  have hσ : √Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0 := Real.sqrt_ne_zero'.2 hvar
  have hhalf : 0 ≤ √Var[fun k : ℕ ↦ (k : ℝ); ν] / 2 := by positivity
  have h := tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat hcrit hvar hspan hb
    (F.compContinuous ⟨RootedGHPSpace.scale (√Var[fun k : ℕ ↦ (k : ℝ); ν] / 2), by fun_prop⟩)
  simpa [← codedTreeClass_smul hhalf, smul_smul, div_mul_div_cancel₀, hσ] using h

/-- Without the roots and the measures, the trees with edges of length `1 / √n` converge in
distribution in the Gromov–Hausdorff space. -/
example (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (hb : IsBrownianBridge b P)
    (F : GromovHausdorff.GHSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (GromovHausdorff.toGHSpace (ScaledTree t (√n)⁻¹))
        ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (GromovHausdorff.toGHSpace
        (CodedTree ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)))) ∂P)) := by
  simpa using tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat hcrit hvar hspan hb
    (F.compContinuous ⟨fun p ↦ p.forgetRoot.toGHSpace,
      GHPSpace.continuous_toGHSpace.comp RootedGHPSpace.continuous_forgetRoot⟩)

/-- With edges of length `1 / √n`, the height of the conditioned tree converges in distribution to
`(2 / σ) max V b`. -/
example (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (hb : IsBrownianBridge b P) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹).height ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] * ⨆ s, vervaat (b ω) s) ∂P)) := by
  have hσ : 0 ≤ 2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] := by positivity
  have hmin (ω : Ω) (s : I) : vervaat (b ω) 0 ≤ vervaat (b ω) s := by
    simpa using vervaat_nonneg (b ω) s
  simpa [height_codedTreeClass_smul hσ, height_codedTreeClass (hmin _)] using
    tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat hcrit hvar hspan hb
      (F.compContinuous ⟨RootedGHPSpace.height, RootedGHPSpace.continuous_height⟩)

end

/-- The uniform plane tree with `n` vertices and edges of length `1 / √n` converges in distribution
to the tree coded by `√2 V b`. -/
example (hb : IsBrownianBridge b P) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√n)⁻¹)
        ∂uniformOn {t : PlaneTree Unit | t.size = n}) atTop
      (𝓝 (∫ ω, F (codedTreeClass (√2 • vervaat (b ω))) ∂P)) := by
  simpa [GaltonWatsonLocalLimit.variance_geometricMeasure_half,
    Probability.sizeConditionedLaw_geometric_eq_uniformOn] using
    tendsto_integral_scaledTreeClass_sizeConditionedLaw_vervaat
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half])
      GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half hb F

/-- The uniform plane tree with `n` vertices and edges of length `1 / √(2 n)` converges in
distribution to the tree coded by `V b`. -/
example (hb : IsBrownianBridge b P) (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (√(2 * n))⁻¹)
        ∂uniformOn {t : PlaneTree Unit | t.size = n}) atTop
      (𝓝 (∫ ω, F (codedTreeClass (vervaat (b ω))) ∂P)) := by
  have hscale (n : ℕ) : √2 / 2 * (√n)⁻¹ = (√(2 * n))⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv, Real.sqrt_div_self]
  simpa only [GaltonWatsonLocalLimit.variance_geometricMeasure_half, hscale,
    Probability.sizeConditionedLaw_geometric_eq_uniformOn half_ne_zero half_ne_one] using
    tendsto_integral_scaledTreeClass_sqrt_variance_div_two
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half
      (by simp [GaltonWatsonLocalLimit.variance_geometricMeasure_half])
      GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half hb F

/-- For Poisson offspring of mean `1` and edges of length `1 / √n`, the conditioned tree converges
in distribution to the Brownian continuum random tree. -/
example (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (1 / √n))
        ∂(poissonMeasure 1).sizeConditionedLaw n) atTop (𝓝 (∫ p, F p ∂crtMeasure)) := by
  simpa using tendsto_integral_scaledTreeClass_sizeConditionedLaw_crtMeasure
    (ν := poissonMeasure 1) (by simp) (by simp)
    (Probability.offspringSpan_poissonMeasure one_ne_zero) F

/-- The law `½ δ₀ + ½ δ₂` has mean `1`, variance `1` and span `2`. For no edge lengths `a n` do the
conditioned trees converge in distribution to a probability measure `μ` along all `n`: the means of
`F = 1` do not converge. So the hypothesis of span `1` is needed. -/
example (μ : Measure RootedGHPSpace) [IsProbabilityMeasure μ] (a : ℕ → ℝ) :
    ¬ ∀ F : RootedGHPSpace →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ t, F (scaledTreeClass t (a n))
      ∂GaltonWatsonConditionedTree.binary.sizeConditionedLaw n) atTop (𝓝 (∫ p, F p ∂μ)) := by
  intro h
  have h1 := (h 1).comp (tendsto_id.const_mul_atTop' two_pos)
  simp [Function.comp_def,
    GaltonWatsonConditionedTree.sizeConditionedLaw_binary_eq_zero (even_two_mul _)] at h1

end TauCeti.Examples.GaltonWatsonContinuumRandomTree
