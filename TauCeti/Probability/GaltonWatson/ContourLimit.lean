/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Topology.ContinuousMap.Vervaat
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.Probability.GaltonWatson.JointLimit
import TauCeti.Probability.GaltonWatson.VervaatLimit

/-!
# Aldous's limit theorem for contours of conditioned trees

Let `ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, and let `T n` be the
Bienaymé–Galton–Watson tree of `ν` conditioned to have `n` vertices. Its contour
`C 0, …, C (2 (n - 1))` is the sequence of the depths of the vertices visited by the depth-first
walk. Aldous numbers these values `1, …, 2 n - 1` and puts the value of number `i` at the time
`i / (2 n)`. With the value `0` at the times `0` and `1`, linear interpolation and edges of length
`σ / √n`, this gives the path `t ↦ (σ / √n) C (2 n t - 1)` on `[0, 1]`, equal to `0` near the ends,
for `2 n t ≤ 1` and for `2 n t ≥ 2 n - 1`. Aldous's Theorem 23 says that it converges in
distribution to twice the normalized Brownian excursion. This file proves this theorem, with the
Vervaat transform of a Brownian bridge as the limit excursion.

In Lean the path is `(σ / √n) • interpolate (2 * n) fun k ↦ C (k - d)` for `d = 1`: the contour runs
at two steps for each vertex, after waiting `d` steps at the root. The theorems hold for every fixed
delay `d`. For `d = 0` the path is `t ↦ (σ / √n) C (2 n t)`, the other usual clock.

For `n ≥ 2` these paths differ from the contour function `TauCeti.PlaneTree.contourFunction`, which
runs at speed `2 (n - 1)` and reaches the end of the walk at the time `1`. Before scaling, they are
at uniform distance at most `max d (2 - d)` from it, whatever the tree
(`TauCeti.PlaneTree.dist_interpolate_contour_contourFunction_le`), so after scaling they have the
same limit.

## Main results

In the namespace `MeasureTheory.Measure`:

* `tendsto_integral_smul_interpolate_contour_sizeConditionedLaw_vervaat`: Aldous's theorem, for
  every delay `d`.
* `tendsto_integral_lukasiewiczPath_heightFunction_interpolate_contour_sizeConditionedLaw_vervaat`:
  the limit is joint with those of the Łukasiewicz path and of the height function.

## References

* D. Aldous, *The continuum random tree III*, Ann. Probab. 21 (1993), 248–289, Theorem 23, p. 280.
* J.-F. Marckert and A. Mokkadem, *The depth first processes of Galton–Watson trees converge to the
  same Brownian excursion*, Ann. Probab. 31 (2003), 1655–1678, Theorems 1–3, pp. 1659–1660, for the
  joint limit, under an exponential moment.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, Definition 3 and Theorem 3, for the clock `d = 0`.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.StableTrees.FiniteVarianceContour`, theorem
  `tendsto_exactHeightContour_finiteVariance`: an earlier formalization of the joint limit of the
  height function and of the contour with the clock `d = 0`, with the Vervaat transform of the
  Brownian bridge as the limit. The module `BGW.ContinuumTrees.ContourAdapters` passes from the
  limit of the contour function to that of the clock `d = 0`
  (`tendsto_map_paperContour_of_tendsto_map_contour`), by tightness. Here the limit is joint with
  that of the Łukasiewicz path, the delay is arbitrary, and the comparison is by a constant bound.
-/

public section

open ContinuousMap Filter ProbabilityTheory TauCeti TauCeti.PlaneTree unitInterval
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {b : Ω → C(I, ℝ)}

/-- **Joint limit of the Łukasiewicz path, the height function and the contour at speed `2 n`.** Let
`ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, let `b` be a Brownian
bridge with Vervaat transform `V b`, and let `d` be a fixed delay. For the tree conditioned to have
`n` vertices, the interpolated Łukasiewicz path divided by `σ √n`, the height function divided by
`√n`, and the contour run on `[0, 1]` at speed `2 n` after waiting `d` steps at the root, divided by
`√n`, converge jointly in distribution to `(V b, (2 / σ) V b, (2 / σ) V b)`.

The convergence is that of the integrals of bounded continuous functions, since the conditioned law
is zero for the sizes that have probability `0`. The hypothesis `0 < Var` includes that the variance
is finite, as the variance is `0` by convention otherwise. -/
theorem
    tendsto_integral_lukasiewiczPath_heightFunction_interpolate_contour_sizeConditionedLaw_vervaat
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (hb : IsBrownianBridge b P) (d : ℕ)
    (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n),
        (√n)⁻¹ • t.heightFunction,
        (√n)⁻¹ • interpolate (2 * n) fun k ↦ (t.contour.getD (k - d) 0 : ℝ))
          ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F (vervaat (b ω), (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω),
        (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • vervaat (b ω)) ∂P)) := by
  have := hb.isProbabilityMeasure
  have hW := tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge
    hcrit hvar hspan hb
  have hV : AEMeasurable (fun ω ↦ vervaat (b ω)) P :=
    measurable_vervaat.comp_aemeasurable hb.aemeasurable
  have hc : Tendsto (fun n : ℕ ↦ (√n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_integral_of_tendstoInProbability_dist
    (fun _ ↦ measurable_from_top.aemeasurable) (fun _ ↦ measurable_from_top.aemeasurable)
    (by fun_prop)
    (tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw hcrit hvar
      tendsto_id hW)
    ((tendstoInProbability_dist_smul_interpolate_contour_smul_contourFunction
      (T := fun _ t ↦ t) hc d).of_dist_le <| .of_forall fun n ↦ ?_) F
  filter_upwards [ae_size_eq_sizeConditionedLaw ν n] with t ht
  simp [Prod.dist_eq, ht]

/-- **Aldous's limit theorem for contours** (*The continuum random tree III*, Theorem 23). Let `ν`
be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`, and let `b` be a Brownian
bridge. Take the contour of the tree conditioned to have `n` vertices, with edges of length
`σ / √n`, and run it on `[0, 1]` at speed `2 n` after waiting `d` steps at the root. This path
converges in distribution to twice the Vervaat transform of `b`. Aldous's path is the case `d = 1`,
where the step `k` of the walk is at the time `(k + 1) / (2 n)`.

The convergence is that of the integrals of bounded continuous functions, since the conditioned law
is zero for the sizes that have probability `0`. The hypothesis `0 < Var` includes that the variance
is finite, as the variance is `0` by convention otherwise. -/
theorem tendsto_integral_smul_interpolate_contour_sizeConditionedLaw_vervaat
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (hb : IsBrownianBridge b P) (d : ℕ) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F ((√Var[fun k : ℕ ↦ (k : ℝ); ν] / √n) •
        interpolate (2 * n) fun k ↦ (t.contour.getD (k - d) 0 : ℝ)) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((2 : ℝ) • vervaat (b ω)) ∂P)) := by
  have hσ : √Var[fun k : ℕ ↦ (k : ℝ); ν] ≠ 0 := (Real.sqrt_pos.2 hvar).ne'
  have h :=
    tendsto_integral_lukasiewiczPath_heightFunction_interpolate_contour_sizeConditionedLaw_vervaat
      hcrit hvar hspan hb d
      (F.compContinuous ⟨fun p ↦ √Var[fun k : ℕ ↦ (k : ℝ); ν] • p.2.2, by fun_prop⟩)
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, smul_smul,
    mul_div_cancel₀ _ hσ, ← div_eq_mul_inv] using h

end MeasureTheory.Measure
