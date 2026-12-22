/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.IsometricChart
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.NormalizedMetric

/-!
# Isometric normalized Morse charts

The normalized chart `ψ` of a Morse chart `φ` at a critical point `x` of `f`
(`TauCeti.MorseChart.normalizedChart`) is the chart of `φ` followed by the normalized coordinates
`L = TauCeti.MorseChart.normalizedCoord`, valued in `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim M`.
In these coordinates

`f = f x - |v⁻|² + |v⁺|²`,

the first `λ` coordinates `v⁻` being those of negative weight, `λ` the Morse index. This file
specializes the Euclidean chart `TauCeti.MorseBottChart.euclideanChart φ L`, the inverse chart
read in the coordinates `L` on an open subset of `ℝⁿ`, to the normalized coordinates: in it `f` is
the quadratic model above (`TauCeti.MorseChart.eq_quadratic_euclideanChart_normalizedCoord`).

When the metric of `M` is Euclidean in the normalized coordinates
(`TauCeti.MorseChart.IsNormalizedEuclidean`), as for the standard metrics of Morse–Smale theory
near the critical points, this map is a local Riemannian isometry from its domain, with the
Euclidean metric of `ℝⁿ`, to `M`, and conversely
(`TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_normalizedCoord_iff`). In this chart
`f` is the diagonal quadratic model `f x + ∑ᵢ aᵢ vᵢ² / 2` with weights `aᵢ = ±2`, rather than the
weights `±1` of the Euclidean chart in the coordinates `TauCeti.MorseBottChart.euclideanCoord`, in
which the metric is twice the normalized one. These are the charts in which Witten's localization
compares the Witten Laplacian of such a metric with the harmonic oscillator of the model, whose
frequencies are then `±2`.

## Main results

* `TauCeti.MorseChart.eq_quadratic_euclideanChart_normalizedCoord`: `f` is the normalized
  quadratic model in the Euclidean chart in normalized coordinates.
* `TauCeti.MorseChart.isLocalRiemannianIsometry_euclideanChart_normalizedCoord_iff`: this chart is
  a local Riemannian isometry exactly when the metric is Euclidean in the normalized coordinates.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. **18** (2012), [arXiv:1205.0713](https://arxiv.org/abs/1205.0713),
  Definition 1.1 (metrics Euclidean in Morse coordinates near the critical points).
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

namespace MorseChart

variable (φ : MorseChart E f x)

/-- **The normalized quadratic model in the Euclidean chart in normalized coordinates**:
`f (ψ⁻¹ v) = f x - Σ_{i < λ} vᵢ² + Σ_{i ≥ λ} vᵢ²`, where `λ` is the Morse index. -/
theorem eq_quadratic_euclideanChart_normalizedCoord
    (v : φ.euclideanChartDomain φ.normalizedCoord) :
    f (φ.euclideanChart φ.normalizedCoord v) = f x +
      ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
        (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) i ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart (φ.euclideanChart_mem_source _ v), normalizedChart_apply,
    MorseBottChart.toChart_euclideanChart, ContinuousLinearEquiv.apply_symm_apply]

/-- **The Euclidean chart in normalized coordinates is a local Riemannian isometry exactly when
the metric is Euclidean in the normalized coordinates of the Morse chart.** -/
theorem isLocalRiemannianIsometry_euclideanChart_normalizedCoord_iff
    [RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)] :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
      (φ.euclideanChart φ.normalizedCoord) ↔ φ.IsNormalizedEuclidean :=
  (φ.isLocalRiemannianIsometry_euclideanChart_iff_forall_inner_eq _).trans
    φ.isNormalizedEuclidean_iff.symm

end MorseChart

end TauCeti
