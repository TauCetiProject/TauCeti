/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.Normalization
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

/-!
# Stationary normalized Ricci flow on the round two-sphere

On the round two-sphere of radius `r`, the Ricci tensor is `1 / r²` times the metric and
the scalar curvature is constantly `2 / r²`. The mean scalar curvature has the same
value, so its contribution to the normalized equation cancels minus twice the Ricci tensor.

## References

* P. Topping, *Lectures on the Ricci Flow*, §1.2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-- The round two-sphere of any positive radius is stationary under the volume-normalized
Ricci equation on every time set, in particular on every nonempty open interval. -/
theorem isVolumeNormalizedRicciFlowOn_const_sphereRoundMetricOfRadius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 2 + 1)] {r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    let _ : CompactSpace (sphere (0 : E) 1) :=
      letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 2
      letI : ProperSpace E := FiniteDimensional.proper ℝ E
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    IsVolumeNormalizedRicciFlowOn (fun _ ↦ sphereRoundMetricOfRadius (E := E) (n := 2) r hr)
      s := by
  intro _
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2 + 1)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let g := sphereRoundMetricOfRadius (E := E) (n := 2) r hr
  have hmean : averageScalarCurvature g = 2 / r ^ 2 := by
    apply averageScalarCurvature_eq_const
    intro x
    norm_num only [g, scalarCurvature_sphereRoundMetricOfRadius, Nat.cast_ofNat]
  refine ⟨isSmoothMetricFamilyOn_const g s, ?_⟩
  intro t _ x u v
  have hRic : g.ricciTensor x u v = (1 / r ^ 2) * g.inner x u v := by
    have h := ricciTensor_sphereRoundMetricOfRadius hr x u v
    norm_num only [Nat.cast_ofNat] at h
    simpa only [g, ContMDiffRiemannianMetric.ricciTensor_def] using h
  have hcancel :
    (-2 * g.ricciTensor x u v +
      (2 / (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) *
        averageScalarCurvature g * g.inner x u v) = 0 := by
    rw [hRic, hmean, finrank_euclideanSpace_fin]
    ring
  simpa only [g, hcancel] using (hasDerivAt_const t (g.inner x u v)).hasDerivWithinAt

end TauCeti
