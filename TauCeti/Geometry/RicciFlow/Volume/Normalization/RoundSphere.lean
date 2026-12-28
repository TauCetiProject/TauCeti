/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.Normalization
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic

/-!
# Stationary normalized Ricci flow on round spheres

The round `n`-sphere of radius `r` is Einstein with coefficient `(n - 1) / r²`.
Its constant metric family therefore satisfies the normalized equation.

## References

* P. Topping, *Lectures on the Ricci Flow*, §1.2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-- A round sphere of any dimension and positive radius is stationary under the volume-normalized
Ricci equation on every time set, in particular on every nonempty open interval. -/
theorem isVolumeNormalizedRicciFlowOn_const_sphereRoundMetricOfRadius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] {r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    let _ : CompactSpace (sphere (0 : E) 1) :=
      letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
      letI : ProperSpace E := FiniteDimensional.proper ℝ E
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    IsVolumeNormalizedRicciFlowOn (fun _ ↦ sphereRoundMetricOfRadius (E := E) (n := n) r hr)
      s := by
  intro _
  let g := sphereRoundMetricOfRadius (E := E) (n := n) r hr
  refine g.isVolumeNormalizedRicciFlowOn_const_of_ricciTensor_eq_mul_inner
    (c := ((n : ℝ) - 1) / r ^ 2) (fun x u v ↦ ?_) s
  simpa only [g, ContMDiffRiemannianMetric.ricciTensor_def] using
    ricciTensor_sphereRoundMetricOfRadius (n := n) hr x u v

end TauCeti
