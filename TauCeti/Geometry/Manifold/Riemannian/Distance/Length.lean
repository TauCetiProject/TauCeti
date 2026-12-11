/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Real Riemannian distance and length

The real intrinsic distance between the endpoints of a continuously differentiable curve is
bounded by its real length.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The real intrinsic distance between the endpoints of a `C¹` curve is at most
its real length on an ordered closed interval. -/
theorem toReal_riemannianEDist_le_toReal_pathELength [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hγ : CMDiff[Icc a b] 1 γ) (hab : a ≤ b) :
    (riemannianEDist I (γ a) (γ b)).toReal ≤ (pathELength I γ a b).toReal := by
  have hle := riemannianEDist_le_pathELength hγ rfl rfl hab
  refine ENNReal.toReal_mono ?_ hle
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
  exact ENNReal.ofReal_ne_top

end TauCeti.Manifold
