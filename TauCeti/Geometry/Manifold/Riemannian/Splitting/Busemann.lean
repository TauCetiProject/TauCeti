/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lipschitz.Basic
public import TauCeti.Topology.MetricSpace.Busemann.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.SphereIncrement
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Topology.MetricSpace.Length.Proper

/-!
# Unit gradient of Busemann functions

In a proper geodesic space, a Busemann function increases by the radius at some point of
each sphere. On a Riemannian manifold, this makes the gradient have norm one at every
point of differentiability. The lower bound uses exact radial distances in normal
coordinates and the first-order expansion at the centre.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M]

/-- A Busemann function on a proper Riemannian manifold has unit gradient wherever
it is differentiable. -/
theorem norm_mgradient_busemann_eq_one [ProperSpace M]
    {γ : Ici (0 : ℝ) → M} (hγ : Isometry γ) {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) (busemann γ) x) :
    ‖mgradient I (busemann γ) x‖ = 1 := by
  apply le_antisymm
  · let : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    exact (lipschitzWith_busemann hγ).norm_mgradient_le x
  · apply one_le_norm_mgradient_of_frequently_exists_dist_eq hf
    let : IsLengthSpace M := isLengthSpace I
    let : IsGeodesicSpace M := isGeodesicSpace_of_properSpace
    have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 := self_mem_nhdsWithin
    exact (hp.mono fun r hr ↦ exists_dist_eq_and_busemann_eq_add hγ x hr).frequently

/-- At a point of differentiability of a Busemann function on a complete Riemannian
manifold, the gradient has inner product one with itself. -/
theorem _root_.Isometry.inner_mgradient_busemann_self_eq_one [CompleteSpace M]
    {γ : Ici (0 : ℝ) → M} (hγ : Isometry γ) {x : M}
    (hb : MDifferentiableAt I 𝓘(ℝ) (busemann γ) x) :
    inner ℝ (mgradient I (busemann γ) x) (mgradient I (busemann γ) x) = 1 := by
  let : ProperSpace M := properSpace_of_completeSpace I
  exact inner_self_eq_one_of_norm_eq_one
    (norm_mgradient_busemann_eq_one hγ hb)

end TauCeti.Manifold
