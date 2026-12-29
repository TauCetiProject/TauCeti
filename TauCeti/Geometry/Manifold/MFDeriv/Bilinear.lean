/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Convergence

/-!
# Bilinear pullback on open submanifolds

Pointwise bilinear pullback identities for ambient functions pass to a limiting map between
open submanifolds, using the manifold derivative for the limiting pullback.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

/-- At a point of an open submanifold, a bilinear pullback identity passes to the limit when
the coefficients, maps, and first derivatives converge and the limiting target coefficients are
continuous. The limiting map is between open submanifolds, so its pullback uses `mfderiv`. -/
theorem pullback_bilin_mfderiv_eq_of_tendsto {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {l : Filter ι} [l.NeBot]
    {U : Opens E} {V : Opens F} {x : U} {f : ι → E → F} {f₀ : U → V}
    {A : ι → E → E →L[𝕜] E →L[𝕜] G} {A₀ : E → E →L[𝕜] E →L[𝕜] G}
    {B : ι → F → F →L[𝕜] F →L[𝕜] G} {B₀ : F → F →L[𝕜] F →L[𝕜] G}
    (hA : ∀ v w, Tendsto (fun i ↦ A i x v w) l (𝓝 (A₀ x v w)))
    (hB : TendstoLocallyUniformlyOn B B₀ l V) (hBc : ContinuousOn B₀ V)
    (hf : Tendsto (fun i ↦ f i x) l (𝓝[V] (f₀ x : F)))
    (hD : ∀ v : E, Tendsto (fun i ↦ fderiv 𝕜 (f i) x v) l
      (𝓝 (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f₀ x v)))
    (hmetric : ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv 𝕜 (f i) x v) (fderiv 𝕜 (f i) x w) = A i x v w) (v w : E) :
    B₀ (f₀ x) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f₀ x v) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f₀ x w) =
      A₀ x v w := by
  obtain ⟨q, hq, hqderiv⟩ := Manifold.exists_fderiv_eq_mfderiv_of_opens (𝕜 := 𝕜) f₀ x
  have hqval : q x = (f₀ x : F) := (congrFun hq x).symm
  have hlim := pullback_bilin_eq_of_tendsto (U := {(x : E)}) (f₀ := q)
    (fun z hz ↦ mem_singleton_iff.mp hz ▸ hA) hB hBc
    (fun z hz ↦ by
      rw [mem_singleton_iff.mp hz, hqval]
      exact (f₀ x).property)
    (fun z hz ↦ by simpa only [mem_singleton_iff.mp hz, hqval] using hf)
    (fun z hz v ↦ by simpa only [mem_singleton_iff.mp hz, hqderiv] using hD v)
    (fun z hz ↦ mem_singleton_iff.mp hz ▸ hmetric)
  simpa only [hqval, hqderiv] using hlim _ (mem_singleton _) v w

end TauCeti
