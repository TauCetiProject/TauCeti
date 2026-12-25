/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
import TauCeti.Analysis.Complex.RiemannSurface.HyperbolicRigidity
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Normalization
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# The compatible hyperbolic metric on a compact Riemann surface

Conformal normalization preserves compatibility with the complex structure.
Rigidity applied to the identity biholomorphism identifies any two compatible hyperbolic metrics.

## Main declaration

* `TauCeti.RiemannSurface.existsUnique_hyperbolicMetric_compatible` gives the unique
  hyperbolic metric compatible with the complex structure on a compact connected Hausdorff
  Riemann surface of negative Euler characteristic.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 2, §§2.1–2.4.
* In shuxuezhuyi's Lean Low-Dimensional Topology, the corresponding results for its surface
  types are
  [existence of atlas-compatible metrics](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/AtlasMetricExistence.lean#L104-L108),
  [existence of a conformal hyperbolic metric](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalHyperbolicMetricConformalExistence.lean#L30-L40), and
  [uniqueness for atlas metrics](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/AtlasMetricGaussianRigidity.lean#L90-L113).
  These sources are distributed under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

local instance : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
  IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero
    (inferInstance : IsManifold 𝓘(ℂ) 1 X)

/-- A compact connected Hausdorff Riemann surface of negative Euler characteristic has a unique
hyperbolic metric for which multiplication by `i` preserves each tangent inner product. -/
theorem existsUnique_hyperbolicMetric_compatible [T2Space X] [CompactSpace X]
    [PreconnectedSpace X]
    (hχ : haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) X; eulerChar X < 0) :
    ∃! G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X), ∀ x (v w : ℂ),
      G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w := by
  let _ : IsManifold 𝓘(ℂ) ∞ X :=
    IsManifold.of_ne_zero ∞ one_ne_zero (inferInstance : IsManifold 𝓘(ℂ) 1 X)
  obtain ⟨g, hg⟩ :=
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ X).exists_contMDiffRiemannianMetric_compatible
      (n := ⊤)
  let G := g.hyperbolicRepresentative Complex.finrank_real_complex hχ
  have hG (x : X) (v w : ℂ) :
      G.metric.inner x (Complex.I • v) (Complex.I • w) = G.metric.inner x v w := by
    obtain ⟨c, hc, hc_pos, hRescale⟩ := ContMDiffRiemannianMetric.mem_conformalClass_iff.1
      (g.hyperbolicRepresentative_mem_conformalClass Complex.finrank_real_complex hχ)
    have hInner : g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w := by
      simpa only [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply]
        using hg x v w
    rw [show G.metric = g.rescale c hc hc_pos from hRescale,
      g.rescale_inner c hc hc_pos x (Complex.I • v) (Complex.I • w),
      g.rescale_inner c hc hc_pos x v w, hInner]
  refine ⟨G, hG, fun H hH ↦ ?_⟩
  let e := (Diffeomorph.refl 𝓘(ℂ) X ∞).toHyperbolicRiemannianIsometry G H hG hH
  have he : e.toDiffeomorph = WithMetric.diffeomorphWithMetric G.metric H.metric ∞ := by
    apply Diffeomorph.ext
    intro x
    simp only [RiemannianIsometry.coe_toDiffeomorph, e,
      Diffeomorph.toHyperbolicRiemannianIsometry_apply, Diffeomorph.coe_refl, id_eq,
      WithMetric.diffeomorphWithMetric_apply]
  have hInner := e.inner_mfderiv
  rw [← RiemannianIsometry.coe_toDiffeomorph e, he] at hInner
  apply HyperbolicMetric.ext
  ext x v w
  have h := hInner (WithMetric.toWithMetric G.metric x)
  rw [WithMetric.mfderiv_diffeomorphWithMetric, WithMetric.diffeomorphWithMetric_apply,
    WithMetric.ofWithMetric_toWithMetric] at h
  exact (WithMetric.inner_toWithMetric H.metric x v w).symm.trans
    ((h v w).trans (WithMetric.inner_toWithMetric G.metric x v w))

end TauCeti.RiemannSurface
