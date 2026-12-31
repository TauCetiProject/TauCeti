/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
import TauCeti.Analysis.Complex.Conformal.Linear
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.ClosedSurface
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# The compatible hyperbolic metric on a compact Riemann surface

The metrics compatible with the complex structure form a single conformal class.
Its unique hyperbolic representative is the compatible hyperbolic metric.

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

local instance instIsManifoldRealOfComplexForHyperbolicMetric : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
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
  have hgI (x : X) (v w : ℂ) :
      g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w := by
    simpa only [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply]
      using hg x v w
  obtain ⟨G, hG, hUnique⟩ :=
    g.existsUnique_hyperbolicMetric_mem_conformalClass_of_eulerChar_neg
      Complex.finrank_real_complex hχ
  refine ⟨G, ?_, fun H hH ↦ hUnique H ?_⟩
  · obtain ⟨c, hc, hc_pos, hRescale⟩ := g.mem_conformalClass_iff.1 hG
    intro x v w
    rw [hRescale, g.rescale_inner c hc hc_pos x (Complex.I • v) (Complex.I • w),
      g.rescale_inner c hc hc_pos x v w, hgI]
  · refine g.mem_conformalClass_iff.2
      ⟨g.relativeVolumeDensity H.metric, g.contMDiff_relativeVolumeDensity H.metric le_rfl le_rfl,
        g.relativeVolumeDensity_pos H.metric, ?_⟩
    apply g.eq_rescale_relativeVolumeDensity_of_finrank_eq_two H.metric Complex.finrank_real_complex
    intro x
    obtain ⟨a, ha, hScale⟩ :=
      ((ContinuousLinearMap.id ℝ ℂ).isConformalMap_iff_exists_pos_inner_scaling
        (g.inner x) (H.metric.inner x) (g.symm x) (H.metric.symm x) (hgI x) (hH x)
        (g.pos x (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))
        (H.metric.pos x (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0))).1 isConformalMap_id
    refine ⟨a, ha, ?_⟩
    ext v w
    simp only [smul_apply, smul_eq_mul]
    exact hScale v w

end TauCeti.RiemannSurface
