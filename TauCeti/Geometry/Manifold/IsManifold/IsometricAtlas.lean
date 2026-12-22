/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Analysis.Normed.Affine.Isometry.Smooth
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Analytic atlases with isometric inverse charts

A charted space modeled on a strictly convex real normed space has analytic transitions when
the inverse of each atlas chart preserves extended distance on its target. A covering family
of distance-preserving open parametrizations supplies such an atlas.

For the cone application, see [the transition distance identity][cone-transition-distance],
[the smooth transition theorem][cone-transition-smooth],
[the positive-cone charted space][cone-charted-space], and
[the positive-cone manifold theorem][cone-manifold].

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2 (Case 2).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)

[cone-transition-distance]: https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Harnack/Noncompact/AncientVolume/ScalarRatio/Cone/UnitLink/Transitions.lean#L35
[cone-transition-smooth]: https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Harnack/Noncompact/AncientVolume/ScalarRatio/Cone/UnitLink/Transitions.lean#L53
[cone-charted-space]: https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Harnack/Noncompact/AncientVolume/ScalarRatio/Cone/Positive/Manifold.lean#L112
[cone-manifold]: https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Harnack/Noncompact/AncientVolume/ScalarRatio/Cone/Positive/Manifold.lean#L119
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

/-- A charted space modeled on a strictly convex real normed space is a manifold of every order
if each inverse atlas chart preserves extended distance on the chart target. -/
theorem isManifold_of_edist_eq {X E : Type*}
    [PseudoEMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [ChartedSpace E X] {n : ℕ∞ω}
    (h : ∀ e ∈ atlas E X, ∀ x ∈ e.target, ∀ y ∈ e.target,
      edist (e.symm x) (e.symm y) = edist x y) :
    IsManifold 𝓘(ℝ, E) n X := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) n X ?_
  intro a b ha hb
  simpa only [mfld_simps, OpenPartialHomeomorph.symm_symm] using
    a.symm.contDiffOn_trans_symm_of_edist_eq b.symm (h a ha) (h b hb) (n := n)

/-- A covering family of extended-distance-preserving open parametrizations from a strictly
convex real normed space defines a manifold of every order. Each preferred chart is the
inverse of the selected parametrization at that point. -/
theorem isManifold_chartedSpaceOfOpenParametrizations {X E : Type*} {ι : Sort*}
    [PseudoEMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (F : ι → OpenPartialHomeomorph E X) (iAt : X → ι) (hcover : ∀ x, x ∈ (F (iAt x)).target)
    (hF : ∀ i, ∀ x ∈ (F i).source, ∀ y ∈ (F i).source, edist (F i x) (F i y) = edist x y)
    {n : ℕ∞ω} :
    letI := chartedSpaceOfOpenParametrizations F iAt hcover
    IsManifold 𝓘(ℝ, E) n X := by
  let := chartedSpaceOfOpenParametrizations F iAt hcover
  refine isManifold_of_edist_eq fun e he ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_atlas_chartedSpaceOfOpenParametrizations_iff F iAt hcover e).1 he
  simpa only [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_symm] using hF i

end TauCeti
