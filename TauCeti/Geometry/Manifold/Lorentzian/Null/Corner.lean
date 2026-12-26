/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.Submersion
public import TauCeti.Geometry.Manifold.Lorentzian.Null.DoubleFoliation

/-!
# Null foliations at the corners of a manifold

On a manifold without boundary the level sets of an optical function `u`, and the common level sets
of the two functions `u`, `w` of a double null foliation, are hypersurfaces, respectively surfaces
of codimension two, because the differentials are surjective. On a manifold with corners, modelled
on the quadrant `[0, ∞)ⁿ`, a level set can degenerate at the boundary: for `-dx² + dy²` on `[0, ∞)²`
the function `x + y` is optical, and its zero set is the corner.

Joyce's condition for a submersion of manifolds with corners excludes this. At a point `p` of depth
`d` it asks that the differential `du_p`, respectively `d(u, w)_p`, be surjective on the tangent
space of the depth-`d` stratum, that is, that `p` be a regular point of the restriction of `u`,
respectively `(u, w)`, to the stratum. By
`ContMDiffOn.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum` there is then a
chart at `p` in which the function is affine and its fibre through `p` is, near `p`, the
intersection of the quadrant with an affine subspace transverse to the faces through `p`. This file
records the consequence that the function is a submersion at `p` in the sense of Mathlib.

At a point of depth `0` the stratum is the interior and the condition holds for every optical
function and every double null foliation.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsOpticalFunctionOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum`:
  an optical function whose restriction to the stratum is regular is a submersion.
* `IsDoubleNullFoliationOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum`:
  the same for the pair of functions of a double null foliation.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258, Definition 3.2(iv) (submersions of manifolds with corners).
  [arXiv:0910.3518](https://arxiv.org/abs/0910.3518)
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (𝓡c n) ∞ M] {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := 𝓡c n) (M := M) k}
  {u w : M → ℝ} {U : Set M} {p : (𝓡c n).depthStratum M d}

/-- **Null foliations at corners.** An optical function on a manifold with corners is a `C¹`
submersion at each point `p` of its domain that is a regular point of its restriction to the depth
stratum through `p`. -/
theorem IsOpticalFunctionOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum
    (hu : g.IsOpticalFunctionOn u U) (hpU : p.val ∈ U)
    (hp : IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d))) 𝓘(ℝ)
      (u ∘ (Subtype.val : (𝓡c n).depthStratum M d → M)) p) :
    Manifold.IsSubmersionAtOfComplement (Fin (n - 1) → ℝ) (𝓡c n) 𝓘(ℝ) 1 u p := by
  have h := ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum (m := 1)
    hu.contMDiffOn hu.isOpen hpU one_ne_zero hp
  rw [finrank_self] at h
  exact h

/-- **Double null foliations at corners.** The pair of functions of a double null foliation of a
manifold with corners is a `C¹` submersion at each point `p` of its domain that is a regular point
of the restriction of the pair to the depth stratum through `p`. -/
theorem IsDoubleNullFoliationOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum
    (h : g.IsDoubleNullFoliationOn u w U) (hpU : p.val ∈ U)
    (hp : IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d))) 𝓘(ℝ, ℝ × ℝ)
      ((fun z ↦ (u z, w z)) ∘ (Subtype.val : (𝓡c n).depthStratum M d → M)) p) :
    Manifold.IsSubmersionAtOfComplement (Fin (n - 2) → ℝ) (𝓡c n) 𝓘(ℝ, ℝ × ℝ) 1
      (fun z ↦ (u z, w z)) p := by
  have h' := ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum (m := 1)
    (fun _ hx ↦ (h.contMDiffAt_pair hx).contMDiffWithinAt) h.left.isOpen hpU one_ne_zero hp
  rw [finrank_prod, finrank_self, one_add_one_eq_two] at h'
  exact h'

end TauCeti.Manifold.ContMDiffNondegenerateMetric
