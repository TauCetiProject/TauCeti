/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Convex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Flat

/-!
# Convex normal sets of the flat connection on a normed space

The convex normal sets of the flat connection on a finite-dimensional real normed space `E`, the
connection which is the Fréchet derivative on differentiable vector fields, are the open convex
subsets of `E` in the usual sense.

## Main results

* `CovariantDerivative.mem_segmentDomain_iff_of_eq_fderiv`: `v` lies in the segment domain of `U` at
  `p` exactly when `U` contains the segment from `p` to `p + v`.
* `CovariantDerivative.isConvexNormal_iff_of_eq_fderiv`: **the convex normal sets of the flat
  connection are the open convex sets.**

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III,
  §8.
-/

public section

open Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}
  (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
    DifferentiableAt ℝ V x → cov V x v = fderiv ℝ V x v)
  {U : Set E}

include hcov

/-- For the flat connection, `v` lies in the segment domain of `U` at `p` exactly when `U` contains
the segment from `p` to `p + v`. -/
theorem mem_segmentDomain_iff_of_eq_fderiv (p v : E) :
    v ∈ cov.segmentDomain p U ↔ segment ℝ p (p + v) ⊆ U := by
  -- The tangent space of `E` at `p` is `E`, with the same scalar multiplication, so `hexp` also
  -- applies to the multiples `t • v` of tangent vectors in `mem_segmentDomain`.
  have hexp (t : ℝ) : cov.exp p (t • v : E) = p + t • v := exp_eq_add_of_eq_fderiv hcov p _
  rw [segment_eq_image', image_subset_iff]
  simp only [add_sub_cancel_left]
  refine cov.mem_segmentDomain.trans ⟨fun h t ht ↦ mem_preimage.2 <|
    mem_of_eq_of_mem (hexp t).symm (h.2 t ht), fun h ↦
    ⟨(expDomain_eq_univ_of_eq_fderiv hcov p).symm ▸ mem_univ _, fun t ht ↦
      mem_of_eq_of_mem (hexp t) (h ht)⟩⟩

/-- **The convex normal sets of the flat connection** on a normed space are the open convex sets. -/
theorem isConvexNormal_iff_of_eq_fderiv :
    cov.IsConvexNormal U ↔ IsOpen U ∧ Convex ℝ U := by
  have := contMDiffCovariantDerivative_of_eq_fderiv hcov 1
  constructor
  · refine fun hU ↦ ⟨hU.isOpen, convex_iff_segment_subset.2 fun x hx y hy ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (hU.image_exp_segmentDomain hx).symm ▸ hy
    rw [exp_eq_add_of_eq_fderiv hcov x w]
    exact (mem_segmentDomain_iff_of_eq_fderiv hcov x w).1 hw
  · rintro ⟨hUo, hU⟩
    refine cov.isConvexNormal_iff.2 fun p hp ↦ ?_
    have h0 : (0 : E) ∈ (p + ·) ⁻¹' U := by rwa [mem_preimage, add_zero]
    -- The tangent space of `E` at `p` is `E`, with the same topology and vector space structure, so
    -- the translate of `U` by `-p` is an open star-shaped set of tangent vectors, and `exp_p` is a
    -- map from `E` to `E`.
    refine ⟨((p + ·) ⁻¹' U : Set E), (isNormalDomain_univ_of_eq_fderiv hcov p).mono
      (subset_univ _) (hUo.preimage (continuous_const_add p)) h0
      ((hU.translate_preimage_right p).starConvex h0), ?_⟩
    have hexp : cov.exp p = (p + · : E → E) := funext (exp_eq_add_of_eq_fderiv hcov p)
    rw [hexp]
    exact image_preimage_eq U (add_left_surjective p)

end CovariantDerivative

end
