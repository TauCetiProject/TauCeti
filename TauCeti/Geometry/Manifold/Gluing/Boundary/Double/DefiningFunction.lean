/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.DefiningFunction
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double.Basic

/-!
# The defining function on the double

Let `M` be a Hausdorff second-countable smooth manifold with compact boundary and `c` a smooth
collar of `M`. The double `D(M)` is the boundary pushout `M ∪_{id} M`, so it carries seam defining
functions (`TauCeti.BoundaryPushout.IsSeamDefiningFunction`): smooth functions with regular value
`0`, positive on the interior of the first copy of `M`, zero on the seam `∂M` and negative on the
interior of the second copy. For every `r < 1` one of them takes the value `t` at the point
`c (q, t)` of the first copy and `-t` at the point `c (q, t)` of the second copy, for `t ≤ r`.

## Main results

* `TauCeti.SmoothCollar.exists_isSeamDefiningFunction_double`: the defining function on the double.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.8 and Exercise 3.1.9.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

universe u

namespace SmoothCollar

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace ((𝓡∂ (n + 1)).boundary M)] (c : SmoothCollar n ∞ M)

/-- **The defining function on the double.** Let `M` be a Hausdorff second-countable smooth
manifold with compact boundary, for instance a compact Hausdorff one, and `r < 1`. There is a seam
defining function on the double `D(M)`: a smooth function with regular value `0` which is positive
on the interior of the first copy of `M`, zero on the seam and negative on the interior of the
second copy. At the point `c (q, t)` of the collar, with `t ≤ r`, it takes the value `t` on the
first copy and `-t` on the second. -/
theorem exists_isSeamDefiningFunction_double {r : ℝ} (hr : r < 1) :
    ∃ ρ : BoundaryDouble n M → ℝ,
      BoundaryPushout.IsSeamDefiningFunction c c (Diffeomorph.refl (𝓡 n) _ ∞) ρ ∧
      ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 ≤ r →
        ρ (.inl (c p)) = (p.2 : EuclideanHalfSpace 1).val 0 ∧
          ρ (.inr (c p)) = -(p.2 : EuclideanHalfSpace 1).val 0 := by
  obtain ⟨ρ, hρ, h⟩ := BoundaryPushout.exists_isSeamDefiningFunction_of_compactSpace c c
    (Diffeomorph.refl (𝓡 n) _ ∞) hr
  refine ⟨ρ, hρ, fun ⟨q, t⟩ ht ↦ ?_⟩
  have h0 : 0 ≤ (t : EuclideanHalfSpace 1).val 0 := (t : EuclideanHalfSpace 1).property
  rw [BoundaryDouble.inl_eq_pushout_inl, BoundaryDouble.inr_eq_pushout_inr]
  constructor
  · have hq := h (q, BoundaryPushout.depthOfNormal t) (by simpa [abs_of_nonneg h0] using ht)
    rw [BoundaryPushout.coe_depthOfNormal] at hq
    exact (congrArg ρ (BoundaryPushout.inl_collar_eq c c _ (q, t))).trans hq
  · have hq := h (q, BoundaryPushout.negDepthOfNormal t) (by simpa [abs_of_nonneg h0] using ht)
    rwa [BoundaryPushout.seamCollar_eq_inr_depthNeg c c _ (p := (q, _)) (by simpa using h0),
      BoundaryPushout.depthNeg_negDepthOfNormal, BoundaryPushout.coe_negDepthOfNormal] at hq

end SmoothCollar

end TauCeti
