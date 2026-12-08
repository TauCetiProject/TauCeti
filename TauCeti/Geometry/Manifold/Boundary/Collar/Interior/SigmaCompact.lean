/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction

/-!
# The interior inclusion of a sigma-compact smooth manifold

The inclusion of the interior of a Hausdorff sigma-compact smooth manifold with boundary
is a homotopy equivalence. The boundary may be noncompact.

## Main definitions

* `TauCeti.interiorHomotopyEquiv_of_sigmaCompact`: the interior inclusion as a homotopy
  equivalence.

## Main results

* `TauCeti.coe_interiorHomotopyEquiv_of_sigmaCompact`: its forward map is the inclusion.

## References

* J. Lee, *Introduction to Smooth Manifolds*, 2nd ed. (2013), Theorem 9.26.
-/

public noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The interior inclusion of a Hausdorff sigma-compact smooth manifold with boundary is a
homotopy equivalence, without compactness of the boundary. -/
def interiorHomotopyEquiv_of_sigmaCompact :
    ContinuousMap.HomotopyEquiv ((𝓡∂ (n + 1)).interior M) M := by
  let : SecondCountableTopology (EuclideanHalfSpace (n + 1)) :=
    inferInstanceAs (SecondCountableTopology
      {x : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ x 0})
  let : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) :=
    (show IsClosed {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x 0} from by
      rw [← closure_halfSpace 2 0 (0 : Fin (n + 1))]
      exact isClosed_closure).locallyCompactSpace
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (n + 1)) M
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  let c := Classical.choice (nonempty_smoothCollar (n := n) (M := M))
  have hf : IsClosed (range ((↑) : (𝓡∂ (n + 1)).boundary M → M)) := by
    rw [Subtype.range_coe]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  exact (Homeomorph.setCongr (by rw [Subtype.range_coe, ModelWithCorners.compl_boundary] :
    (𝓡∂ (n + 1)).interior M = (range ((↑) : (𝓡∂ (n + 1)).boundary M → M))ᶜ)).toHomotopyEquiv
    |>.trans (c.isCollar.complHomotopyEquivOfClosedRange hf)

/-- The homotopy equivalence between the interior and the whole manifold is the inclusion. -/
@[simp]
theorem coe_interiorHomotopyEquiv_of_sigmaCompact :
    ⇑(interiorHomotopyEquiv_of_sigmaCompact (n := n) (M := M)) = Subtype.val := by
  funext x
  simp only [interiorHomotopyEquiv_of_sigmaCompact, ContinuousMap.HomotopyEquiv.trans_apply,
    IsCollar.coe_complHomotopyEquivOfClosedRange]
  rfl

end TauCeti
