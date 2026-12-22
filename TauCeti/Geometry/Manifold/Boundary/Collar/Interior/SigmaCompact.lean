/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Metrizable
public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction

/-!
# The interior inclusion of a sigma-compact smooth manifold

The inclusion of the interior of a Hausdorff sigma-compact smooth manifold with boundary
is a homotopy equivalence. The boundary may be noncompact.

## Main definitions

* `TauCeti.interiorHomotopyEquivOfSigmaCompact`: the interior inclusion as a homotopy
  equivalence.

## Main results

* `TauCeti.coe_interiorHomotopyEquivOfSigmaCompact`: its forward map is the inclusion.

The compact-boundary case is `TauCeti.interiorHomotopyEquiv`, with its coercion equation
`TauCeti.coe_interiorHomotopyEquiv`, in
`TauCeti.Geometry.Manifold.Boundary.Collar.Interior.Basic`; the construction and the coercion
proof here are adapted from it, with the compactness of the boundary replaced by normality of
the ambient manifold and a closed boundary image.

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
def interiorHomotopyEquivOfSigmaCompact :
    ContinuousMap.HomotopyEquiv ((𝓡∂ (n + 1)).interior M) M := by
  -- normality of `M`, from Mathlib's metrizability of a sigma-compact Hausdorff manifold
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ (n + 1)) M
  let c := Classical.choice (nonempty_smoothCollar (n := n) (M := M))
  have hf : IsClosed (range ((↑) : (𝓡∂ (n + 1)).boundary M → M)) := by
    rw [Subtype.range_coe]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  exact (Homeomorph.setCongr (by rw [Subtype.range_coe, ModelWithCorners.compl_boundary] :
    (𝓡∂ (n + 1)).interior M = (range ((↑) : (𝓡∂ (n + 1)).boundary M → M))ᶜ)).toHomotopyEquiv
    |>.trans (c.isCollar.complHomotopyEquivOfClosedRange hf)

/-- The homotopy equivalence between the interior and the whole manifold is the inclusion. -/
@[simp]
theorem coe_interiorHomotopyEquivOfSigmaCompact :
    ⇑(interiorHomotopyEquivOfSigmaCompact (n := n) (M := M)) = Subtype.val := by
  funext x
  -- `trans` composes the forward maps; the collar equivalence's forward map is `Subtype.val`,
  -- and the forward map of `Homeomorph.setCongr` only retypes the subtype, so the remaining
  -- goal is the same point of `M` on both sides.
  simp only [interiorHomotopyEquivOfSigmaCompact, ContinuousMap.HomotopyEquiv.trans_apply,
    IsCollar.coe_complHomotopyEquivOfClosedRange]
  rfl

end TauCeti
