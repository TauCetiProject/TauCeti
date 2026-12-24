/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction
public import TauCeti.LowDimTopology.Heegaard.HomologyAction.Exterior
public import TauCeti.LowDimTopology.Heegaard.Twisted.ConnectedSum.Iterate

/-!
# The exterior action on `HF̂(#ᵏ (S¹ × S²))`

For a weakly admissible Heegaard diagram whose twisted hat differential squares to zero, the
exterior algebra of the curve classes acts on the hat homology
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyExteriorAction`). For the diagram of
`#ᵏ (S¹ × S²)` obtained from the genus-one diagram of `S³`, the curves dual to the `k` new
`α`-circles are known to act by exterior multiplication on `HF̂(#ᵏ (S¹ × S²)) ≅ Λ^* 𝔽₂ᵏ`
(`TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction`). This file compares the two
actions. The hypotheses of the general theorem hold for this diagram by
`twistedHatDifferential_iterateSumCircleTimesSphere_lensSpace_comp_self_eq_zero` and
`TauCeti.HeegaardRegionSystem.weaklyAdmissible_iterateSumCircleTimesSphere_iff`.

The dual curves have classes `𝔽₂ᵏ → CurveClass`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualClass`), which are linearly
independent (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualClass_injective`), and the
general action restricts along this map to the action of `Λ^* 𝔽₂ᵏ` by the dual curves. Since the
latter is exterior multiplication, which is faithful, the general action is far from zero on this
diagram.

## Main results

* `hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass_lensSpace`, in the namespace
  `TauCeti.HeegaardRegionSystem`: the general exterior action restricts to that of the dual curves.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of `H₁`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §9 (`HF(#ᵏ (S¹ × S²))` as a module
  over `Λ^* H₁`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {k : ℕ}

variable (hW : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).WeaklyAdmissible)
  {r : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).ReferenceDomains}
  (hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) = 0)

/-- **The general exterior action restricts to that of the dual curves.** Along the dual classes
`𝔽₂ᵏ → CurveClass`, the action of the exterior algebra of the curve classes on `HF̂(#ᵏ (S¹ × S²))`
is the action of `Λ^* 𝔽₂ᵏ` through the dual curves. -/
theorem hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass_lensSpace
    (a : ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2)) :
    hW.hatHomologyExteriorAction hd
        (ExteriorAlgebra.map ((lensSpace 1 1 0).iterateSumCircleTimesSphereDualClass 0 k) a) =
      hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction k
        (hatDifferential_comp_self_eq_zero_of_twisted hd) a := by
  refine DFunLike.congr_fun
    (f := (hW.hatHomologyExteriorAction hd).comp (ExteriorAlgebra.map _)) ?_ a
  exact ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp)

end HeegaardRegionSystem

end TauCeti
