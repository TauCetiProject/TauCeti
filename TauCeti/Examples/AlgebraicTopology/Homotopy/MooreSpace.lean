/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.SelfMapDegree

/-!
# Checks of Serre's mod-two vanishing theorem on the Moore space `M(ℤ/3, 2)`

Serre's mod-two vanishing theorem
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`) says that a
simply connected space with the mod-two homology of a point has uniquely two-divisible higher
homotopy groups. This file checks it on the Moore space

`M(ℤ/3, 2) = S² ∪₃ D³`,

the sphere `S²` with a `3`-cell attached along the map `TauCeti.sphereMapOfDegree 1 3 : S² → S²` of
degree `3` (`TauCeti.Examples.MooreSpace.mooreSpace`). The degree hypothesis of the cellular
computations for `TauCeti.sphereMappingCone` holds for this map with every coefficient ring
(`TauCeti.reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree`), so they apply.

* `M(ℤ/3, 2)` is simply connected
  (`TauCeti.Examples.MooreSpace.simplyConnectedSpace_mooreSpace`).
* Its integral homology is not that of a point: `H₂(M(ℤ/3, 2); ℤ) ≅ ℤ/3`
  (`TauCeti.Examples.MooreSpace.secondHomologyLinearEquiv`).
* Its mod-two homology is that of a point, since `3` is a unit of `ℤ/2`
  (`TauCeti.Examples.MooreSpace.isZero_singularHomology_zmod_two`).
* Its second homotopy group is `π₂(M(ℤ/3, 2)) ≅ ℤ/3`
  (`TauCeti.Examples.MooreSpace.homotopyGroupTwoAddEquiv`), which is uniquely two-divisible.
* As the theorem predicts, every higher homotopy group `π_{j+2}(M(ℤ/3, 2))` is uniquely
  two-divisible (`TauCeti.Examples.MooreSpace.isUniquelyTwoDivisible_homotopyGroup_mooreSpace`).

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter III, Theorem 1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 2.40 (Moore spaces) and Section 4.2 (the Hurewicz theorem).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Topology

namespace TauCeti.Examples.MooreSpace

/-- The Moore space `M(ℤ/3, 2) = S² ∪₃ D³`: the sphere `S²` with a `3`-cell attached along the map
`TauCeti.sphereMapOfDegree 1 3` of degree `3`. -/
abbrev mooreSpace :=
  sphereMappingCone (sphereMapOfDegree 1 3)

/-- `M(ℤ/3, 2)` is simply connected. -/
theorem simplyConnectedSpace_mooreSpace : SimplyConnectedSpace mooreSpace :=
  simplyConnectedSpace_sphereMappingCone (Fintype.card_fin _) _ one_ne_zero

/-- **`H₂(M(ℤ/3, 2); ℤ) ≅ ℤ/3`**, so the integral homology of `M(ℤ/3, 2)` is not that of a point. -/
def secondHomologyLinearEquiv :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of mooreSpace) ≃ₗ[ℤ] ZMod 3 :=
  sphereMappingConeSingularHomologyIntLinearEquiv (Fintype.card_fin _) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 1 _ 3)

/-- **`M(ℤ/3, 2)` has the mod-two homology of a point**: `Hₖ(M(ℤ/3, 2); ℤ/2) = 0` for `k ≠ 0`. -/
theorem isZero_singularHomology_zmod_two {k : ℕ} (hk : k ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of mooreSpace)) :=
  isZero_sphereMappingCone_singularHomology_of_isUnit (Fintype.card_fin _) (ZMod 2) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 1 _ 3) (by decide) hk

/-- **`π₂(M(ℤ/3, 2)) ≅ ℤ/3`**, at every base point. -/
def homotopyGroupTwoAddEquiv (x : mooreSpace) : Additive (π_ 2 mooreSpace x) ≃+ ZMod 3 :=
  sphereMappingConeHomotopyGroupAddEquiv (n := 0) (Fintype.card_fin _) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 1 _ 3) x

/-- **The higher homotopy groups of `M(ℤ/3, 2)` are uniquely two-divisible**, as the mod-two
vanishing theorem predicts. -/
theorem isUniquelyTwoDivisible_homotopyGroup_mooreSpace (x : mooreSpace) (j : ℕ) :
    IsUniquelyTwoDivisible (Additive (π_ (j + 2) mooreSpace x)) :=
  isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone (n := 0) (Fintype.card_fin _)
    (RingEquiv.refl (ZMod 2)) _ (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 1 _ 3) (by decide) x j

end TauCeti.Examples.MooreSpace
