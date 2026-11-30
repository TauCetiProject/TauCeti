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
homotopy groups. This file checks it on the Moore space `M(ℤ/3, 2) = S² ∪_f D³`
(`TauCeti.Examples.MooreSpace.mooreSpace`), the mapping cone of a self-map `f` of `S²` of degree
`3` (`TauCeti.Examples.MooreSpace.degreeThreeMap`), which exists since every integer is the degree
of a self-map of the sphere (`TauCeti.exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul`).

* `M(ℤ/3, 2)` is simply connected.
* Its second homotopy group is `ℤ/3`, which is uniquely two-divisible; and so are all its higher
  homotopy groups, as the theorem predicts.
* It has the mod-two homology of a point, since the degree `3` of its attaching map is a unit in
  `ZMod 2`.
* It does not have the integral homology of a point: `H₂(M(ℤ/3, 2); ℤ) ≅ ℤ/3`. So the theorem
  applies to spaces whose integral homology is not trivial, as long as it is uniquely
  two-divisible.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter III, Theorem 1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 2.40 (Moore spaces).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology
open scoped Topology

namespace TauCeti.Examples.MooreSpace

/-- A self-map of the sphere `S²`, the unit sphere of `EuclideanSpace ℝ (Fin 3)`, of degree `3`
(`TauCeti.Examples.MooreSpace.degreeThreeMap_spec`). -/
def degreeThreeMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Classical.choose (exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul.{0, 1} 1 3)

/-- `degreeThreeMap` has degree `3`: with coefficients in any ring `k`, it sends the standard
generator of `H_red₂(S²; k)` to `3` times the generator determined by the standard basis. -/
theorem degreeThreeMap_spec (k : Type) [Ring k] :
    (reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) 2).inv ≫
        (reducedSingularHomologyFunctor (ModuleCat.of k k) 2).map
          (TopCat.ofHom (degreeThreeMap.comp ⟨ULift.down, continuous_uliftDown⟩)) =
      (3 : ℤ) • (reducedSingularHomologySphereIso (ModuleCat.of k k)
        (EuclideanSpace.basisFun (Fin 3) ℝ)).inv :=
  (Classical.choose_spec (exists_reducedSingularHomologyFunctor_map_sphere_eq_zsmul.{0, 1} 1 3)).2
    (ModuleCat.of k k)

/-- The Moore space `M(ℤ/3, 2) = S² ∪_f D³`, the mapping cone of the degree-`3` map
`degreeThreeMap`. -/
abbrev mooreSpace : Type := sphereMappingCone degreeThreeMap

/-- `M(ℤ/3, 2)` is simply connected. -/
example : SimplyConnectedSpace mooreSpace :=
  simplyConnectedSpace_sphereMappingCone (n := 1) (by simp) degreeThreeMap one_ne_zero

/-- The second homotopy group of `M(ℤ/3, 2)` is `ℤ/3`, at every base point. -/
example (x : mooreSpace) : Additive (π_ 2 mooreSpace x) ≃+ ZMod 3 :=
  sphereMappingConeHomotopyGroupAddEquiv (n := 0) (by simp) degreeThreeMap
    (EuclideanSpace.basisFun (Fin 3) ℝ) (degreeThreeMap_spec ℤ) x

/-- `M(ℤ/3, 2)` has the mod-two homology of a point: its homology with coefficients in `ZMod 2`
vanishes in every positive degree. -/
example (i : ℕ) (hi : i ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of mooreSpace)) :=
  isZero_sphereMappingCone_singularHomology_of_isUnit (n := 1) (by simp) (ZMod 2) degreeThreeMap
    (EuclideanSpace.basisFun (Fin 3) ℝ) (degreeThreeMap_spec (ZMod 2)) (by decide) hi

/-- Every higher homotopy group `π_{j+2}(M(ℤ/3, 2))` is uniquely two-divisible, as Serre's mod-two
vanishing theorem predicts. -/
example (x : mooreSpace) (j : ℕ) :
    IsUniquelyTwoDivisible (Additive (π_ (j + 2) mooreSpace x)) :=
  isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone (n := 0) (by simp)
    (RingEquiv.refl (ZMod 2)) degreeThreeMap (EuclideanSpace.basisFun (Fin 3) ℝ)
    (degreeThreeMap_spec (ZMod 2)) (by decide) x j

/-- `M(ℤ/3, 2)` does not have the integral homology of a point: `H₂(M(ℤ/3, 2); ℤ) ≅ ℤ/3`. -/
example :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of mooreSpace) ≃ₗ[ℤ] ZMod 3 :=
  sphereMappingConeSingularHomologyIntLinearEquiv (n := 1) (by simp) degreeThreeMap
    (EuclideanSpace.basisFun (Fin 3) ℝ) (degreeThreeMap_spec ℤ)

end TauCeti.Examples.MooreSpace
