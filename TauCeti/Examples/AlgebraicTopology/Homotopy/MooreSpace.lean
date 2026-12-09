/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.MooreSpace
public import TauCeti.AlgebraicTopology.Sphere.SelfMapDegree

/-!
# Checks on the Moore spaces `M(ℤ/3, 2)`, `M(ℤ/3, 3)` and `M(ℤ/2, 3)`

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

These Moore spaces also separate the hypotheses on the homotopy groups of `Q` in the theorems of
Barraud–Damian–Humilière–Oancea on closed characteristics in `T*Q`.

* **Theorem 5.10 is wider than Theorem A.** For `d = 2`, the homotopy groups of
  `M(ℤ/3, 3) = S³ ∪₃ D⁴` detect `d` (`TauCeti.HomotopyGroupsDetectDegree`): its first nontrivial
  homotopy group is `π₃ ≅ ℤ/3`, whose generator `a` has `a² ≠ 1`
  (`TauCeti.Examples.MooreSpace.homotopyGroupsDetectDegree_mooreSpaceThreeThree_two`). Neither
  case of Theorem A applies: `d ≠ ±1`, and every homotopy group of `M(ℤ/3, 3)` is a torsion group
  (`TauCeti.Examples.MooreSpace.isMulTorsion_homotopyGroup_mooreSpaceThreeThree`).
* **The alternatives of Theorem 5.10 can fail for `d = 2`.** The homotopy groups of
  `M(ℤ/2, 3) = S³ ∪₂ D⁴` do not detect `2`
  (`TauCeti.Examples.MooreSpace.not_homotopyGroupsDetectDegree_mooreSpaceTwoThree_two`): `π₂` is
  trivial, `π₃ ≅ ℤ/2` satisfies `a² = 1`, and every higher homotopy group is annihilated by a
  power of `2`. Both facts are instances of
  `TauCeti.homotopyGroupsDetectDegree_sphereMappingCone_iff`.
* **Theorem 5.15 is wider than Theorem C.** `π₂(M(ℤ/3, 2)) ≅ ℤ/3` is nontrivial
  (`TauCeti.Examples.MooreSpace.nontrivial_homotopyGroup_two_mooreSpace`), so the homotopy-group
  hypothesis of Theorem 5.15 holds for `M(ℤ/3, 2)`, and the mod-two kernel of the constant loops
  is nonzero
  (`TauCeti.exists_ne_zero_singularHomology_zmod_two_basedConstContractibleMoorePaths`). But
  squaring is onto every higher homotopy group of `M(ℤ/3, 2)`
  (`TauCeti.Examples.MooreSpace.surjective_sq_homotopyGroup_mooreSpace`), so the hypothesis of
  Theorem C, that `π_ℓ ⊗ ℤ/2 ≠ 0` for some `ℓ ≥ 2`, fails.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter III, Theorem 1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 2.40 (Moore spaces) and Section 4.2 (the Hurewicz theorem).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorems 5.10 and 5.15, with their
  consequences Theorems A and C.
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

/-! ### The hypotheses of Theorems 5.10 and 5.15 -/

/-- **`π₂(M(ℤ/3, 2)) ≅ ℤ/3` is nontrivial**, so `M(ℤ/3, 2)` satisfies the homotopy-group
hypothesis `π₂ ≠ 0` of Theorem 5.15 of Barraud–Damian–Humilière–Oancea. -/
theorem nontrivial_homotopyGroup_two_mooreSpace (x : mooreSpace) :
    Nontrivial (π_ 2 mooreSpace x) :=
  have : Fact (1 < 3) := ⟨by decide⟩
  (Additive.ofMul.trans (homotopyGroupTwoAddEquiv x).toEquiv).nontrivial

/-- **Squaring is onto every higher homotopy group of `M(ℤ/3, 2)`**, since these groups are
uniquely two-divisible. So `π_ℓ(M(ℤ/3, 2)) ⊗ ℤ/2 = 0` for every `ℓ ≥ 2`, and the hypothesis of
Theorem C of Barraud–Damian–Humilière–Oancea fails for `M(ℤ/3, 2)`. -/
theorem surjective_sq_homotopyGroup_mooreSpace (x : mooreSpace) (j : ℕ) :
    Function.Surjective fun a : π_ (j + 2) mooreSpace x ↦ a ^ 2 := by
  intro a
  obtain ⟨c, hc : (2 : ℤ) • c = Additive.ofMul a⟩ := ((isUniquelyTwoDivisible_iff _).1
    (isUniquelyTwoDivisible_homotopyGroup_mooreSpace x j)).2 (Additive.ofMul a)
  refine ⟨c.toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← hc, two_nsmul, two_zsmul]

/-- The Moore space `M(ℤ/3, 3) = S³ ∪₃ D⁴`: the sphere `S³` with a `4`-cell attached along the map
`TauCeti.sphereMapOfDegree 2 3` of degree `3`. -/
abbrev mooreSpaceThreeThree :=
  sphereMappingCone (sphereMapOfDegree 2 3)

/-- The Moore space `M(ℤ/2, 3) = S³ ∪₂ D⁴`: the sphere `S³` with a `4`-cell attached along the map
`TauCeti.sphereMapOfDegree 2 2` of degree `2`. -/
abbrev mooreSpaceTwoThree :=
  sphereMappingCone (sphereMapOfDegree 2 2)

/-- **The homotopy groups of `M(ℤ/3, 3)` detect `2`**: `π₂` is trivial and the generator `a` of
`π₃ ≅ ℤ/3` has `a² ≠ 1`, since `3 ∤ 2`. -/
theorem homotopyGroupsDetectDegree_mooreSpaceThreeThree_two (x : mooreSpaceThreeThree) :
    HomotopyGroupsDetectDegree mooreSpaceThreeThree x 2 :=
  (homotopyGroupsDetectDegree_sphereMappingCone_iff (n := 0) (Fintype.card_fin _) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 2 _ 3) x).2
    (by decide)

/-- **Every homotopy group of `M(ℤ/3, 3)` is a torsion group**, so no homotopy group of
`M(ℤ/3, 3)` satisfies the second case of Theorem A of Barraud–Damian–Humilière–Oancea. -/
theorem isMulTorsion_homotopyGroup_mooreSpaceThreeThree (x : mooreSpaceThreeThree) (j : ℕ) :
    IsMulTorsion (π_ (j + 2) mooreSpaceThreeThree x) :=
  isMulTorsion_homotopyGroup_sphereMappingCone (n := 1) (Fintype.card_fin _) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 2 _ 3) (by decide) x j

/-- **The homotopy groups of `M(ℤ/2, 3)` do not detect `2`**: `π₂` is trivial, every element of
`π₃ ≅ ℤ/2` squares to `1`, and every higher homotopy group is annihilated by a power of `2`. -/
theorem not_homotopyGroupsDetectDegree_mooreSpaceTwoThree_two (x : mooreSpaceTwoThree) :
    ¬ HomotopyGroupsDetectDegree mooreSpaceTwoThree x 2 := fun h ↦
  (homotopyGroupsDetectDegree_sphereMappingCone_iff (n := 0) (Fintype.card_fin _) _
    (EuclideanSpace.basisFun _ ℝ)
    (reducedSingularHomologyTopCatSphereIso_inv_comp_map_sphereMapOfDegree 2 _ 2) x).1 h dvd_rfl

end TauCeti.Examples.MooreSpace
