/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.CompactManifold

/-!
# The outer action of the mapping class group of the circle is an isomorphism

The circle is a compact connected manifold, so ambient isotopy classes and isotopy classes of its
homeomorphisms agree (`TauCeti.ambientMappingClassGroupEquivMappingClassGroupFull`), and the full
mapping class group of the circle has two elements, like `Mod^±(S¹)`
(`Circle.natCard_mappingClassGroupFull`). The outer action
`TauCeti.mappingClassOuterAction x : MappingClassGroupFull S¹ →* Out(π₁(S¹, x))` is onto the
two-element group `Out(π₁(S¹, x)) = Out(ℤ)` (`Circle.mappingClassOuterAction_surjective`), so it is
an isomorphism (`Circle.mappingClassOuterActionMulEquiv`), and so is its composite with
`Mod^±(S¹) → MappingClassGroupFull S¹` (`Circle.ambientMappingClassOuterActionMulEquiv`). In
particular a homeomorphism of the circle acts trivially on `π₁` up to inner automorphisms exactly
when it has degree `1` (`Circle.homeomorphOuterAction_eq_one_iff`).

## Main results

* `Circle.natCard_mappingClassGroupFull`: the full mapping class group of the circle has two
  elements.
* `Circle.mappingClassOuterActionMulEquiv`: `MappingClassGroupFull S¹ ≃* Out(π₁(S¹, x))`.
* `Circle.ambientMappingClassOuterActionMulEquiv`: `Mod^±(S¹) ≃* Out(π₁(S¹, x))`, sending the
  class of `f` to its outer action.
* `Circle.homeomorphOuterAction_eq_one_iff`: the outer action of a homeomorphism is trivial exactly
  when it has degree `1`.
-/

public section

noncomputable section

open TauCeti FundamentalGroup

namespace Circle

/-- **The full mapping class group of the circle has two elements**: isotopy classes of
homeomorphisms of the circle are its ambient mapping classes. -/
theorem natCard_mappingClassGroupFull : Nat.card (MappingClassGroupFull Circle) = 2 := by
  rw [← Nat.card_congr (ambientMappingClassGroupEquivMappingClassGroupFull Circle
    (EuclideanSpace ℝ (Fin 1))).toEquiv, natCard_ambientMappingClassGroup]

variable (x : Circle)

/-- **The outer action of the full mapping class group of the circle is bijective.** -/
theorem mappingClassOuterAction_bijective :
    Function.Bijective (mappingClassOuterAction x : MappingClassGroupFull Circle →* _) := by
  have : Finite (MappingClassGroupFull Circle) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_mappingClassGroupFull]; decide)
  exact (mappingClassOuterAction_surjective (x := x)).bijective_of_nat_card_le
    (by rw [natCard_mappingClassGroupFull, natCard_outerAut_fundamentalGroup])

/-- **`MappingClassGroupFull S¹ ≃* Out(π₁(S¹, x))`**, the outer action. -/
def mappingClassOuterActionMulEquiv :
    MappingClassGroupFull Circle ≃* OuterAut (FundamentalGroup Circle x) :=
  MulEquiv.ofBijective _ (mappingClassOuterAction_bijective x)

@[simp]
theorem mappingClassOuterActionMulEquiv_apply (a : MappingClassGroupFull Circle) :
    mappingClassOuterActionMulEquiv x a = mappingClassOuterAction x a :=
  (rfl)

/-- **`Ψ_x : Mod^±(S¹) ≃* Out(π₁(S¹, x))`**: the outer action of ambient mapping classes of the
circle, read through `Mod^±(S¹) → MappingClassGroupFull S¹`, is an isomorphism. -/
def ambientMappingClassOuterActionMulEquiv :
    AmbientMappingClassGroup Circle ≃* OuterAut (FundamentalGroup Circle x) :=
  (ambientMappingClassGroupEquivMappingClassGroupFull Circle (EuclideanSpace ℝ (Fin 1))).trans
    (mappingClassOuterActionMulEquiv x)

/-- `Ψ_x` sends the ambient mapping class of a homeomorphism to its outer action. -/
@[simp]
theorem ambientMappingClassOuterActionMulEquiv_mk (f : Circle ≃ₜ Circle) :
    ambientMappingClassOuterActionMulEquiv x (QuotientGroup.mk f) = homeomorphOuterAction x f := by
  let δ := PathConnectedSpace.somePath x (f x)
  rw [ambientMappingClassOuterActionMulEquiv, MulEquiv.trans_apply,
    ambientMappingClassGroupEquivMappingClassGroupFull_mk, mappingClassOuterActionMulEquiv_apply,
    f.mappingClassOuterAction_mk δ, f.homeomorphOuterAction_apply δ]

/-- **A homeomorphism of the circle has trivial outer action exactly when it has degree `1`**,
that is, exactly when it is ambient isotopic to the identity. -/
theorem homeomorphOuterAction_eq_one_iff (f : Circle ≃ₜ Circle) :
    homeomorphOuterAction x f = 1 ↔ (f : C(Circle, Circle)).circleDegree = 1 := by
  rw [← mem_ambientIsotopicToIdSubgroup_iff, ← ambientMappingClassOuterActionMulEquiv_mk,
    MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]

end Circle
