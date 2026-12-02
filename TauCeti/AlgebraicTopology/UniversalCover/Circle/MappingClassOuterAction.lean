/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# The outer action of the mapping class group of the circle is an isomorphism

The full mapping class group of the circle has two elements, like `Mod^±(S¹)`
(`Circle.natCard_mappingClassGroupFull`, `Circle.natCard_ambientMappingClassGroup`). The outer
action `TauCeti.mappingClassOuterAction x : MappingClassGroupFull S¹ →* Out(π₁(S¹, x))` is onto the
two-element group `Out(π₁(S¹, x)) = Out(ℤ)` (`Circle.mappingClassOuterAction_surjective`), so it is
an isomorphism (`Circle.mappingClassOuterActionMulEquiv`), and so is the outer action
`TauCeti.ambientMappingClassOuterAction x : Mod^±(S¹) →* Out(π₁(S¹, x))` of ambient mapping
classes (`Circle.ambientMappingClassOuterActionMulEquiv`). In particular a homeomorphism of the
circle acts trivially on `π₁` up to inner automorphisms exactly when it has degree `1`
(`Circle.homeomorphOuterAction_eq_one_iff`).

## Main results

* `Circle.mappingClassOuterActionMulEquiv`: `MappingClassGroupFull S¹ ≃* Out(π₁(S¹, x))`.
* `Circle.ambientMappingClassOuterActionMulEquiv`: `Mod^±(S¹) ≃* Out(π₁(S¹, x))`, the outer action
  of ambient mapping classes.
* `Circle.homeomorphOuterAction_eq_one_iff`: the outer action of a homeomorphism is trivial exactly
  when it has degree `1`.
-/

public section

noncomputable section

open TauCeti FundamentalGroup

namespace Circle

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

/-- **The outer action of ambient mapping classes of the circle is bijective.** -/
theorem ambientMappingClassOuterAction_bijective :
    Function.Bijective
      (ambientMappingClassOuterAction x : AmbientMappingClassGroup Circle →* _) := by
  have : Finite (AmbientMappingClassGroup Circle) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ambientMappingClassGroup]; decide)
  have hs : Function.Surjective
      (ambientMappingClassOuterAction x : AmbientMappingClassGroup Circle →* _) := by
    intro y
    obtain ⟨a, rfl⟩ := mappingClassOuterAction_surjective (x := x) y
    obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective a
    exact ⟨QuotientGroup.mk f, by
      rw [ambientMappingClassOuterAction_mk, mappingClassOuterAction_mk_eq_homeomorphOuterAction]⟩
  exact hs.bijective_of_nat_card_le
    (by rw [natCard_ambientMappingClassGroup, natCard_outerAut_fundamentalGroup])

/-- **`Ψ_x : Mod^±(S¹) ≃* Out(π₁(S¹, x))`**, the outer action of ambient mapping classes. -/
def ambientMappingClassOuterActionMulEquiv :
    AmbientMappingClassGroup Circle ≃* OuterAut (FundamentalGroup Circle x) :=
  MulEquiv.ofBijective _ (ambientMappingClassOuterAction_bijective x)

@[simp]
theorem ambientMappingClassOuterActionMulEquiv_apply (a : AmbientMappingClassGroup Circle) :
    ambientMappingClassOuterActionMulEquiv x a = ambientMappingClassOuterAction x a :=
  (rfl)

/-- **A homeomorphism of the circle has trivial outer action exactly when it has degree `1`**,
that is, exactly when it is ambient isotopic to the identity. -/
theorem homeomorphOuterAction_eq_one_iff (f : Circle ≃ₜ Circle) :
    homeomorphOuterAction x f = 1 ↔ (f : C(Circle, Circle)).circleDegree = 1 := by
  rw [← mem_ambientIsotopicToIdSubgroup_iff, ← ambientMappingClassOuterAction_mk,
    map_eq_one_iff _ (ambientMappingClassOuterAction_bijective x).1,
    QuotientGroup.eq_one_iff]

end Circle
