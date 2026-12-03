/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.GroupTheory.Automorphism.InfiniteCyclic

/-!
# The outer action of homeomorphisms of the circle on its fundamental group

Identify `π₁(S¹, x)` with `ℤ` by the degree (`Circle.fundamentalGroupMulEquiv`). Every
automorphism of `π₁(S¹, x)` is therefore the identity or the inversion
(`MulAut.eq_one_or_apply_eq_inv_of_mulEquiv_int`), and the reflection `z ↦ z⁻¹`, complex
conjugation on the unit circle, acts on `π₁(S¹, x)` by negation along any path from `x` to its image
(`Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`). Since `π₁(S¹, x)` is commutative,
inner automorphisms are trivial (`TauCeti.OuterAut.mulEquivOfIsMulCommutative`), so the outer action
`TauCeti.homeomorphOuterAction x : (S¹ ≃ₜ S¹) →* Out(π₁(S¹, x))` sends the reflection to a
nontrivial class (`Circle.homeomorphOuterAction_inv_ne_one`), it is onto
(`Circle.homeomorphOuterAction_surjective`), and `Out(π₁(S¹, x))` has exactly two elements
(`Circle.natCard_outerAut_fundamentalGroup`). The outer action descends to the full mapping
class group as `TauCeti.mappingClassOuterAction x`, built with `MappingClassGroupFull.lift`, so
that map is onto the two-element group `Out(π₁(S¹, x))` as well
(`Circle.mappingClassOuterAction_surjective`).

## Main results

* `Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`: the reflection acts by negation.
* `Circle.homeomorphOuterAction_inv_ne_one`: its outer class is nontrivial.
* `Circle.outerAut_eq_one_or_eq_homeomorphOuterAction_inv`: every outer automorphism of
  `π₁(S¹, x)` is trivial or the class of the reflection.
* `Circle.homeomorphOuterAction_surjective`: every outer automorphism of `π₁(S¹, x)` comes from a
  homeomorphism.
* `Circle.mappingClassOuterAction_surjective`: the same holds for the outer action of the full
  mapping class group.
* `Circle.natCard_outerAut_fundamentalGroup`: `Out(π₁(S¹, x))` has two elements.
-/

public section

open TauCeti FundamentalGroup

namespace Circle

variable {x : Circle}

/-- **The reflection acts on `π₁(S¹)` by negation.** For any path `δ` from `x` to `x⁻¹`, the
automorphism of `π₁(S¹, x)` induced by `z ↦ z⁻¹` and transport back along `δ` inverts the degree. -/
@[simp]
theorem fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv
    (δ : Path x (Homeomorph.inv Circle x)) (y : FundamentalGroup Circle x) :
    fundamentalGroupMulEquiv x ((Homeomorph.inv Circle).homeomorphMulAutOfPath δ y) =
      (fundamentalGroupMulEquiv x y)⁻¹ := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, fromPath (Path.Homotopic.Quotient.mk γ) = y :=
    ⟨_, fromPath_mk_out y⟩
  rw [Homeomorph.homeomorphMulAutOfPath_fromPath, fundamentalGroupMulEquiv_fromPath,
    fundamentalGroupMulEquiv_fromPath, ← ofAdd_neg]
  have h := degree_symm_trans_trans (γ.map (Homeomorph.inv Circle).continuous) δ.symm
  rw [Path.symm_symm] at h
  rw [h]
  exact congrArg _ ((degree_congr _ γ.inv fun _ ↦ rfl).trans (degree_inv γ))

/-- **The reflection has nontrivial outer action on `π₁(S¹)`.** -/
theorem homeomorphOuterAction_inv_ne_one :
    homeomorphOuterAction x (Homeomorph.inv Circle) ≠ 1 := by
  let δ := PathConnectedSpace.somePath x (Homeomorph.inv Circle x)
  -- `π₁(S¹, x)` is commutative, so its outer automorphisms are its automorphisms.
  rw [Homeomorph.homeomorphOuterAction_apply _ δ, Ne,
    ← map_eq_one_iff _ OuterAut.mulEquivOfIsMulCommutative.injective,
    QuotientGroup.mk'_apply, OuterAut.mulEquivOfIsMulCommutative_mk]
  intro hδ
  have h := fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv δ
    ((fundamentalGroupMulEquiv x).symm (Multiplicative.ofAdd 1))
  rw [hδ, MulAut.one_apply, MulEquiv.apply_symm_apply] at h
  exact absurd (Multiplicative.ofAdd.injective (h.trans (ofAdd_neg 1).symm)) (by decide)

/-- **Every outer automorphism of `π₁(S¹)` is trivial or the class of the reflection.** -/
theorem outerAut_eq_one_or_eq_homeomorphOuterAction_inv
    (q : OuterAut (FundamentalGroup Circle x)) :
    q = 1 ∨ q = homeomorphOuterAction x (Homeomorph.inv Circle) := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
  let δ := PathConnectedSpace.somePath x (Homeomorph.inv Circle x)
  rw [Homeomorph.homeomorphOuterAction_apply _ δ, QuotientGroup.mk'_apply]
  rcases MulAut.eq_one_or_apply_eq_inv_of_mulEquiv_int (fundamentalGroupMulEquiv x) φ with h | h
  · exact Or.inl (by rw [h, QuotientGroup.mk_one])
  · exact Or.inr (congrArg _ (MulEquiv.ext fun y ↦ (fundamentalGroupMulEquiv x).injective <| by
      rw [h, map_inv, fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv]))

/-- **Every outer automorphism of `π₁(S¹)` comes from a homeomorphism**: from the identity or
from the reflection. -/
theorem homeomorphOuterAction_surjective :
    Function.Surjective (homeomorphOuterAction x : (Circle ≃ₜ Circle) →* _) := fun q ↦ by
  rcases outerAut_eq_one_or_eq_homeomorphOuterAction_inv q with rfl | rfl
  exacts [⟨1, map_one _⟩, ⟨_, rfl⟩]

/-- **Every outer automorphism of `π₁(S¹)` comes from a mapping class**: the outer action of the
full mapping class group of the circle is onto. -/
theorem mappingClassOuterAction_surjective :
    Function.Surjective (mappingClassOuterAction x : MappingClassGroupFull Circle →* _) := by
  intro q
  obtain ⟨f, rfl⟩ := homeomorphOuterAction_surjective q
  let δ := PathConnectedSpace.somePath x (f x)
  exact ⟨MappingClassGroupFull.mk Circle f, by
    rw [f.mappingClassOuterAction_mk δ, f.homeomorphOuterAction_apply δ]⟩

/-- **`Out(π₁(S¹)) = Out(ℤ)` has two elements**, the classes of the identity and of the
reflection. -/
theorem natCard_outerAut_fundamentalGroup :
    Nat.card (OuterAut (FundamentalGroup Circle x)) = 2 :=
  Nat.card_eq_two_iff.2 ⟨1, homeomorphOuterAction x (Homeomorph.inv Circle),
    homeomorphOuterAction_inv_ne_one.symm,
    Set.eq_univ_of_forall outerAut_eq_one_or_eq_homeomorphOuterAction_inv⟩

end Circle
