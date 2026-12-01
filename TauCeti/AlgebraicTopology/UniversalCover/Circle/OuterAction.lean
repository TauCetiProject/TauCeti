/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# The outer action of homeomorphisms of the circle on its fundamental group

Identify `π₁(S¹, x)` with `ℤ` by the degree (`Circle.fundamentalGroupMulEquiv`). Every
automorphism of `ℤ` is the identity or the negation
(`Circle.fundamentalGroupMulEquiv_apply_eq_or_eq_inv`), and the reflection `z ↦ z⁻¹`, complex
conjugation on the unit circle, acts on `π₁(S¹, x)` by negation along any path from `x` to its image
(`Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`). Since `π₁(S¹, x)` is commutative,
inner automorphisms are trivial (`TauCeti.OuterAut.mulEquivOfIsMulCommutative`), so the outer action
`TauCeti.homeomorphOuterAction x : (S¹ ≃ₜ S¹) →* Out(π₁(S¹, x))` sends the reflection to a
nontrivial class (`Circle.homeomorphOuterAction_inv_ne_one`), it is onto
(`Circle.homeomorphOuterAction_surjective`), and `Out(π₁(S¹, x))` has exactly two elements
(`Circle.natCard_outerAut_fundamentalGroup`). The outer action descends to the full mapping
class group as `TauCeti.mappingClassOuterAction x`, built with `MappingClassGroupFull.lift`, so
that map is onto the two-element group `Out(π₁(S¹, x))` as well.

## Main results

* `Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`: the reflection acts by negation.
* `Circle.homeomorphOuterAction_inv_ne_one`: its outer class is nontrivial.
* `Circle.outerAut_eq_one_or_eq_homeomorphOuterAction_inv`: every outer automorphism of
  `π₁(S¹, x)` is trivial or the class of the reflection.
* `Circle.homeomorphOuterAction_surjective`: every outer automorphism of `π₁(S¹, x)` comes from a
  homeomorphism.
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

/-- **Every automorphism of `π₁(S¹) ≅ ℤ` is the identity or the negation.** -/
theorem fundamentalGroupMulEquiv_apply_eq_or_eq_inv (φ : MulAut (FundamentalGroup Circle x)) :
    (∀ y, φ y = y) ∨ ∀ y, fundamentalGroupMulEquiv x (φ y) = (fundamentalGroupMulEquiv x y)⁻¹ := by
  set e := fundamentalGroupMulEquiv x
  -- Transport `φ` to an automorphism of the additive group `ℤ`.
  let ψ : ℤ ≃+ ℤ := AddEquiv.toMultiplicative.symm ((e.symm.trans φ).trans e)
  have hψ (y) : e (φ y) = Multiplicative.ofAdd (ψ (e y).toAdd) := by simp [ψ]
  rcases Int.addEquiv_eq_refl_or_neg ψ with h | h
  · exact Or.inl fun y ↦ e.injective (by simp [hψ, h])
  · exact Or.inr fun y ↦ by simp [hψ, h]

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
  rcases fundamentalGroupMulEquiv_apply_eq_or_eq_inv φ with h | h
  · exact Or.inl (by rw [show φ = 1 from MulEquiv.ext h, QuotientGroup.mk_one])
  · exact Or.inr (congrArg _ (MulEquiv.ext fun y ↦ (fundamentalGroupMulEquiv x).injective <| by
      rw [h, fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv]))

/-- **Every outer automorphism of `π₁(S¹)` comes from a homeomorphism**: from the identity or
from the reflection. -/
theorem homeomorphOuterAction_surjective :
    Function.Surjective (homeomorphOuterAction x : (Circle ≃ₜ Circle) →* _) := fun q ↦ by
  rcases outerAut_eq_one_or_eq_homeomorphOuterAction_inv q with rfl | rfl
  exacts [⟨1, map_one _⟩, ⟨_, rfl⟩]

/-- **`Out(π₁(S¹)) = Out(ℤ)` has two elements**, the classes of the identity and of the
reflection. -/
theorem natCard_outerAut_fundamentalGroup :
    Nat.card (OuterAut (FundamentalGroup Circle x)) = 2 :=
  Nat.card_eq_two_iff.2 ⟨1, homeomorphOuterAction x (Homeomorph.inv Circle),
    homeomorphOuterAction_inv_ne_one.symm,
    Set.eq_univ_of_forall outerAut_eq_one_or_eq_homeomorphOuterAction_inv⟩

end Circle
