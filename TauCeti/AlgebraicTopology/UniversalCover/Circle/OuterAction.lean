/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction

/-!
# The outer action of homeomorphisms of the circle on its fundamental group

Identify `π₁(S¹, x)` with `ℤ` by the degree (`Circle.fundamentalGroupMulEquiv`). Every
automorphism of `ℤ` is the identity or the negation
(`Circle.fundamentalGroupMulEquiv_apply_eq_or_eq_inv`), and the reflection `z ↦ z⁻¹`, complex
conjugation on the unit circle, acts on `π₁(S¹, x)` by negation along any path from `x` to its image
(`Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`). Since `π₁(S¹, x)` is commutative,
inner automorphisms are trivial, so the outer action
`TauCeti.homeomorphOuterAction x : (S¹ ≃ₜ S¹) →* Out(π₁(S¹, x))` sends the reflection to a
nontrivial class (`Circle.homeomorphOuterAction_inv_ne_one`), it is onto
(`Circle.homeomorphOuterAction_surjective`), and `Out(π₁(S¹, x))` has exactly two elements
(`Circle.natCard_outerAut_fundamentalGroup`). The outer action is trivial on homeomorphisms
ambient isotopic to the identity (`TauCeti.homeomorphOuterAction_finalHomeomorph`), so this is the
statement that `Ψ : Mod^±(S¹) → Out(π₁(S¹)) = Out(ℤ)` is onto `ℤ/2`.

## Main results

* `Circle.fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv`: the reflection acts by negation.
* `Circle.homeomorphOuterAction_inv_ne_one`: its outer class is nontrivial.
* `Circle.homeomorphOuterAction_surjective`: every outer automorphism of `π₁(S¹, x)` comes from a
  homeomorphism.
* `Circle.natCard_outerAut_fundamentalGroup`: `Out(π₁(S¹, x))` has two elements.
-/

public section

open TauCeti FundamentalGroup

namespace Circle

variable {x : Circle}

/-- Every element of the fundamental group is the class of a loop. -/
private theorem exists_fromPath_eq (y : FundamentalGroup Circle x) :
    ∃ γ : Path x x, fromPath (Path.Homotopic.Quotient.mk γ) = y := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (toPath y)
  exact ⟨γ, by rw [show Path.Homotopic.Quotient.mk γ = toPath y from hγ]⟩

/-- **The reflection acts on `π₁(S¹)` by negation.** For any path `δ` from `x` to `x⁻¹`, the
automorphism of `π₁(S¹, x)` induced by `z ↦ z⁻¹` and transport back along `δ` inverts the degree. -/
theorem fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv
    (δ : Path x (Homeomorph.inv Circle x)) (y : FundamentalGroup Circle x) :
    fundamentalGroupMulEquiv x ((Homeomorph.inv Circle).homeomorphMulAutOfPath δ y) =
      (fundamentalGroupMulEquiv x y)⁻¹ := by
  obtain ⟨γ, rfl⟩ := exists_fromPath_eq y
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
  let ψ : Multiplicative ℤ ≃* Multiplicative ℤ := (e.symm.trans φ).trans e
  have hψ (n : ℤ) : ψ (Multiplicative.ofAdd n) =
      Multiplicative.ofAdd (n * Multiplicative.toAdd (ψ (Multiplicative.ofAdd 1))) := by
    have h : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [h, map_zpow]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ψ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd k := ⟨_, rfl⟩
    rw [hk, ← ofAdd_zsmul, smul_eq_mul, toAdd_ofAdd, mul_comm]
  obtain ⟨m, hm⟩ := ψ.surjective (Multiplicative.ofAdd 1)
  have hunit : m.toAdd * (ψ (Multiplicative.ofAdd 1)).toAdd = 1 := by
    have := hψ m.toAdd
    rw [ofAdd_toAdd, hm] at this
    exact (Multiplicative.ofAdd.injective this).symm
  have hφ (y) : e (φ y) = ψ (e y) := by simp [ψ]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hunit with ⟨-, h1⟩ | ⟨-, h1⟩
  · refine Or.inl fun y ↦ e.injective ?_
    rw [hφ, ← ofAdd_toAdd (e y), hψ, h1, mul_one]
  · refine Or.inr fun y ↦ ?_
    rw [hφ, ← ofAdd_toAdd (e y), hψ, h1, mul_neg_one, ofAdd_neg]

/-- In the commutative group `π₁(S¹, x)` inner automorphisms are trivial. -/
private theorem conj_apply_eq (g y : FundamentalGroup Circle x) : MulAut.conj g y = y :=
  (fundamentalGroupMulEquiv x).injective (by simp [mul_inv_cancel_comm])

/-- **The reflection has nontrivial outer action on `π₁(S¹)`.** -/
theorem homeomorphOuterAction_inv_ne_one :
    homeomorphOuterAction x (Homeomorph.inv Circle) ≠ 1 := by
  let δ := PathConnectedSpace.somePath x (Homeomorph.inv Circle x)
  rw [Homeomorph.homeomorphOuterAction_apply _ δ, Ne, QuotientGroup.mk'_apply,
    OuterAut.mk_eq_one_iff]
  rintro ⟨g, hg⟩
  let y := (fundamentalGroupMulEquiv x).symm (Multiplicative.ofAdd 1)
  have h := fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv δ y
  rw [← hg, conj_apply_eq, MulEquiv.apply_symm_apply] at h
  exact absurd (Multiplicative.ofAdd.injective (h.trans (ofAdd_neg 1).symm)) (by decide)

/-- **Every outer automorphism of `π₁(S¹)` comes from a homeomorphism**: from the identity or
from the reflection. -/
theorem homeomorphOuterAction_surjective :
    Function.Surjective (homeomorphOuterAction x : (Circle ≃ₜ Circle) →* _) := by
  intro q
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
  rcases fundamentalGroupMulEquiv_apply_eq_or_eq_inv φ with h | h
  · refine ⟨1, ?_⟩
    rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
    exact ⟨1, by ext y; simp [h y]⟩
  · let δ := PathConnectedSpace.somePath x (Homeomorph.inv Circle x)
    refine ⟨Homeomorph.inv Circle, ?_⟩
    have hφ : (Homeomorph.inv Circle).homeomorphMulAutOfPath δ = φ := MulEquiv.ext fun y ↦
      (fundamentalGroupMulEquiv x).injective
        ((fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv δ y).trans (h y).symm)
    rw [Homeomorph.homeomorphOuterAction_apply _ δ, hφ]
    rfl

/-- **`Out(π₁(S¹)) = Out(ℤ)` has two elements**, the classes of the identity and of the
reflection. -/
theorem natCard_outerAut_fundamentalGroup :
    Nat.card (OuterAut (FundamentalGroup Circle x)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨1, homeomorphOuterAction x (Homeomorph.inv Circle),
    homeomorphOuterAction_inv_ne_one.symm, Set.eq_univ_of_forall fun q ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
  rcases fundamentalGroupMulEquiv_apply_eq_or_eq_inv φ with h | h
  · refine Or.inl ((QuotientGroup.eq_one_iff _).2 ⟨1, ?_⟩)
    ext y
    simp [h y]
  · refine Or.inr ?_
    let δ := PathConnectedSpace.somePath x (Homeomorph.inv Circle x)
    have hφ : (Homeomorph.inv Circle).homeomorphMulAutOfPath δ = φ := MulEquiv.ext fun y ↦
      (fundamentalGroupMulEquiv x).injective
        ((fundamentalGroupMulEquiv_homeomorphMulAutOfPath_inv δ y).trans (h y).symm)
    rw [Set.mem_singleton_iff, Homeomorph.homeomorphOuterAction_apply _ δ, hφ]
    rfl

end Circle
