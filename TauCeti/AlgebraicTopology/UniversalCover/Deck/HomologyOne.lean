/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.ULift
import TauCeti.Data.ZMod.Two

/-!
# First homology of the base of a simply connected regular cover

Let `p : E → B` be a regular covering map whose total space `E` is simply connected, and identify
its deck group with an abelian group `A` by `d : deck p ≃* Multiplicative A`. The fundamental
group of the base `B` is then `A` (`TauCeti.Deck.IsRegular.fundamentalGroupDeckEquiv`), so the
Hurewicz isomorphism identifies the integral first singular homology of the base `B` with `A`. The
singular class of a loop corresponds to the deck transformation realising its monodromy.

For a double cover, `A = ZMod 2`, the class of a loop switching the two sheets is `1`. The
resulting identification `H₁(B; ℤ) ≃ ZMod 2` is the input of `TopCat.doubleCoverTorsionClass`,
which computes the torsion subgroup of `H²(B; ℤ)`.

## Main declarations

* `TauCeti.Deck.IsRegular.fundamentalGroupEquivOfDeckEquiv`: `π₁(B, x) ≃* Multiplicative A`.
* `TauCeti.Deck.IsRegular.homologyOneLinearEquiv`: `H₁(B; ℤ) ≃ₗ[ℤ] A`, with
  `TauCeti.Deck.IsRegular.homologyOneLinearEquiv_loop` computing the class of a loop and
  `TauCeti.Deck.IsRegular.homologyOneLinearEquiv_loop_of_monodromy_ne` the double-cover case.
* `IsQuotientCoveringMap.homologyOneLinearEquiv`: the same comparison for a quotient by an acting
  group identified with `A`.

## References

J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapters 3, 15, 17 and 22,
printed pages 29, 117–118, 134 and 185.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology

universe u

variable {E B : TopCat.{u}} {p : E → B} {x : B} [SimplyConnectedSpace E]
  {A : Type*} [AddCommGroup A]

namespace TauCeti.Deck.IsRegular

/-- For a regular cover with simply connected total space whose deck group is identified with an
abelian group `A`, the fundamental group of the base is `A`. -/
def fundamentalGroupEquivOfDeckEquiv (hreg : IsRegular p) (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) (d : deck p ≃* Multiplicative A) :
    FundamentalGroup B x ≃* Multiplicative A :=
  (hreg.fundamentalGroupDeckEquiv hp e fun a b ↦ d.injective (by simp [mul_comm])).trans d

/-- The comparison sends a loop class to the image under `d` of the deck transformation of
`IsRegular.fundamentalGroupEquiv`. -/
@[simp]
theorem fundamentalGroupEquivOfDeckEquiv_apply (hreg : IsRegular p) (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) (d : deck p ≃* Multiplicative A) (γ : FundamentalGroup B x) :
    hreg.fundamentalGroupEquivOfDeckEquiv hp e d γ = d (hreg.fundamentalGroupEquiv hp e γ).unop :=
  by simp [fundamentalGroupEquivOfDeckEquiv]

/-- For a regular cover with simply connected total space whose deck group is identified with an
abelian group `A`, the integral first singular homology of the base is `A`. -/
def homologyOneLinearEquiv (hreg : IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (d : deck p ≃* Multiplicative A) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] A :=
  letI : PathConnectedSpace B := hreg.1.pathConnectedSpace hp.continuous
  let f := hreg.fundamentalGroupEquivOfDeckEquiv hp e d
  letI : CommGroup (FundamentalGroup B x) := f.toMonoidHom.commGroupOfInjective f.injective
  ((HurewiczOne.hurewiczHomologyUliftAddEquiv x).symm.trans
    ((Group.Abelianization.equivOfComm (H := FundamentalGroup B x)).symm.toAdditive.trans
      (MulEquiv.toAdditiveLeft f))).toIntLinearEquiv

/-- The homology comparison sends the singular class of a loop to its deck transformation. -/
theorem homologyOneLinearEquiv_loop (hreg : IsRegular p) (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) (d : deck p ≃* Multiplicative A) (γ : Path x x) :
    hreg.homologyOneLinearEquiv hp e d
      ((B.singularHomologyUliftAddEquiv.{u, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{u} ℤ) B
          (HurewiczOne.loopClass (ULift.{u} ℤ) γ))) =
      (hreg.fundamentalGroupEquivOfDeckEquiv hp e d
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  let : PathConnectedSpace B := hreg.1.pathConnectedSpace hp.continuous
  rw [← HurewiczOne.hurewiczHomologyUliftAddEquiv_ofMul_of_mk, homologyOneLinearEquiv,
    AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    AddEquiv.trans_apply]
  simp [Group.Abelianization.equivOfComm_symm_apply]

/-- For a double cover, the singular class of a loop switching the sheets is the generator. -/
theorem homologyOneLinearEquiv_loop_of_monodromy_ne (hreg : IsRegular p) (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) (d : deck p ≃* Multiplicative (ZMod 2)) (γ : Path x x)
    (hγ : hp.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)).toPath e ≠ e) :
    hreg.homologyOneLinearEquiv hp e d
      ((B.singularHomologyUliftAddEquiv.{u, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{u} ℤ) B
          (HurewiczOne.loopClass (ULift.{u} ℤ) γ))) = 1 := by
  rw [homologyOneLinearEquiv_loop]
  refine ZMod.ne_zero_iff_eq_one.mp fun h ↦ hγ ?_
  have hf : hreg.fundamentalGroupEquivOfDeckEquiv hp e d
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
    congrArg Multiplicative.ofAdd h
  rw [fundamentalGroupEquivOfDeckEquiv, MulEquiv.trans_apply, MulEquiv.map_eq_one_iff] at hf
  exact (hreg.fundamentalGroupDeckEquiv_eq_one_iff hp e _ _).mp hf

end TauCeti.Deck.IsRegular

namespace IsQuotientCoveringMap

open TauCeti

variable {G : Type*} [Group G] [MulAction G E]

/-- For a quotient covering map with simply connected total space whose acting group is identified
with an abelian group `A`, the integral first singular homology of the base is `A`. -/
def homologyOneLinearEquiv (hq : IsQuotientCoveringMap p G) (e : p ⁻¹' {x})
    (d : G ≃* Multiplicative A) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] A :=
  hq.isRegular.homologyOneLinearEquiv hq.isCoveringMap e (hq.deckMulEquiv.symm.trans d)

/-- The quotient comparison is the regular-cover comparison for the deck group, identified with
the acting group by `IsQuotientCoveringMap.deckMulEquiv`. -/
theorem homologyOneLinearEquiv_def (hq : IsQuotientCoveringMap p G) (e : p ⁻¹' {x})
    (d : G ≃* Multiplicative A) :
    hq.homologyOneLinearEquiv e d =
      hq.isRegular.homologyOneLinearEquiv hq.isCoveringMap e (hq.deckMulEquiv.symm.trans d) :=
  (rfl)

end IsQuotientCoveringMap
