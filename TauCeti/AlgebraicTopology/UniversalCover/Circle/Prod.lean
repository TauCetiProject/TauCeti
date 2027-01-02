/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Fundamental groups of products with the circle

For a simply connected space `X`, the second projection `X × S¹ → S¹` induces an isomorphism of
fundamental groups, and the degree identifies `π₁(S¹)` with `ℤ`. So `π₁(X × S¹, (x, z)) ≅ ℤ`,
the class of a loop going to the degree of its circle coordinate
(`TauCeti.prodCircleFundamentalGroupMulEquiv`). The loop which stays at `x` and goes once around the
circle generates. For the unit two-sphere `X = S²` this is the fundamental group of `S² × S¹`, the
orientable two-sphere bundle over the circle, which is therefore not simply connected; in fact no
product `X × S¹` is simply connected (`TauCeti.not_simplyConnectedSpace_prod_circle`).

## Main declarations

* `TauCeti.prodCircleFundamentalGroupMulEquiv`: `π₁(X × S¹, (x, z)) ≃* ℤ` for simply connected
  `X`.
* `TauCeti.prodCircleFundamentalGroupMulEquiv_fromPath`: it sends the class of a loop to the degree
  of the loop's circle coordinate.
* `TauCeti.prodCircleFundamentalGroupMulEquiv_fromPath_prod_expLoop`: the loop
  `t ↦ (x, exp(2πit))` is sent to the generator `1`, and
  `TauCeti.prodCircleFundamentalGroupMulEquiv_symm_ofAdd_one` is its inverse form.
* `TauCeti.not_simplyConnectedSpace_prod_circle`: a product `X × S¹` is never simply connected.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.12 (`π₁` of a product) and Theorem 1.7
  (`π₁(S¹) ≅ ℤ`).
-/

public section

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

section SimplyConnected

variable [SimplyConnectedSpace X]

/-- **The fundamental group of `X × S¹` for simply connected `X`.** The second projection followed
by the degree, `π₁(X × S¹, (x, z)) ≃* π₁(S¹, z) ≃* ℤ`. -/
def prodCircleFundamentalGroupMulEquiv (x : X) (z : Circle) :
    FundamentalGroup (X × Circle) (x, z) ≃* Multiplicative ℤ :=
  (FundamentalGroup.mapSndMulEquiv x z).trans (Circle.fundamentalGroupMulEquiv z)

theorem prodCircleFundamentalGroupMulEquiv_apply (x : X) (z : Circle)
    (γ : FundamentalGroup (X × Circle) (x, z)) :
    prodCircleFundamentalGroupMulEquiv x z γ = Circle.fundamentalGroupMulEquiv z
      (FundamentalGroup.map (.snd : C(X × Circle, Circle)) (x, z) γ) := by
  rw [prodCircleFundamentalGroupMulEquiv, MulEquiv.trans_apply,
    FundamentalGroup.coe_mapSndMulEquiv]

/-- `TauCeti.prodCircleFundamentalGroupMulEquiv` sends the class of a loop to the degree of its
circle coordinate. -/
@[simp]
theorem prodCircleFundamentalGroupMulEquiv_fromPath (x : X) {z : Circle}
    (γ : Path (x, z) (x, z)) :
    prodCircleFundamentalGroupMulEquiv x z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Circle.degree (γ.map continuous_snd)) := by
  rw [prodCircleFundamentalGroupMulEquiv_apply, ← FundamentalGroup.mapOfEq_rfl,
    ContinuousMap.mapOfEq_fromPath_mk]
  -- The image loop is based at `ContinuousMap.snd (x, z)`, which is `z` only up to unfolding the
  -- projection, so the circle computation is applied with `exact` rather than rewritten.
  exact (Circle.fundamentalGroupMulEquiv_fromPath _).trans
    (congrArg _ (Circle.degree_congr _ _ fun _ ↦ rfl))

/-- The loop `t ↦ (x, exp(2πit))`, staying at `x` and going once counterclockwise around the circle,
is sent to the generator `1` by `TauCeti.prodCircleFundamentalGroupMulEquiv`; its class generates
`π₁(X × S¹, (x, 1))`. -/
theorem prodCircleFundamentalGroupMulEquiv_fromPath_prod_expLoop (x : X) :
    prodCircleFundamentalGroupMulEquiv x 1
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((Path.refl x).prod Circle.expLoop))) =
      Multiplicative.ofAdd 1 := by
  rw [prodCircleFundamentalGroupMulEquiv_fromPath,
    Circle.degree_congr (((Path.refl x).prod Circle.expLoop).map continuous_snd) Circle.expLoop
      fun _ ↦ rfl, Circle.degree_expLoop]

/-- The class of the loop `t ↦ (x, exp(2πit))` is the generator of `π₁(X × S¹, (x, 1))`
corresponding to `1` under `TauCeti.prodCircleFundamentalGroupMulEquiv`. -/
theorem prodCircleFundamentalGroupMulEquiv_symm_ofAdd_one (x : X) :
    (prodCircleFundamentalGroupMulEquiv x 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Path.refl x).prod Circle.expLoop)) :=
  (MulEquiv.symm_apply_eq _).2 (prodCircleFundamentalGroupMulEquiv_fromPath_prod_expLoop x).symm

end SimplyConnected

/-- **No product with the circle is simply connected.** A simply connected product has simply
connected factors, and the circle is not simply connected. -/
theorem not_simplyConnectedSpace_prod_circle : ¬ SimplyConnectedSpace (X × Circle) :=
  fun h ↦ Circle.not_simplyConnectedSpace (simplyConnectedSpace_prod_iff.1 h).2

end TauCeti
