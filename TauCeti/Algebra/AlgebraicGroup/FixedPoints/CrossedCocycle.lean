/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# The centralizer of a crossed cocycle as a closed subgroup scheme

Let a group `Θ` act on an affine group scheme `G = Spec H` over `R`, and let `c : Θ → G(R)` be a
crossed cocycle for this action. The group `G` acts on the crossed cocycles by gauge transformations
`(g • c)(θ) = g c(θ) θ(g)⁻¹`. This file represents the stabilizer of `c`, which is also called the
centralizer of `c`, by a closed subgroup scheme.

The construction twists the action. The formula `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹` defines an action of `Θ`
on `G`, and a point `g` stabilizes `c` exactly when it is a fixed point of the twisted action. So
the fixed-point subgroup scheme of the twisted action represents the stabilizer. If `Θ` is finite
and its order is invertible in `R`, then Edixhoven's theorem shows that the centralizer of `c` is
smooth if `G` is smooth.

The case that is necessary for Langlands parameters is the case of wild inertia. There, `Θ` is a
finite `p`-group, `p` is invertible in `R`, and `G` is the dual group. For the trivial action, the
theorem says that the centralizer of a homomorphism `Θ → G(R)` is smooth.

## Main definitions and results

* `TauCeti.CommHopfAlgCat.pointsAction_innerAut`: the inner automorphisms act on points by
  conjugation.
* `TauCeti.CommHopfAlgCat.cocycleTwist`: the twist of an action on `G` by a crossed cocycle.
* `TauCeti.CommHopfAlgCat.range_mapDomain_mkFixedPoints_cocycleTwist`: the fixed points of the
  twisted action represent the stabilizer of the cocycle.
* `TauCeti.CommHopfAlgCat.smoothCommHopfAlgProperty_fixedPoints_cocycleTwist`: the centralizer of a
  crossed cocycle of a finite group of invertible order is smooth.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*,
  Propositions 1.1 and 1.2.
* B. Edixhoven, *Néron models and tame ramification*, Compositio Math. 81 (1992), Proposition 3.4.
-/

public section

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe u w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Group Θ]

/-- The inner automorphism of `g` acts on points by conjugation with `g`. -/
theorem pointsAction_innerAut (A : Type w') [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] R))
    (x : WithConv (H →ₐ[R] A)) :
    pointsAction H.innerAut A g x =
      AlgHom.mapValue (Algebra.ofId R A) g * x * (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [← HopfAlgebra.comp_pointConjugationAlgHom]
  ext h
  rw [pointsAction_apply_apply, innerAut_asIso, inv_inv, ofConv_toConv, AlgHom.comp_apply,
    ← H.innerConjugationIso_hom_toAlgHom, BialgHom.coe_toAlgHom]

/-- The inner automorphism of the point `θ g` is the conjugate with `θ` of the inner automorphism
of `g`. -/
theorem innerAut_pointsAction (ρ : Θ →* Aut H) (θ : Θ) (g : WithConv (H →ₐ[R] R)) :
    H.innerAut (pointsAction ρ R θ g) * ρ θ = ρ θ * H.innerAut g := by
  have hg : BialgHom.mapDomain (ρ θ⁻¹).asIso.hom.hom g⁻¹ = (pointsAction ρ R θ g)⁻¹ := by
    rw [← map_inv]
    ext h
    rw [pointsAction_apply_apply, BialgHom.mapDomain_apply_apply]
  have hpt := ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (ρ θ⁻¹).asIso.hom
    (CommAlgCat.of R R) g⁻¹).trans (BialgHom.mapDomain_apply _ _).symm).trans hg
  have h' : (ρ θ)⁻¹ * H.innerAut (pointsAction ρ R θ g) = H.innerAut g * (ρ θ)⁻¹ := by
    rw [← map_inv ρ]
    ext1
    exact Iso.ext <|
      (congrArg (fun x ↦ (H.innerConjugationIso x).hom ≫ (ρ θ⁻¹).asIso.hom) hpt).symm.trans
        (_root_.CommHopfAlgCat.Hom.innerConjugationIso_hom_comp (ρ θ⁻¹).asIso.hom g⁻¹)
  rw [← mul_right_inj (ρ θ)⁻¹, ← mul_assoc, h', inv_mul_cancel_right, inv_mul_cancel_left]

/-- The twist of an action `ρ` of `Θ` on `G` by a crossed cocycle `c` with values in `G(R)`. On
points, it is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, see
`TauCeti.CommHopfAlgCat.pointsAction_cocycleTwist`. -/
noncomputable def cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) :
    Θ →* Aut H where
  toFun θ := H.innerAut (c θ) * ρ θ
  map_one' := by simp
  map_mul' s t := by
    rw [c.apply_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ (ρ s), innerAut_pointsAction]
    simp only [mul_assoc]

/-- The twisted action on the coordinate ring is the product of an inner automorphism and the given
action. -/
@[simp]
theorem cocycleTwist_apply (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ c θ = H.innerAut (c θ) * ρ θ :=
  (rfl)

/-- The twist by the trivial cocycle is the given action. -/
@[simp]
theorem cocycleTwist_one (ρ : Θ →* Aut H) : cocycleTwist ρ 1 = ρ :=
  MonoidHom.ext fun θ ↦ by simp

/-- The crossed cocycle with values in `G(A)` of a crossed cocycle with values in `G(R)`. -/
noncomputable def mapCocycle {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] : CrossedCocycle (pointsAction ρ A) :=
  c.map (AlgHom.mapValue (Algebra.ofId R A)) (mapValue_pointsAction ρ (Algebra.ofId R A))

/-- The values of the crossed cocycle with values in `G(A)`. -/
@[simp]
theorem mapCocycle_apply {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] (θ : Θ) :
    mapCocycle c A θ = AlgHom.mapValue (Algebra.ofId R A) (c θ) :=
  CrossedCocycle.map_apply _ _ c θ

/-- The twisted action on points is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, which is the twist of the
action on points by the cocycle with values in `G(A)`. -/
theorem pointsAction_cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R))
    (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction (cocycleTwist ρ c) A = (mapCocycle c A).twistAction := by
  refine MonoidHom.ext fun θ ↦ MulEquiv.ext fun x ↦ ?_
  rw [CrossedCocycle.twistAction_apply, mapCocycle_apply, ← pointsAction_innerAut]
  ext h
  rw [pointsAction_apply_apply, pointsAction_apply_apply, pointsAction_apply_apply, map_inv,
    cocycleTwist_apply, mul_inv_rev, map_inv, map_inv]
  simp

/-- **The centralizer of a crossed cocycle is representable.** The `A`-points of the fixed-point
subgroup scheme of the twisted action are the elements of `G(A)` that stabilize the cocycle `c` for
the gauge action. -/
theorem range_mapDomain_mkFixedPoints_cocycleTwist (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A)
      (mkFixedPoints fun θ ↦ (cocycleTwist ρ c θ).asIso.hom).hom).range =
      MulAction.stabilizer (WithConv (H →ₐ[R] A)) (mapCocycle c A) := by
  have hfix (g : WithConv (H →ₐ[R] A)) (θ : Θ) :
      pointsAction (cocycleTwist ρ c) A θ⁻¹ g =
        BialgHom.mapDomain (cocycleTwist ρ c θ).asIso.hom.hom g := by
    ext h
    rw [pointsAction_apply_apply, inv_inv, BialgHom.mapDomain_apply_apply]
  ext g
  rw [← SetLike.mem_coe, MonoidHom.coe_range, range_mapDomain_mkFixedPoints, Set.mem_ofPred_eq,
    MulAction.mem_stabilizer_iff, CrossedCocycle.ext_iff]
  simp only [← hfix]
  rw [← (Equiv.inv Θ).forall_congr_right]
  refine forall_congr' fun θ ↦ ?_
  rw [Equiv.inv_apply, inv_inv, pointsAction_cocycleTwist, CrossedCocycle.twistAction_apply,
    CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

/-- **Centralizers of tame crossed cocycles are smooth.** Let `Θ` be a finite group whose order is
invertible in `R`, and let `G` be smooth. Then the centralizer of each crossed cocycle of `Θ` with
values in `G(R)` is smooth. -/
theorem smoothCommHopfAlgProperty_fixedPoints_cocycleTwist [Finite Θ]
    (hH : smoothCommHopfAlgProperty R H) (hΘ : IsUnit (Nat.card Θ : R)) (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) :
    smoothCommHopfAlgProperty R (fixedPoints fun θ ↦ (cocycleTwist ρ c θ).asIso.hom) :=
  smoothCommHopfAlgProperty_fixedPoints hH (cocycleTwist ρ c) hΘ

end TauCeti.CommHopfAlgCat
