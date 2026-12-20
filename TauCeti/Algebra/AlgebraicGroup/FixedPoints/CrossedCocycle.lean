/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.GroupTheory.CrossedCocycle.Basic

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

* `TauCeti.CommHopfAlgCat.pointsAction`: the action of `Θ` on the points of `G`.
* `TauCeti.CommHopfAlgCat.innerAut`: the action of `G(R)` on `H` by inner automorphisms.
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

namespace TauCeti.CommHopfAlgCat

universe u w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Group Θ]

/-- An action of `Θ` on the coordinate ring `H` gives an action of `Θ` on the group of `A`-points:
`θ` sends a point `x` to `x ∘ θ⁻¹`. -/
noncomputable def pointsAction (ρ : Θ →* Aut H) (A : Type w') [CommRing A] [Algebra R A] :
    Θ →* MulAut (WithConv (H →ₐ[R] A)) where
  toFun θ := BialgEquiv.mapDomainMulEquiv (_root_.CommHopfAlgCat.ofIso (ρ θ⁻¹).asIso)
  map_one' := by
    ext x h
    simp [_root_.CommHopfAlgCat.ofIso_apply]
  map_mul' s t := by
    ext x h
    simp [_root_.CommHopfAlgCat.ofIso_apply]

/-- The action on points is the composition with the inverse on the coordinate ring. -/
@[simp]
theorem pointsAction_apply_apply (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A] (θ : Θ)
    (x : WithConv (H →ₐ[R] A)) (h : H) :
    (pointsAction ρ A θ x).ofConv h = x.ofConv ((ρ θ⁻¹).asIso.hom.hom h) := by
  simp [pointsAction, _root_.CommHopfAlgCat.ofIso_apply]

/-- The action on points is natural in the algebra of values. -/
theorem mapValue_pointsAction (ρ : Θ →* Aut H) {A B : Type w'} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (θ : Θ) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue f (pointsAction ρ A θ x) = pointsAction ρ B θ (AlgHom.mapValue f x) := by
  ext h
  simp

/-- The action of the group `G(R)` on the coordinate ring by inner automorphisms. On points, `g`
acts by `x ↦ g x g⁻¹`, see `TauCeti.CommHopfAlgCat.pointsAction_innerAut`. -/
noncomputable def innerAut : WithConv (H →ₐ[R] R) →* Aut H where
  toFun g := .of (H.innerConjugationIso g⁻¹)
  map_one' := by
    ext1
    rw [inv_one]
    exact H.innerConjugationIso_one
  map_mul' g h := by
    ext1
    rw [mul_inv_rev]
    exact H.innerConjugationIso_mul h⁻¹ g⁻¹

/-- The isomorphism of `innerAut g` is the pullback along the conjugation with `g⁻¹`. -/
theorem innerAut_asIso (g : WithConv (H →ₐ[R] R)) :
    (innerAut g).asIso = H.innerConjugationIso g⁻¹ :=
  (rfl)

/-- The inner automorphism of `g` acts on points by conjugation with `g`. -/
theorem pointsAction_innerAut (A : Type w') [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] R))
    (x : WithConv (H →ₐ[R] A)) :
    pointsAction innerAut A g x =
      AlgHom.mapValue (Algebra.ofId R A) g * x * (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [← HopfAlgebra.comp_pointConjugationAlgHom, ← H.innerConjugationIso_hom_toAlgHom]
  ext h
  rw [pointsAction_apply_apply, innerAut_asIso, inv_inv]
  rfl

/-- The inner automorphism of the point `θ g` is the conjugate with `θ` of the inner automorphism
of `g`. -/
theorem innerAut_pointsAction (ρ : Θ →* Aut H) (θ : Θ) (g : WithConv (H →ₐ[R] R)) :
    innerAut (pointsAction ρ R θ g) * ρ θ = ρ θ * innerAut g := by
  have hpt : BialgHom.mapDomain (ρ θ⁻¹).asIso.hom.hom g⁻¹ = (pointsAction ρ R θ g)⁻¹ := by
    rw [← map_inv]
    ext h
    rw [pointsAction_apply_apply, BialgHom.mapDomain_apply_apply]
  have h' : (ρ θ)⁻¹ * innerAut (pointsAction ρ R θ g) = innerAut g * (ρ θ)⁻¹ := by
    rw [← map_inv ρ]
    ext1
    apply Iso.ext
    apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.coe_toAlgHom_injective
    have h := (ρ θ⁻¹).asIso.hom.hom.comp_pointConjugationAlgHom_mapDomain g⁻¹
    rw [hpt] at h
    simpa [innerAut_asIso] using h
  rw [← mul_right_inj (ρ θ)⁻¹, ← mul_assoc, h', inv_mul_cancel_right, inv_mul_cancel_left]

/-- The twist of an action `ρ` of `Θ` on `G` by a crossed cocycle `c` with values in `G(R)`. On
points, it is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, see
`TauCeti.CommHopfAlgCat.pointsAction_cocycleTwist`. -/
noncomputable def cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) :
    Θ →* Aut H where
  toFun θ := innerAut (c θ) * ρ θ
  map_one' := by simp
  map_mul' s t := by
    rw [c.apply_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ (ρ s), innerAut_pointsAction]
    simp only [mul_assoc]

/-- The twisted action on the coordinate ring is the product of an inner automorphism and the given
action. -/
theorem cocycleTwist_apply (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ c θ = innerAut (c θ) * ρ θ :=
  (rfl)

/-- The twisted action on points is `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`. -/
theorem pointsAction_cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R))
    (A : Type w') [CommRing A] [Algebra R A] (θ : Θ) (x : WithConv (H →ₐ[R] A)) :
    pointsAction (cocycleTwist ρ c) A θ x =
      AlgHom.mapValue (Algebra.ofId R A) (c θ) * pointsAction ρ A θ x *
        (AlgHom.mapValue (Algebra.ofId R A) (c θ))⁻¹ := by
  rw [← pointsAction_innerAut]
  ext h
  rw [pointsAction_apply_apply, pointsAction_apply_apply, pointsAction_apply_apply, map_inv,
    cocycleTwist_apply, mul_inv_rev, map_inv, map_inv]
  simp

/-- The crossed cocycle with values in `G(A)` of a crossed cocycle with values in `G(R)`. -/
noncomputable def mapCocycle {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type u)
    [CommRing A] [Algebra R A] : CrossedCocycle (pointsAction ρ A) :=
  c.map (AlgHom.mapValue (Algebra.ofId R A)) (mapValue_pointsAction ρ (Algebra.ofId R A))

/-- The values of the crossed cocycle with values in `G(A)`. -/
@[simp]
theorem mapCocycle_apply {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type u)
    [CommRing A] [Algebra R A] (θ : Θ) :
    mapCocycle c A θ = AlgHom.mapValue (Algebra.ofId R A) (c θ) :=
  CrossedCocycle.map_apply _ _ c θ

/-- **The centralizer of a crossed cocycle is representable.** The `A`-points of the fixed-point
subgroup scheme of the twisted action are the elements of `G(A)` that stabilize the cocycle `c` for
the gauge action. -/
theorem range_mapDomain_mkFixedPoints_cocycleTwist (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type u) [CommRing A] [Algebra R A] :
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
  rw [Equiv.inv_apply, inv_inv, pointsAction_cocycleTwist, CrossedCocycle.smul_apply,
    mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm, mapCocycle_apply]

/-- **Centralizers of wild cocycles are smooth.** Let `Θ` be a finite group whose order is
invertible in `R`, and let `G` be smooth. Then the centralizer of each crossed cocycle of `Θ` with
values in `G(R)` is smooth. -/
theorem smoothCommHopfAlgProperty_fixedPoints_cocycleTwist [Finite Θ]
    (hH : smoothCommHopfAlgProperty R H) (hΘ : IsUnit (Nat.card Θ : R)) (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) :
    smoothCommHopfAlgProperty R (fixedPoints fun θ ↦ (cocycleTwist ρ c θ).asIso.hom) :=
  smoothCommHopfAlgProperty_fixedPoints hH (cocycleTwist ρ c) hΘ

end TauCeti.CommHopfAlgCat
