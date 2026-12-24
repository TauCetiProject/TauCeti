/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.LocallyConstant

/-!
# Points of a semidirect product with a finite constant group

Let a finite group Γ act on the coordinate Hopf algebra H. If Spec A is connected,
the A-points of the semidirect product with the constant group scheme Γ are the
ordinary semidirect product of the A-points of Spec H by Γ. On a disconnected
spectrum the component in Γ could vary between connected components.

The equivalence respects both inclusions and extension of coefficients. In the
finite form of an L-group this identifies the pair consisting of a dual point
and a Galois element with the point used in an algebraic representation.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj SemidirectProduct

namespace TauCeti.ConstantGroup

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {Γ : Type u} [Group Γ] [Finite Γ] (ρ : Γ →* Aut H)
  (A : Type u) [CommRing A] [Algebra R A]

local notation "X" => op (CommAlgCat.of R A)
local notation "C" => _root_.CommHopfAlgCat.of R (coordinateRing R Γ)
local notation "D" => action ρ
private abbrev Pairs :=
  (X ⟶ CommHopfAlgCat.grpObj H) ⋊[(D).toMulAutHom X] (X ⟶ CommHopfAlgCat.grpObj C)
local notation "E" => WithConv (H →ₐ[R] A) ⋊[CommHopfAlgCat.pointsAction ρ A] Γ

private def pointsToPairs : WithConv ((D).coordinateHopfAlgebra →ₐ[R] A) ≃* Pairs ρ A :=
  letI := (D).semidirectProductGrpObj
  (CommHopfAlgCat.grpObjPointsMulEquiv (D).coordinateHopfAlgebra X).symm.trans
    ((D).pointMulEquiv X)

variable [ConnectedSpace (PrimeSpectrum A)]

private def pairEquiv : E ≃* Pairs ρ A :=
  let e : Γ ≃* WithConv (coordinateRing R Γ →ₐ[R] A) :=
    MulEquiv.ofBijective ((AlgHom.mapValue (Algebra.ofId R A)).comp (toPoints R Γ))
      (by
        change Function.Bijective fun γ ↦ AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ)
        simp only [AlgHom.mapValue_apply, toPoints_apply]
        exact toConv_bijective.comp (ofId_comp_eval_bijective (R := R) (G := Γ) (S := A)))
  SemidirectProduct.congr (CommHopfAlgCat.grpObjPointsMulEquiv H X).symm
    (e.trans (CommHopfAlgCat.grpObjPointsMulEquiv C X).symm)
    fun γ ↦ MulEquiv.ext fun x ↦ by
      apply (CommHopfAlgCat.grpObjPointsMulEquiv H X).injective
      rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, CommHopfAlgCat.pointsAction_apply]
      have he : e γ = toConv ((Algebra.ofId R A).comp (eval R Γ γ)) := by
        change AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ) = _
        rw [AlgHom.mapValue_apply, toPoints_apply]
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, GrpObj.Action.toMulAutHom_apply, he,
        action_act_eval, map_inv]

/-- Over an algebra with connected spectrum, points of the semidirect product
with the constant group scheme Γ form the usual semidirect product by Γ. -/
def semidirectProductPointsMulEquiv :
    E ≃* WithConv ((D).coordinateHopfAlgebra →ₐ[R] A) :=
  (pairEquiv ρ A).trans (pointsToPairs ρ A).symm

/-- The inclusion of the normal factor is induced by the corresponding scheme morphism. -/
theorem semidirectProductPointsMulEquiv_inl (x : WithConv (H →ₐ[R] A)) :
    semidirectProductPointsMulEquiv ρ A (SemidirectProduct.inl x) =
      BialgHom.mapDomain (D).coordinateInl.hom x := by
  apply (pointsToPairs ρ A).injective
  rw [semidirectProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h : pointsToPairs ρ A (BialgHom.mapDomain (D).coordinateInl.hom x) =
      SemidirectProduct.inl ((CommHopfAlgCat.grpObjPointsMulEquiv H X).symm x) :=
    (D).pointMulEquiv_mapDomain_coordinateInl (CommAlgCat.of R A) x
  rw [h]
  exact SemidirectProduct.ext rfl (map_one _)

/-- A group element is included by evaluation on its component. -/
theorem semidirectProductPointsMulEquiv_inr (γ : Γ) :
    semidirectProductPointsMulEquiv ρ A (SemidirectProduct.inr γ) =
      BialgHom.mapDomain (D).coordinateInr.hom
        (AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ)) := by
  apply (pointsToPairs ρ A).injective
  rw [semidirectProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h : pointsToPairs ρ A (BialgHom.mapDomain (D).coordinateInr.hom
      (AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ))) =
      SemidirectProduct.inr ((CommHopfAlgCat.grpObjPointsMulEquiv C X).symm
        (AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ))) :=
    (D).pointMulEquiv_mapDomain_coordinateInr (CommAlgCat.of R A)
      (AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ γ))
  rw [h]
  exact SemidirectProduct.ext (map_one _) rfl

/-- A pair gives the product of the two inclusions in this order. -/
theorem semidirectProductPointsMulEquiv_apply (x : E) :
    semidirectProductPointsMulEquiv ρ A x =
      BialgHom.mapDomain (D).coordinateInl.hom x.left *
        BialgHom.mapDomain (D).coordinateInr.hom
          (AlgHom.mapValue (Algebra.ofId R A) (toPoints R Γ x.right)) := by
  rw [← semidirectProductPointsMulEquiv_inl, ← semidirectProductPointsMulEquiv_inr,
    ← map_mul, SemidirectProduct.inl_left_mul_inr_right]

/-- Change of coefficients acts only on the normal factor. -/
theorem mapValue_semidirectProductPointsMulEquiv {B : Type u} [CommRing B] [Algebra R B]
    [ConnectedSpace (PrimeSpectrum B)] (f : A →ₐ[R] B) (x : E) :
    f.mapValue (semidirectProductPointsMulEquiv ρ A x) =
      semidirectProductPointsMulEquiv ρ B ⟨f.mapValue x.left, x.right⟩ := by
  rw [semidirectProductPointsMulEquiv_apply, semidirectProductPointsMulEquiv_apply, map_mul,
    ← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply,
    AlgHom.mapValue_mapValue_ofId]

end

end TauCeti.ConstantGroup
