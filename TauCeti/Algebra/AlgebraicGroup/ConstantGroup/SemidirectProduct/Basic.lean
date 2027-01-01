/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic.DSimpPercent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Semidirect products with a finite constant group

Let `H` be a commutative Hopf algebra over `R`, and let a finite group `Γ` act on `H` by
automorphisms of bialgebras. This file constructs the action of the constant group scheme `Γ_R` on
the affine group scheme `Spec H`, and the semidirect product `Spec H ⋊ Γ_R`.

An element `γ` sends a point `n : H →ₐ[R] A` to `n ∘ ρ γ⁻¹`. A point of `Γ_R` in `A` is not always
an element of `Γ`, since the element can change from one component of `Spec A` to another. So the
action is defined by the coaction `H → O(Γ_R) ⊗ H`. The axioms of an action are then
proved on the pieces of `Spec A` on which the point of `Γ_R` is constant.

The main example is the L-group of a reductive group over a field. There `Spec H` is the dual group,
and `Γ` is the Galois group of a finite extension through which the Galois action factors.

## Main definitions

* `TauCeti.ConstantGroup.coaction`: the coaction on the coordinate ring.
* `TauCeti.ConstantGroup.action`: the action of the constant group scheme.
* `TauCeti.ConstantGroup.semidirectProductAlgEquiv`: its coordinate algebra is the algebra of
  functions from `Γ` to `H`.

## Main results

* `TauCeti.ConstantGroup.flat_coordinateHopfAlgebra`: this algebra is flat if `H` is.
* `TauCeti.ConstantGroup.coaction_comp` and `TauCeti.ConstantGroup.action_comp_hom`: change of the
  acting group.
* `TauCeti.ConstantGroup.coaction_comp_of_equivariant` and
  `TauCeti.ConstantGroup.action_hom_comp_of_equivariant`: change of the affine group.
* `TauCeti.ConstantGroup.action_act_unop_hom`: the coaction formula for arbitrary points.
* `TauCeti.ConstantGroup.ofConv_grpObjPointsMulEquiv_action_act`: the same formula for points
  given by algebra homomorphisms.
* `TauCeti.ConstantGroup.action_act_eval`: an element of `Γ` acts by composition with the
  inverse automorphism.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace TauCeti.ConstantGroup

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ]

section AlgHom

variable {H : _root_.CommHopfAlgCat.{u} R} {A : Type u} [CommRing A] [Algebra R A]

variable [Group Γ]

/-- The coaction on the coordinate ring of an affine group with a finite group action. As a
function on `Γ`, the image of `h` is `γ ↦ ρ γ⁻¹ h`. -/
def coaction (ρ : Γ →* Aut H) : H →ₐ[R] coordinateRing R Γ ⊗[R] H :=
  (coordinateRingTensorAlgEquiv R Γ H).symm.toAlgHom.comp
    (AlgHom.pi fun γ ↦ ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H))

/-- The coaction, as a function on `Γ`. -/
@[simp]
theorem coordinateRingTensorAlgEquiv_coaction (ρ : Γ →* Aut H) (h : H) (γ : Γ) :
    coordinateRingTensorAlgEquiv R Γ H (coaction ρ h) γ = (ρ γ⁻¹).asIso.hom.hom h := by
  simp [coaction]

/-- **Change of the acting group.** The coaction of the composite of `ρ` with `j : Δ → Γ` is the
coaction of `ρ`, followed by the map `O(Γ_R) → O(Δ_R)` given by `j`. -/
theorem coaction_comp {Δ : Type u} [Finite Δ] [Group Δ] (ρ : Γ →* Aut H) (j : Δ →* Γ) :
    coaction (ρ.comp j) = (Algebra.TensorProduct.map (coordinateMap R Δ Γ j) (AlgHom.id R H)).comp
      (coaction ρ) := by
  ext x
  apply (coordinateRingTensorAlgEquiv R Δ H).injective
  ext δ
  rw [AlgHom.comp_apply, coordinateRingTensorAlgEquiv_map_coordinateMap,
    coordinateRingTensorAlgEquiv_coaction, coordinateRingTensorAlgEquiv_coaction,
    MonoidHom.comp_apply, map_inv]

/-- An equivariant morphism commutes with the coactions. -/
theorem coaction_comp_of_equivariant {H' : _root_.CommHopfAlgCat.{u} R} {ρ : Γ →* Aut H}
    {ρ' : Γ →* Aut H'} {φ : H' ⟶ H}
    (h : ∀ γ, (ρ' γ).asIso.hom ≫ φ = φ ≫ (ρ γ).asIso.hom) :
    (coaction ρ).comp (φ.hom : H' →ₐ[R] H) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (φ.hom : H' →ₐ[R] H)).comp (coaction ρ') := by
  ext x
  apply (coordinateRingTensorAlgEquiv R Γ H).injective
  ext γ
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coordinateRingTensorAlgEquiv_map_algHom,
    coordinateRingTensorAlgEquiv_coaction, coordinateRingTensorAlgEquiv_coaction]
  exact congr(($(h γ⁻¹)).hom x).symm

/-- The action of a point of the constant group on a point of an affine group. -/
private def pointAct (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A) (n : H →ₐ[R] A) :
    H →ₐ[R] A :=
  (Algebra.TensorProduct.productMap g n).comp (coaction ρ)

private theorem comp_pointAct {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A) (n : H →ₐ[R] A) :
    φ.comp (pointAct ρ g n) = pointAct ρ (φ.comp g) (φ.comp n) := by
  rw [pointAct, pointAct, ← AlgHom.comp_assoc, Algebra.TensorProduct.comp_productMap]

/-- A constant point acts by composition with an automorphism. -/
private theorem pointAct_eval (ρ : Γ →* Aut H) (γ : Γ) (n : H →ₐ[R] A) :
    pointAct ρ ((Algebra.ofId R A).comp (eval R Γ γ)) n =
      n.comp ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H) := by
  ext h
  rw [pointAct, Algebra.TensorProduct.productMap_eq_lift, lift_ofId_comp_eval_left]
  simp

private theorem pointAct_one (ρ : Γ →* Aut H) (n : H →ₐ[R] A) :
    pointAct ρ (1 : WithConv (coordinateRing R Γ →ₐ[R] A)).ofConv n = n := by
  rw [ofConv_one_eq_ofId_comp_eval, pointAct_eval]
  ext x
  simp

private theorem pointAct_mul (ρ : Γ →* Aut H) (g g' : WithConv (coordinateRing R Γ →ₐ[R] A))
    (n : H →ₐ[R] A) :
    pointAct ρ (g * g').ofConv n = pointAct ρ g.ofConv (pointAct ρ g'.ofConv n) := by
  refine algHom_ext_of_pieces g.ofConv fun B _ _ φ a ha ↦ ?_
  refine algHom_ext_of_pieces (φ.comp g'.ofConv) fun C _ _ ψ b hb ↦ ?_
  have ha' : (ψ.comp φ).comp g.ofConv = (Algebra.ofId R C).comp (eval R Γ a) := by
    rw [AlgHom.comp_assoc, ha, ← AlgHom.comp_assoc, Algebra.comp_ofId]
  have hb' : (ψ.comp φ).comp g'.ofConv = (Algebra.ofId R C).comp (eval R Γ b) := by
    rw [AlgHom.comp_assoc, hb]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, comp_pointAct, comp_pointAct, comp_pointAct,
    AlgHom.comp_convMul_distrib, ha', hb', ofConv_mul_ofId_comp_eval,
    pointAct_eval, pointAct_eval, pointAct_eval]
  ext x
  simp

private theorem pointAct_convMul (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A)
    (n m : WithConv (H →ₐ[R] A)) :
    pointAct ρ g (n * m).ofConv =
      (toConv (pointAct ρ g n.ofConv) * toConv (pointAct ρ g m.ofConv)).ofConv := by
  refine algHom_ext_of_pieces g fun B _ _ φ γ hγ ↦ ?_
  rw [AlgHom.comp_convMul_distrib, comp_pointAct, comp_pointAct, comp_pointAct, hγ,
    pointAct_eval, pointAct_eval, pointAct_eval, AlgHom.comp_convMul_distrib]
  exact AlgHom.convMul_comp_bialgHom_distrib (toConv (φ.comp n.ofConv))
    (toConv (φ.comp m.ofConv)) (ρ γ⁻¹).asIso.hom.hom

end AlgHom

variable [Group Γ] {H : _root_.CommHopfAlgCat.{u} R}

private theorem unop_hom_lift_comp (ρ : Γ →* Aut H) {X : (CommAlgCat.{u} R)ᵒᵖ}
    (g : X ⟶ CommHopfAlgCat.grpObj (.of R (coordinateRing R Γ)))
    (n : X ⟶ CommHopfAlgCat.grpObj H) :
    (CartesianMonoidalCategory.lift g n ≫ (CommAlgCat.ofHom (coaction ρ)).op :
      X ⟶ CommHopfAlgCat.grpObj H).unop.hom = pointAct ρ g.unop.hom n.unop.hom := by
  rw [unop_comp, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom, pointAct]
  simp [Algebra.TensorProduct.productMap_eq_lift]

/-- **The action of a finite constant group scheme.** An action of a finite group `Γ` on a
commutative Hopf algebra `H` gives an action of the constant group scheme of `Γ` on the affine group
scheme of `H`. -/
def action (ρ : Γ →* Aut H) :
    GrpObj.Action (CommHopfAlgCat.grpObj (.of R (coordinateRing R Γ)))
      (CommHopfAlgCat.grpObj H) where
  hom := (CommAlgCat.ofHom (coaction ρ)).op
  one_act X n := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp,
      CommHopfAlgCat.grpObj_one_unop_hom, pointAct_one]
  mul_act X g g' n := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp, unop_hom_lift_comp, unop_hom_lift_comp,
      CommHopfAlgCat.grpObj_mul_unop_hom, pointAct_mul]
  act_mul X g n m := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp,
      CommHopfAlgCat.grpObj_mul_unop_hom, pointAct_convMul,
      CommHopfAlgCat.grpObj_mul_unop_hom, unop_hom_lift_comp,
      unop_hom_lift_comp]

/-- A semidirect product with a finite constant group is of finite type when its
normal factor is. Instance search for the concrete action does not find
`GrpObj.Action.coordinateHopfAlgebra_finiteType` directly. -/
instance finiteType_action_coordinateHopfAlgebra (ρ : Γ →* Aut H) [Algebra.FiniteType R H] :
    Algebra.FiniteType R (action ρ).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateHopfAlgebra_finiteType (action ρ)

/-- The action morphism is dual to the coaction on coordinate rings. -/
@[simp]
theorem action_hom (ρ : Γ →* Aut H) :
    (action ρ).hom = (CommAlgCat.ofHom (coaction ρ)).op := by
  simp [action]

/-- The action morphism of the composite of `ρ` with `j : Δ → Γ` is the action morphism of `ρ`,
composed with the homomorphism `Δ_R → Γ_R` given by `j`. This is the compatibility condition of
`GrpObj.Action.coordinateMap` for `j` and the identity of `Spec H`. -/
theorem action_comp_hom {Δ : Type u} [Finite Δ] [Group Δ] (ρ : Γ →* Aut H) (j : Δ →* Γ) :
    (action (ρ.comp j)).hom ≫ CommHopfAlgCat.Hom.grpObjMap (𝟙 H) =
      (CommHopfAlgCat.Hom.grpObjMap (_root_.CommHopfAlgCat.ofHom (coordinateBialgHom R Δ Γ j)) ⊗ₘ
        CommHopfAlgCat.Hom.grpObjMap (𝟙 H)) ≫ (action ρ).hom := by
  rw [action_hom, action_hom, coaction_comp ρ j]
  apply Quiver.Hom.unop_inj
  ext x
  simp

/-- The compatibility condition of `GrpObj.Action.coordinateMap` for the identity of `Γ_R` and an
equivariant homomorphism `Spec H → Spec H'`. -/
theorem action_hom_comp_of_equivariant {H' : _root_.CommHopfAlgCat.{u} R} {ρ : Γ →* Aut H}
    {ρ' : Γ →* Aut H'} {φ : H' ⟶ H}
    (h : ∀ γ, (ρ' γ).asIso.hom ≫ φ = φ ≫ (ρ γ).asIso.hom) :
    (action ρ).hom ≫ CommHopfAlgCat.Hom.grpObjMap φ =
      (CommHopfAlgCat.Hom.grpObjMap (𝟙 (.of R (coordinateRing R Γ))) ⊗ₘ
        CommHopfAlgCat.Hom.grpObjMap φ) ≫ (action ρ').hom := by
  rw [action_hom, action_hom]
  apply Quiver.Hom.unop_inj
  ext x
  simpa using DFunLike.congr_fun (coaction_comp_of_equivariant h) x

/-- On arbitrary points, the product of the two algebra maps evaluates the coaction. -/
theorem action_act_unop_hom (ρ : Γ →* Aut H) {X : (CommAlgCat.{u} R)ᵒᵖ}
    (g : X ⟶ CommHopfAlgCat.grpObj (.of R (coordinateRing R Γ)))
    (n : X ⟶ CommHopfAlgCat.grpObj H) :
    ((action ρ).act g n).unop.hom =
      (Algebra.TensorProduct.productMap g.unop.hom n.unop.hom).comp (coaction ρ) := by
  rw [GrpObj.Action.act_def, action_hom, unop_hom_lift_comp, pointAct]

/-- The coaction formula `action_act_unop_hom` for points that are given by algebra
homomorphisms. -/
theorem ofConv_grpObjPointsMulEquiv_action_act (ρ : Γ →* Aut H) (A : CommAlgCat.{u} R)
    (g : WithConv (coordinateRing R Γ →ₐ[R] A)) (n : WithConv (H →ₐ[R] A)) :
    (CommHopfAlgCat.grpObjPointsMulEquiv H (op A) ((action ρ).act
        ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ)) (op A)).symm g)
        ((CommHopfAlgCat.grpObjPointsMulEquiv H (op A)).symm n))).ofConv =
      (Algebra.TensorProduct.productMap g.ofConv n.ofConv).comp (coaction ρ) := by
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_apply, action_act_unop_hom,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply_unop_hom,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply_unop_hom]

/-- **The action of an element.** On points, an element `γ` of `Γ` acts by composition with the
automorphism of `γ⁻¹`. -/
theorem action_act_eval (ρ : Γ →* Aut H) (A : CommAlgCat.{u} R) (γ : Γ)
    (n : HopfAlgebra.points (R := R) (H := H) A) :
    CommHopfAlgCat.grpObjPointsMulEquiv H (op A) ((action ρ).act
        ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ)) (op A)).symm
          (toConv ((Algebra.ofId R A).comp (eval R Γ γ))))
        ((CommHopfAlgCat.grpObjPointsMulEquiv H (op A)).symm n)) =
      BialgHom.mapDomain (ρ γ⁻¹).asIso.hom.hom n := by
  apply ofConv_injective
  rw [ofConv_grpObjPointsMulEquiv_action_act, ofConv_toConv, ← pointAct, pointAct_eval,
    BialgHom.mapDomain_apply, ofConv_toConv]

/-- The coordinate algebra of the semidirect product with a finite constant group is the algebra of
functions from the group to `H`. -/
def semidirectProductAlgEquiv (ρ : Γ →* Aut H) :
    (action ρ).coordinateHopfAlgebra ≃ₐ[R] (Γ → H) :=
  (action ρ).coordinateAlgEquiv.trans (tensorCoordinateRingAlgEquiv R R H Γ)

/-- `semidirectProductAlgEquiv` reads an element of `H ⊗ O(Γ_R)` as a function from `Γ` to `H`. -/
theorem semidirectProductAlgEquiv_apply (ρ : Γ →* Aut H) (x : (action ρ).coordinateHopfAlgebra)
    (γ : Γ) : semidirectProductAlgEquiv ρ x γ =
      tensorCoordinateRingAlgEquiv R R H Γ ((action ρ).coordinateAlgEquiv x) γ := by
  rw [semidirectProductAlgEquiv, AlgEquiv.trans_apply]

-- Instance search does not find `coordinateHopfAlgebra_flat` for `action ρ`, because it reduces the
-- carrier of the object `CommHopfAlgCat.of R (coordinateRing R Γ)` to `coordinateRing R Γ`.
/-- If `H` is flat, then so is the coordinate algebra of the semidirect product `Spec H ⋊ Γ_R`. -/
instance flat_coordinateHopfAlgebra (ρ : Γ →* Aut H) [Module.Flat R H] :
    Module.Flat R (action ρ).coordinateHopfAlgebra :=
  (action ρ).coordinateHopfAlgebra_flat

/-- On a pure tensor, the function of `semidirectProductAlgEquiv` is a product of values. -/
@[simp]
theorem semidirectProductAlgEquiv_coordinateAlgEquiv_symm_tmul (ρ : Γ →* Aut H) (h : H)
    (f : coordinateRing R Γ) (γ : Γ) :
    dsimp% (semidirectProductAlgEquiv ρ ((action ρ).coordinateAlgEquiv.symm (h ⊗ₜ f)) γ =
      functionAlgEquiv R Γ f γ • h) := by
  simp [semidirectProductAlgEquiv]

/-- The point with components `n` and `γ` evaluates a function by applying `n` to its
`γ`-component. -/
theorem lift_ofId_comp_eval_coordinateAlgEquiv (ρ : Γ →* Aut H) {A : Type*} [CommSemiring A]
    [Algebra R A]
    (n : H →ₐ[R] A) (γ : Γ) (x : (action ρ).coordinateHopfAlgebra) :
    Algebra.TensorProduct.lift n ((Algebra.ofId R A).comp (eval R Γ γ)) (fun _ _ ↦ .all _ _)
      ((action ρ).coordinateAlgEquiv x) = n (semidirectProductAlgEquiv ρ x γ) := by
  rw [lift_ofId_comp_eval]
  simp [semidirectProductAlgEquiv]

end

end TauCeti.ConstantGroup
