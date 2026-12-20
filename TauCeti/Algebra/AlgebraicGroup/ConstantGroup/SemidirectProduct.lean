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

/-!
# Semidirect products with a finite constant group

Let `H` be a commutative Hopf algebra over `R`, and let a finite group `Γ` act on `H` by
automorphisms of bialgebras. This file constructs the action of the constant group scheme `Γ_R` on
the affine group scheme `Spec H`, and the semidirect product `Spec H ⋊ Γ_R`.

An element `γ` sends a point `n : H →ₐ[R] A` to `n ∘ ρ γ⁻¹`. A point of `Γ_R` in `A` is not always
an element of `Γ`, since the element can change from one component of `Spec A` to another. So the
action is defined by one algebra homomorphism `H → O(Γ_R) ⊗ H`. The axioms of an action are then
proved on the pieces of `Spec A` on which the point of `Γ_R` is constant.

The main example is the L-group of a reductive group over a field. There `Spec H` is the dual group,
and `Γ` is the Galois group of a finite extension through which the Galois action factors.

## Main definitions

* `TauCeti.ConstantGroup.actionAlgHom`: the algebra homomorphism of the action.
* `TauCeti.ConstantGroup.action`: the action of the constant group scheme.
* `TauCeti.ConstantGroup.semidirectProductCoordinateHopfAlgebra`:
  the coordinate Hopf algebra of the semidirect product.
* `TauCeti.ConstantGroup.semidirectProductAlgEquiv`: its coordinate algebra is the algebra of
  functions from `Γ` to `H`.

## Main results

* `TauCeti.ConstantGroup.action_act_eval`: an element of `Γ` acts by composition with the
  inverse automorphism.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace TauCeti.ConstantGroup

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ]

section AlgHom

variable {H : _root_.CommHopfAlgCat.{u} R} {A : Type u} [CommRing A] [Algebra R A]

variable [Group Γ]

/-- The algebra homomorphism of the action of a finite constant group on an affine group. As a
function on `Γ`, the image of `h` is `γ ↦ ρ γ⁻¹ h`. -/
def actionAlgHom (ρ : Γ →* Aut H) : H →ₐ[R] coordinateRing R Γ ⊗[R] H :=
  (tensorAlgEquiv R Γ H).symm.toAlgHom.comp
    (AlgHom.pi fun γ ↦ ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H))

/-- The algebra homomorphism of the action, as a function on `Γ`. -/
@[simp]
theorem tensorAlgEquiv_actionAlgHom (ρ : Γ →* Aut H) (h : H) (γ : Γ) :
    tensorAlgEquiv R Γ H (actionAlgHom ρ h) γ = (ρ γ⁻¹).asIso.hom.hom h := by
  simp [actionAlgHom]

/-- The action of a point of the constant group on a point of an affine group. -/
private def pointAct (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A) (n : H →ₐ[R] A) :
    H →ₐ[R] A :=
  (Algebra.TensorProduct.lift g n fun _ _ ↦ .all _ _).comp (actionAlgHom ρ)

private theorem comp_pointAct {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A) (n : H →ₐ[R] A) :
    φ.comp (pointAct ρ g n) = pointAct ρ (φ.comp g) (φ.comp n) := by
  rw [pointAct, pointAct, ← AlgHom.comp_assoc]
  congr 1
  exact Algebra.TensorProduct.comp_productMap g n φ

/-- A constant point acts by composition with an automorphism. -/
private theorem pointAct_eval (ρ : Γ →* Aut H) (γ : Γ) (n : H →ₐ[R] A) :
    pointAct ρ ((Algebra.ofId R A).comp (eval R Γ γ)) n =
      n.comp ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H) := by
  have key : Algebra.TensorProduct.lift ((Algebra.ofId R A).comp (eval R Γ γ)) n
      (fun _ _ ↦ .all _ _) = (n.comp (Pi.evalAlgHom R (fun _ ↦ H) γ)).comp
        (tensorAlgEquiv R Γ H).toAlgHom := by
    ext x <;> simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  ext h
  rw [pointAct, key]
  simp

private theorem pointAct_one (ρ : Γ →* Aut H) (n : H →ₐ[R] A) :
    pointAct ρ (1 : WithConv (coordinateRing R Γ →ₐ[R] A)).ofConv n = n := by
  have h : (1 : WithConv (coordinateRing R Γ →ₐ[R] A)).ofConv =
      (Algebra.ofId R A).comp (eval R Γ 1) := by
    rw [eval_one_eq_counitAlgHom, AlgHom.convOne_def, ofConv_toConv]
  rw [h, pointAct_eval]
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
  have hmul : (ψ.comp φ).comp (g * g').ofConv = (Algebra.ofId R C).comp (eval R Γ (a * b)) := by
    rw [AlgHom.comp_convMul_distrib, ha', hb']
    have h := map_mul (toPoints R Γ) a b
    simpa only [toPoints_apply, AlgHom.comp_convMul_distrib, ofConv_toConv] using
      congrArg (fun p ↦ (Algebra.ofId R C).comp p.ofConv) h.symm
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, comp_pointAct, comp_pointAct, comp_pointAct, hmul,
    ha', hb', pointAct_eval, pointAct_eval, pointAct_eval]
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
    (CartesianMonoidalCategory.lift g n ≫ (CommAlgCat.ofHom (actionAlgHom ρ)).op :
      X ⟶ CommHopfAlgCat.grpObj H).unop.hom = pointAct ρ g.unop.hom n.unop.hom := by
  rw [unop_comp, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom, pointAct]
  simp

/-- **The action of a finite constant group scheme.** An action of a finite group `Γ` on a
commutative Hopf algebra `H` gives an action of the constant group scheme of `Γ` on the affine group
scheme of `H`. -/
def action (ρ : Γ →* Aut H) :
    GrpObj.Action (CommHopfAlgCat.grpObj (.of R (coordinateRing R Γ)))
      (CommHopfAlgCat.grpObj H) where
  hom := (CommAlgCat.ofHom (actionAlgHom ρ)).op
  one_act X n := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp,
      _root_.CommHopfAlgCat.grpObj_one_unop_hom, pointAct_one]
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

/-- The action morphism is dual to the action on coordinate rings. -/
@[simp]
theorem action_hom (ρ : Γ →* Aut H) :
    (action ρ).hom = (CommAlgCat.ofHom (actionAlgHom ρ)).op := by
  simp [action]

/-- **The action of an element.** On points, an element `γ` of `Γ` acts by composition with the
automorphism of `γ⁻¹`. -/
theorem action_act_eval (ρ : Γ →* Aut H) (A : CommAlgCat.{u} R) (γ : Γ)
    (n : HopfAlgebra.points (R := R) (H := H) A) :
    CommHopfAlgCat.grpObjPointsMulEquiv H (op A) ((action ρ).act
        ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ)) (op A)).symm
          (toConv ((Algebra.ofId R A).comp (eval R Γ γ))))
        ((CommHopfAlgCat.grpObjPointsMulEquiv H (op A)).symm n)) =
      BialgHom.mapDomain (ρ γ⁻¹).asIso.hom.hom n := by
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_apply, CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply, BialgHom.mapDomain_apply, GrpObj.Action.act_def]
  exact congrArg toConv (pointAct_eval ρ γ n.ofConv)

/-- The coordinate Hopf algebra of the semidirect product of the affine group scheme of `H` with a
finite constant group scheme. -/
abbrev semidirectProductCoordinateHopfAlgebra (ρ : Γ →* Aut H) : _root_.CommHopfAlgCat.{u} R :=
  (action ρ).coordinateHopfAlgebra

/-- The coordinate algebra of the semidirect product with a finite constant group is the algebra of
functions from the group to `H`. -/
def semidirectProductAlgEquiv (ρ : Γ →* Aut H) :
    semidirectProductCoordinateHopfAlgebra ρ ≃ₐ[R] (Γ → H) :=
  (action ρ).coordinateAlgEquiv.trans (tensorFunctionAlgEquiv R R H Γ)

/-- On a pure tensor, the function of `semidirectProductAlgEquiv` is a product of values. -/
@[simp]
theorem semidirectProductAlgEquiv_coordinateAlgEquiv_symm_tmul (ρ : Γ →* Aut H) (h : H)
    (f : coordinateRing R Γ) (γ : Γ) :
    dsimp% (semidirectProductAlgEquiv ρ ((action ρ).coordinateAlgEquiv.symm (h ⊗ₜ f)) γ =
      functionAlgEquiv R Γ f γ • h) := by
  simp [semidirectProductAlgEquiv]

/-- The point with components `n` and `γ` evaluates a function by applying `n` to its
`γ`-component. -/
theorem semidirectProductAlgEquiv_eval (ρ : Γ →* Aut H) {A : Type u} [CommRing A] [Algebra R A]
    (n : H →ₐ[R] A) (γ : Γ) (x : semidirectProductCoordinateHopfAlgebra ρ) :
    Algebra.TensorProduct.lift n ((Algebra.ofId R A).comp (eval R Γ γ)) (fun _ _ ↦ .all _ _)
      ((action ρ).coordinateAlgEquiv x) = n (semidirectProductAlgEquiv ρ x γ) := by
  have key : Algebra.TensorProduct.lift n ((Algebra.ofId R A).comp (eval R Γ γ))
      (fun _ _ ↦ .all _ _) = (n.comp (Pi.evalAlgHom R (fun _ ↦ H) γ)).comp
        (tensorFunctionAlgEquiv R R H Γ).toAlgHom := by
    ext y <;> simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rw [key]
  rfl

end

end TauCeti.ConstantGroup
