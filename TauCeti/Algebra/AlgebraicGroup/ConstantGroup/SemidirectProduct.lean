/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.TensorProduct.Pi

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
* `TauCeti.ConstantGroup.semidirectProduct`: the coordinate Hopf algebra of the semidirect product.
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

/-- The tensor product with the coordinate ring of a finite constant group is an algebra of
functions. -/
def tensorAlgEquiv (R Γ H : Type u) [CommRing R] [Finite Γ] [CommRing H] [Algebra R H] :
    coordinateRing R Γ ⊗[R] H ≃ₐ[R] (Γ → H) := by
  classical
  exact let := Fintype.ofFinite Γ
    (Algebra.TensorProduct.comm R _ _).trans
      ((Algebra.TensorProduct.congr .refl (functionAlgEquiv R Γ)).trans
        (Algebra.TensorProduct.piScalarRight R R H Γ))

@[simp]
theorem tensorAlgEquiv_tmul (f : coordinateRing R Γ) (h : H) (γ : Γ) :
    tensorAlgEquiv R Γ H (f ⊗ₜ h) γ = functionAlgEquiv R Γ f γ • h := by
  simp [tensorAlgEquiv]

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
  ext <;> simp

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

omit [Group Γ] in
/-- Two homomorphisms to `A` are equal if they are equal on each piece of `A` on which a given point
of the constant group is constant. -/
private theorem algHom_ext_of_pieces (g : coordinateRing R Γ →ₐ[R] A) {f f' : H →ₐ[R] A}
    (hf : ∀ (B : Type u) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (γ : Γ),
      φ.comp g = (Algebra.ofId R B).comp (eval R Γ γ) → φ.comp f = φ.comp f') : f = f' := by
  classical
  have := Fintype.ofFinite Γ
  have hsum : ∑ γ, g (delta R Γ γ) = 1 := by
    rw [← map_sum]
    convert map_one g
    apply (functionAlgEquiv R Γ).injective
    simpa using Finset.univ_sum_single (1 : Γ → R)
  have hmul (γ : Γ) (x : coordinateRing R Γ) :
      (g x - algebraMap R A (eval R Γ γ x)) * g (delta R Γ γ) = 0 := by
    rw [← g.commutes, ← map_sub, ← map_mul]
    convert map_zero g
    apply (functionAlgEquiv R Γ).injective
    ext γ'
    rcases eq_or_ne γ' γ with rfl | h <;> simp [*]
  ext h
  have hpiece (γ : Γ) : (f h - f' h) * g (delta R Γ γ) = 0 := by
    let I := Ideal.span {1 - g (delta R Γ γ)}
    have hI := hf (A ⧸ I) (Ideal.Quotient.mkₐ R I) γ ?_
    · have hh : f h - f' h ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun hI h)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hh
      have hid : g (delta R Γ γ) * g (delta R Γ γ) = g (delta R Γ γ) := by
        rw [← map_mul]
        congr 1
        apply (functionAlgEquiv R Γ).injective
        ext γ'
        rcases eq_or_ne γ' γ with rfl | h <;> simp [*]
      linear_combination -(g (delta R Γ γ)) * hc - c * hid
    · ext x
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr
        ⟨g x - algebraMap R A (eval R Γ γ x), ?_⟩)
      exact (by linear_combination -(hmul γ x) :
        (g x - algebraMap R A (eval R Γ γ x)) * (1 - g (delta R Γ γ)) =
          g x - algebraMap R A (eval R Γ γ x))
  rw [← sub_eq_zero, ← mul_one (f h - f' h), ← hsum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun γ _ ↦ hpiece γ

private theorem pointAct_one (ρ : Γ →* Aut H) (n : H →ₐ[R] A) :
    pointAct ρ (1 : WithConv (coordinateRing R Γ →ₐ[R] A)).ofConv n = n := by
  have h : (1 : WithConv (coordinateRing R Γ →ₐ[R] A)).ofConv =
      (Algebra.ofId R A).comp (eval R Γ 1) := by
    rw [eval_one_eq_counitAlgHom]
    rfl
  rw [h, pointAct_eval]
  ext x
  simp

private theorem pointAct_mul (ρ : Γ →* Aut H) (g g' : WithConv (coordinateRing R Γ →ₐ[R] A))
    (n : H →ₐ[R] A) :
    pointAct ρ (g * g').ofConv n = pointAct ρ g.ofConv (pointAct ρ g'.ofConv n) := by
  refine algHom_ext_of_pieces g.ofConv fun B _ _ φ a ha ↦ ?_
  refine algHom_ext_of_pieces (φ.comp g'.ofConv) fun C _ _ ψ b hb ↦ ?_
  have hmul : (ψ.comp φ).comp (g * g').ofConv = (Algebra.ofId R C).comp (eval R Γ (a * b)) := by
    have h := congr(($(map_mul (AlgHom.mapValue (H := coordinateRing R Γ) (ψ.comp φ)) g g')).ofConv)
    have hg : AlgHom.mapValue (ψ.comp φ) g = AlgHom.mapValue (Algebra.ofId R C) (toPoints R Γ a) :=
      ofConv_injective (by simp [AlgHom.comp_assoc, ha, ← AlgHom.comp_assoc ψ])
    have hg' : AlgHom.mapValue (ψ.comp φ) g' =
        AlgHom.mapValue (Algebra.ofId R C) (toPoints R Γ b) :=
      ofConv_injective (by simp [AlgHom.comp_assoc, hb])
    rw [hg, hg', ← map_mul, ← map_mul] at h
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, toPoints_apply] using h
  have ha' : (ψ.comp φ).comp g.ofConv = (Algebra.ofId R C).comp (eval R Γ a) := by
    rw [AlgHom.comp_assoc, ha, ← AlgHom.comp_assoc]
    congr 1
    ext
  have hb' : (ψ.comp φ).comp g'.ofConv = (Algebra.ofId R C).comp (eval R Γ b) := by
    rw [AlgHom.comp_assoc, hb]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, comp_pointAct, comp_pointAct, comp_pointAct, hmul,
    ha', hb', pointAct_eval, pointAct_eval, pointAct_eval]
  ext x
  simp

private theorem pointAct_convMul (ρ : Γ →* Aut H) (g : coordinateRing R Γ →ₐ[R] A)
    (n m : WithConv (H →ₐ[R] A)) :
    pointAct ρ g (n * m).ofConv =
      (toConv (pointAct ρ g n.ofConv) * toConv (pointAct ρ g m.ofConv)).ofConv := by
  refine algHom_ext_of_pieces g fun B _ _ φ γ hγ ↦ ?_
  have h₁ := congr(($(map_mul (AlgHom.mapValue (H := H) φ) n m)).ofConv)
  have h₂ := congr(($(map_mul (AlgHom.mapValue (H := H) φ) (toConv (pointAct ρ g n.ofConv))
    (toConv (pointAct ρ g m.ofConv)))).ofConv)
  simp only [AlgHom.mapValue_apply, ofConv_toConv] at h₁ h₂
  rw [h₂, comp_pointAct, comp_pointAct, comp_pointAct, hγ, pointAct_eval, pointAct_eval,
    pointAct_eval, h₁]
  have h₃ := congr(($(map_mul (BialgHom.mapDomain (A := B) (ρ γ⁻¹).asIso.hom.hom)
    (toConv (φ.comp n.ofConv)) (toConv (φ.comp m.ofConv)))).ofConv)
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using h₃

end AlgHom

variable [Group Γ] {H : _root_.CommHopfAlgCat.{u} R}

private theorem unop_hom_one (K : _root_.CommHopfAlgCat.{u} R) (X : (CommAlgCat.{u} R)ᵒᵖ) :
    (1 : X ⟶ CommHopfAlgCat.grpObj K).unop.hom = (1 : WithConv (K →ₐ[R] X.unop)).ofConv :=
  toConv_injective ((CommHopfAlgCat.grpObjPointsMulEquiv_apply K X 1).symm.trans
    (map_one (CommHopfAlgCat.grpObjPointsMulEquiv K X)))

private theorem unop_hom_mul {K : _root_.CommHopfAlgCat.{u} R} {X : (CommAlgCat.{u} R)ᵒᵖ}
    (f g : X ⟶ CommHopfAlgCat.grpObj K) :
    (f * g).unop.hom = (toConv f.unop.hom * toConv g.unop.hom).ofConv := by
  have h := map_mul (CommHopfAlgCat.grpObjPointsMulEquiv K X) f g
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_apply K X f,
    CommHopfAlgCat.grpObjPointsMulEquiv_apply K X g] at h
  exact toConv_injective ((CommHopfAlgCat.grpObjPointsMulEquiv_apply K X (f * g)).symm.trans h)

private theorem unop_hom_lift_comp (ρ : Γ →* Aut H) {X : (CommAlgCat.{u} R)ᵒᵖ}
    (g : X ⟶ CommHopfAlgCat.grpObj (.of R (coordinateRing R Γ)))
    (n : X ⟶ CommHopfAlgCat.grpObj H) :
    (CartesianMonoidalCategory.lift g n ≫ (CommAlgCat.ofHom (actionAlgHom ρ)).op :
      X ⟶ CommHopfAlgCat.grpObj H).unop.hom = pointAct ρ g.unop.hom n.unop.hom :=
  rfl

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
    rw [unop_hom_lift_comp, unop_hom_one, pointAct_one]
  mul_act X g g' n := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp, unop_hom_lift_comp, unop_hom_lift_comp, unop_hom_mul, pointAct_mul]
  act_mul X g n m := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [unop_hom_lift_comp, unop_hom_mul, pointAct_convMul, unop_hom_mul, unop_hom_lift_comp,
      unop_hom_lift_comp]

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
abbrev semidirectProduct (ρ : Γ →* Aut H) : _root_.CommHopfAlgCat.{u} R :=
  (action ρ).coordinateHopfAlgebra

/-- The coordinate algebra of the semidirect product with a finite constant group is the algebra of
functions from the group to `H`. -/
def semidirectProductAlgEquiv (ρ : Γ →* Aut H) : semidirectProduct ρ ≃ₐ[R] (Γ → H) :=
  (action ρ).coordinateAlgEquiv.trans
    ((Algebra.TensorProduct.comm R H (coordinateRing R Γ)).trans (tensorAlgEquiv R Γ H))

/-- On a pure tensor, the function of `semidirectProductAlgEquiv` is a product of values. -/
theorem semidirectProductAlgEquiv_coordinateAlgEquiv_symm_tmul (ρ : Γ →* Aut H) (h : H)
    (f : coordinateRing R Γ) (γ : Γ) :
    semidirectProductAlgEquiv ρ ((action ρ).coordinateAlgEquiv.symm (h ⊗ₜ f)) γ =
      functionAlgEquiv R Γ f γ • h := by
  simp [semidirectProductAlgEquiv]

end

end TauCeti.ConstantGroup
