/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic

/-!
# Comodule algebras and natural actions on points

Let `H` be a commutative bialgebra and `A` a commutative algebra over `R`. A right `H`-comodule
algebra structure on `A` is a right action of the affine monoid scheme `G = Spec H` on
`X = Spec A`. This file proves the corresponding Yoneda statement: such a structure is the same as a
right action of the monoid `G(S)` on the set `X(S)` for every commutative `R`-algebra `S`, natural
in `S`. A function on `X` is a coinvariant exactly when it is constant under all these actions.

This is the way to construct the coaction of a group on a scheme which is given by its functor of
points. The main example is the space of `1`-cocycles of a discrete group with values in `G`, with
the action of `G` by change of gauge.

## Main definitions

* `TauCeti.ComoduleAlgebra.pointAct`: the action of `G(S)` on `X(S)` for a comodule algebra.
* `TauCeti.ComoduleAlgebra.NaturalAction`: a natural right action of `G(S)` on `X(S)`.
* `TauCeti.ComoduleAlgebra.NaturalAction.toComoduleAlgebra`: its comodule algebra.
* `TauCeti.ComoduleAlgebra.equivNaturalAction`: the two notions are equivalent.

## Main results

* `TauCeti.ComoduleAlgebra.mem_coinvariants_iff_forall_pointAct`: the coinvariants are the
  functions which are invariant on points with values in every commutative algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 4.e.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

universe v w

section PointAct

variable {R H A S T : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]

/-! The next three lemmas evaluate a point `p` of `Spec A` and points of `Spec H` on the two sides
of the comodule axioms. -/

private theorem lift_comp_lTensor_counit (p : A →ₐ[R] S) :
    (Algebra.TensorProduct.lift p (Algebra.ofId R S) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        Coalgebra.counit.lTensor A =
      (Algebra.TensorProduct.lift p (1 : WithConv (H →ₐ[R] S)).ofConv
        fun _ _ ↦ .all _ _).toLinearMap :=
  TensorProduct.ext' fun a x ↦ by simp [AlgHom.convOne_def]

private theorem lift_comp_lTensor_comul (p : A →ₐ[R] S) (g h : WithConv (H →ₐ[R] S)) :
    (Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift g.ofConv h.ofConv
        fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        Coalgebra.comul.lTensor A =
      (Algebra.TensorProduct.lift p (g * h).ofConv fun _ _ ↦ .all _ _).toLinearMap :=
  TensorProduct.ext' fun a x ↦ by simp [AlgHom.convMul_apply]

private theorem lift_comp_assoc_comp_rTensor (p : A →ₐ[R] S) (g h : H →ₐ[R] S)
    (c : A →ₐ[R] A ⊗[R] H) :
    (Algebra.TensorProduct.lift p
        (Algebra.TensorProduct.lift g h fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (TensorProduct.assoc R A H H).toLinearMap ∘ₗ c.toLinearMap.rTensor H =
      (Algebra.TensorProduct.lift ((Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _).comp c) h
        fun _ _ ↦ .all _ _).toLinearMap := by
  have h1 : (Algebra.TensorProduct.lift p
      (Algebra.TensorProduct.lift g h fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        (TensorProduct.assoc R A H H).toLinearMap =
      (Algebra.TensorProduct.lift (Algebra.TensorProduct.lift p g fun _ _ ↦ .all _ _) h
        fun _ _ ↦ .all _ _).toLinearMap :=
    TensorProduct.ext_threefold fun a x y ↦ by simp [mul_assoc]
  rw [← LinearMap.comp_assoc, h1]
  exact TensorProduct.ext' fun a x ↦ by simp

variable [ComoduleAlgebra R H A]

/-- The right action of a point `g` of `Spec H` on a point `p` of `Spec A`, for a comodule algebra
`A`: the function `a` takes the value `∑ p a₀ * g a₁` at `p · g`. -/
noncomputable def pointAct (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) : A →ₐ[R] S :=
  (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp (coactAlgHom R H A)

theorem pointAct_apply (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) (a : A) :
    pointAct p g a =
      Algebra.TensorProduct.lift p g.ofConv (fun _ _ ↦ .all _ _) (coact (R := R) (C := H) a) := by
  rw [pointAct, AlgHom.comp_apply, coactAlgHom_apply]

/-- The action on points is natural in the algebra of values. -/
theorem comp_pointAct (φ : S →ₐ[R] T) (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    φ.comp (pointAct p g) = pointAct (φ.comp p) (AlgHom.mapValue φ g) := by
  rw [pointAct, pointAct, ← AlgHom.comp_assoc]
  congr 1
  ext <;> simp

@[simp]
theorem pointAct_one (p : A →ₐ[R] S) : pointAct p (1 : WithConv (H →ₐ[R] S)) = p := by
  ext a
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_counit (H := H) p) (coact a)
  rw [LinearMap.comp_apply, Comodule.lTensor_counit_coact] at h1
  rw [pointAct_apply]
  exact h1.symm.trans (by simp)

theorem pointAct_mul (p : A →ₐ[R] S) (g h : WithConv (H →ₐ[R] S)) :
    pointAct p (g * h) = pointAct (pointAct p g) h := by
  ext a
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_comul p g h) (coact a)
  have h2 := LinearMap.congr_fun
    (lift_comp_assoc_comp_rTensor p g.ofConv h.ofConv (coactAlgHom R H A)) (coact a)
  have hc := congrArg (Algebra.TensorProduct.lift p
    (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _)
    (LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := A)) a)
  rw [toLinearMap_coactAlgHom] at h2
  rw [pointAct_apply, pointAct_apply]
  exact h1.symm.trans (hc.symm.trans h2)

end PointAct

variable (R : Type*) (H : Type v) (A : Type w) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]

variable {R H A} in
/-- The coaction is the action of the universal point of `Spec H` on the universal point of
`Spec A`. -/
theorem pointAct_includeLeft_includeRight [ComoduleAlgebra R H A] :
    pointAct (includeLeft : A →ₐ[R] A ⊗[R] H) (toConv includeRight) = coactAlgHom R H A := by
  simp only [pointAct, Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_comp]

/-- **Coinvariants are the invariant functions on points.** -/
theorem mem_coinvariants_iff_forall_pointAct [ComoduleAlgebra R H A] {a : A} :
    a ∈ coinvariants R H A ↔
      ∀ (S : Type max v w) [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
        (g : WithConv (H →ₐ[R] S)), pointAct p g a = p a := by
  rw [mem_coinvariants]
  refine ⟨fun h S _ _ p g ↦ by rw [pointAct_apply, h]; simp, fun h ↦ ?_⟩
  have h := h (A ⊗[R] H) includeLeft (toConv includeRight)
  rwa [pointAct_includeLeft_includeRight, coactAlgHom_apply] at h

/-- A **natural right action** of the affine monoid scheme `Spec H` on `Spec A`: an action of the
monoid of `S`-points of `Spec H` on the set of `S`-points of `Spec A` for every commutative
`R`-algebra `S`, natural in `S`. -/
@[ext]
structure NaturalAction where
  /-- The action `p · g` on points with values in `S`. -/
  act {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
    (g : WithConv (H →ₐ[R] S)) : A →ₐ[R] S
  /-- The unit acts as the identity. -/
  act_one {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S) : act p 1 = p
  /-- A product acts as the composite. -/
  act_mul {S : Type max v w} [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S)
    (g h : WithConv (H →ₐ[R] S)) : act p (g * h) = act (act p g) h
  /-- The action is natural in the algebra of values. -/
  comp_act {S T : Type max v w} [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]
    (φ : S →ₐ[R] T) (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    φ.comp (act p g) = act (φ.comp p) (AlgHom.mapValue φ g)

namespace NaturalAction

variable {R H A} (α : NaturalAction R H A)

/-- The coaction of a natural action: the universal point of `Spec H` acts on the universal point
of `Spec A`. -/
noncomputable def coactAlgHom : A →ₐ[R] A ⊗[R] H :=
  α.act includeLeft (toConv includeRight)

theorem coactAlgHom_def : α.coactAlgHom = α.act includeLeft (toConv includeRight) :=
  (rfl)

/-- A natural action is determined by its coaction. -/
theorem act_eq_lift_comp_coactAlgHom {S : Type max v w} [CommSemiring S] [Algebra R S]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    α.act p g =
      (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp α.coactAlgHom := by
  rw [coactAlgHom, α.comp_act, AlgHom.mapValue_apply, ofConv_toConv]
  congr 1
  · ext; simp
  · apply ofConv_injective
    ext; simp

private theorem lTensor_counit_coactAlgHom :
    Coalgebra.counit.lTensor A ∘ₗ α.coactAlgHom.toLinearMap = (TensorProduct.mk R A R).flip 1 := by
  ext a
  have h := AlgHom.congr_fun (α.act_one (includeLeft : A →ₐ[R] A ⊗[R] H)) a
  rw [act_eq_lift_comp_coactAlgHom, AlgHom.comp_apply] at h
  have h1 := LinearMap.congr_fun
    (lift_comp_lTensor_counit (H := H) (includeLeft : A →ₐ[R] A ⊗[R] H)) (α.coactAlgHom a)
  have h2 : Coalgebra.counit.lTensor A ∘ₗ (Algebra.TensorProduct.lift
      (includeLeft : A →ₐ[R] A ⊗[R] H) (Algebra.ofId R _) fun _ _ ↦ .all _ _).toLinearMap = .id :=
    TensorProduct.ext' fun a r ↦ by
      simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← TensorProduct.tmul_smul]
  have h3 := LinearMap.congr_fun h2 (Coalgebra.counit.lTensor A (α.coactAlgHom a))
  exact h3.symm.trans ((congrArg (Coalgebra.counit.lTensor A) (h1.trans h)).trans (by simp))

private theorem coassoc_coactAlgHom :
    TensorProduct.assoc R A H H ∘ₗ α.coactAlgHom.toLinearMap.rTensor H ∘ₗ
        α.coactAlgHom.toLinearMap =
      Coalgebra.comul.lTensor A ∘ₗ α.coactAlgHom.toLinearMap := by
  ext a
  -- Two points of `Spec H` and one of `Spec A` with values in `A ⊗ (H ⊗ H)`.
  let p : A →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeLeft
  let g : H →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeRight.comp includeLeft
  let g' : H →ₐ[R] A ⊗[R] (H ⊗[R] H) := includeRight.comp includeRight
  have h := AlgHom.congr_fun (α.act_mul p (toConv g) (toConv g')) a
  rw [act_eq_lift_comp_coactAlgHom, act_eq_lift_comp_coactAlgHom, act_eq_lift_comp_coactAlgHom] at h
  have h1 := LinearMap.congr_fun (lift_comp_lTensor_comul p (toConv g) (toConv g'))
    (α.coactAlgHom a)
  have h2 := LinearMap.congr_fun (lift_comp_assoc_comp_rTensor p g g' α.coactAlgHom)
    (α.coactAlgHom a)
  have hid : Algebra.TensorProduct.lift p (Algebra.TensorProduct.lift g g' fun _ _ ↦ .all _ _)
      (fun _ _ ↦ .all _ _) = AlgHom.id R _ := by
    ext <;> simp [p, g, g']
  have h3 := h2.trans (h.symm.trans h1.symm)
  exact (AlgHom.congr_fun hid _).symm.trans (h3.trans (AlgHom.congr_fun hid _))

/-- The comodule algebra of a natural right action on points. -/
@[instance_reducible]
noncomputable def toComoduleAlgebra : ComoduleAlgebra R H A where
  coact := α.coactAlgHom.toLinearMap
  coassoc := by exact α.coassoc_coactAlgHom
  lTensor_counit_comp_coact := by exact α.lTensor_counit_coactAlgHom
  coact_one := map_one α.coactAlgHom
  coact_mul := map_mul α.coactAlgHom

@[simp]
theorem coactAlgHom_toComoduleAlgebra :
    letI := α.toComoduleAlgebra
    ComoduleAlgebra.coactAlgHom R H A = α.coactAlgHom :=
  letI := α.toComoduleAlgebra
  AlgHom.ext fun a ↦ ComoduleAlgebra.coactAlgHom_apply a

/-- The comodule algebra of a natural action gives back the action. -/
@[simp]
theorem pointAct_toComoduleAlgebra {S : Type max v w} [CommSemiring S] [Algebra R S]
    (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    letI := α.toComoduleAlgebra
    pointAct p g = α.act p g := by
  let := α.toComoduleAlgebra
  rw [pointAct, coactAlgHom_toComoduleAlgebra, act_eq_lift_comp_coactAlgHom]

end NaturalAction

/-- **Comodule algebra structures are natural actions on points.** -/
noncomputable def equivNaturalAction : ComoduleAlgebra R H A ≃ NaturalAction R H A where
  toFun _ :=
    { act := pointAct
      act_one := pointAct_one
      act_mul := pointAct_mul
      comp_act := comp_pointAct }
  invFun α := α.toComoduleAlgebra
  left_inv c := by
    refine ComoduleAlgebra.ext (Comodule.ext (LinearMap.ext fun a ↦ ?_))
    exact (AlgHom.congr_fun (pointAct_includeLeft_includeRight (R := R) (H := H) (A := A)) a).trans
      (coactAlgHom_apply a)
  right_inv α := NaturalAction.ext <| by
    funext S _ _ p g
    exact α.pointAct_toComoduleAlgebra p g

@[simp]
theorem equivNaturalAction_apply_act (c : ComoduleAlgebra R H A) {S : Type max v w}
    [CommSemiring S] [Algebra R S] (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    (equivNaturalAction R H A c).act p g = pointAct p g :=
  (rfl)

@[simp]
theorem equivNaturalAction_symm_apply (α : NaturalAction R H A) :
    (equivNaturalAction R H A).symm α = α.toComoduleAlgebra :=
  (rfl)

end TauCeti.ComoduleAlgebra
