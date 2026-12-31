/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
public import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing
import TauCeti.GroupTheory.CrossedCocycle.Restriction.Coaction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.Category.CommAlgCat.IndexedTensorProduct

/-!
# Twisted conjugation on tuples

For an action of a monoid `Q` on the points of `Spec H`, a homomorphism from a free group
to `Q` specifies the components of a tuple in the semidirect product. The crossed cocycles
are determined by their values on the generators. This gives conjugation on these tuples
and its compatibility with reindexing.

## Main results

* `TauCeti.InvariantWordAlgebra.tupleAction` is the action by simultaneous conjugation.
* `TauCeti.InvariantWordAlgebra.tupleAction_act_tupleEval` computes the action on points.
* `TauCeti.InvariantWordAlgebra.coact_fiberwiseMul` gives compatibility with reindexing.
* `TauCeti.InvariantWordAlgebra.pointAct_tupleEval` computes the induced point action.
* `TauCeti.InvariantWordAlgebra.pointAct_inv_tupleEval_eq_iff` describes its fixed points.
-/


public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.ComoduleAlgebra WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.InvariantWordAlgebra

/-- The functor of points of `Spec H`. -/
local notation "𝐏[" K ", " C "]" => HopfAlgebra.pointsFunctor (R := K) (H := C)

noncomputable section

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

variable {Q : Type v} [Monoid Q] (φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x))

/-- The tensor power of `H` corepresents the crossed cocycles of the free group, through their
values on the generators. -/
def cocycleCorepresentableBy [Finite ι] (θ : FreeGroup ι →* Q) :
    (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (φ R).comp θ)
      fun _ _ f γ x ↦ hφ f (θ γ) x).CorepresentableBy (CommAlgCat.of k (⨂[k] _ : ι, H)) :=
  crossedCocycleFunctor.corepresentableByCofan _ (fun R ↦ (φ R).comp θ)
    (fun _ _ f γ x ↦ hφ f (θ γ) x) (pointsCorepresentableBy H)
    (CommAlgCat.tensorCofan fun _ : ι ↦ .of k H) (CommAlgCat.isColimitTensorCofan _)

/-- The cocycle classified by `f` evaluates on the generator `i` by restriction to factor `i`. -/
@[simp]
theorem cocycleCorepresentableBy_homEquiv_apply_of [Finite ι] (θ : FreeGroup ι →* Q)
    {S : CommAlgCat.{u} k} (f : CommAlgCat.of k (⨂[k] _ : ι, H) ⟶ S) (i : ι) :
    DFunLike.coe (F := CrossedCocycle ((φ S).comp θ))
        ((cocycleCorepresentableBy φ hφ θ).homEquiv f) (FreeGroup.of i) =
      toConv (f.hom.comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ H) i)) := by
  rw [cocycleCorepresentableBy, crossedCocycleFunctor.corepresentableByCofan_homEquiv_apply_of,
    CommAlgCat.tensorCofan_inj, pointsCorepresentableBy_homEquiv]
  -- The point functor has underlying type `WithConv (H →ₐ[k] S)` by definition.
  -- The composite has underlying map `f.hom.comp (PiTensorProduct.singleAlgHom i)`
  -- by definition (`CommAlgCat.hom_comp` and `CommAlgCat.hom_ofHom`).
  exact pointsHomEquiv_apply H (CommAlgCat.ofHom
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ H) i) ≫ f)

/-- The point of the crossed cocycle with the values `x` on the generators is the evaluation at
`x`. -/
@[simp]
theorem cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup [Fintype ι] (θ : FreeGroup ι →* Q)
    (S : CommAlgCat.{u} k) (x : ι → 𝐏[k, H].obj S) :
    ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S)).symm
        (CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x) =
      CommAlgCat.ofHom (tupleEval (S := S) x) := by
  -- The value of the cocycle functor at S is definitionally the type of crossed cocycles.
  apply (Equiv.symm_apply_eq ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S))).mpr
  apply CrossedCocycle.ext_freeGroup
  intro i
  rw [CrossedCocycle.ofFreeGroup_of, cocycleCorepresentableBy_homEquiv_apply_of,
    CommAlgCat.hom_ofHom]
  -- Rebundling `(x i).ofConv` gives `x i` by definition (`WithConv.toConv_ofConv`).
  exact (congrArg toConv (tupleEval_comp_singleAlgHom (O := k) (C := H) (S := S) x i)).symm

/-- The action of `Spec H` on finite tuples of points by simultaneous conjugation in the semidirect
product with `Q`, on the component of `θ`. -/
@[expose] def tupleAction [Finite ι] (θ : FreeGroup ι →* Q) :
    NaturalAction k H (⨂[k] _ : ι, H) :=
  crossedCocycleFunctor.gaugeAction 𝐏[k, H] φ hφ (𝟙 _) θ (cocycleCorepresentableBy φ hφ θ)

/-- The point `g` moves the tuple `x` to the conjugate of `x` by `g⁻¹` in the semidirect product. -/
@[simp]
theorem tupleAction_act_tupleEval [Fintype ι] (θ : FreeGroup ι →* Q)
    (S : CommAlgCat.{u} k) (x : ι → 𝐏[k, H].obj S) (g : 𝐏[k, H].obj S) :
    (tupleAction φ hφ θ).act (tupleEval x) g =
      tupleEval fun i ↦ g⁻¹ * x i * (φ S (θ (FreeGroup.of i)) g⁻¹)⁻¹ := by
  have h := crossedCocycleFunctor.gaugeAction_act_homEquiv_symm 𝐏[k, H] φ hφ (𝟙 _) θ
    (cocycleCorepresentableBy φ hφ θ) (S := S)
    (CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x) g
  have h' : g⁻¹ • CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x =
      CrossedCocycle.ofFreeGroup (α := (φ S).comp θ)
        fun i ↦ g⁻¹ * x i * (φ S (θ (FreeGroup.of i)) g⁻¹)⁻¹ :=
    CrossedCocycle.smul_ofFreeGroup _ _
  have e₁ := congrArg CommAlgCat.Hom.hom
    (cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup φ hφ θ S x)
  have e₂ := congrArg CommAlgCat.Hom.hom ((congrArg
    ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S)).symm h').trans
      (cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup φ hφ θ S _))
  rw [NatTrans.id_app, GrpCat.hom_id, MonoidHom.id_apply] at h
  rw [CommAlgCat.hom_ofHom] at e₁ e₂
  rw [tupleAction, ← e₁, ← e₂]
  exact h

/-- Reindexing tuple coordinates is restriction of free cocycles along the induced map. -/
theorem fiberwiseMul_eq_comapHom [Finite ι] [Fintype κ] (g : κ → ι) {θ : FreeGroup κ →* Q}
    {θ' : FreeGroup ι →* Q} (h : θ'.comp (FreeGroup.map g) = θ) :
    PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g =
      (crossedCocycleFunctor.comapHom (cocycleCorepresentableBy φ hφ θ)
        (cocycleCorepresentableBy φ hφ θ') (FreeGroup.map g)
        fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom := by
  refine PiTensorProduct.algHom_ext fun j ↦ AlgHom.ext fun x ↦ ?_
  have he := crossedCocycleFunctor.comapHom_hom_homEquiv_id_apply
    (cocycleCorepresentableBy φ hφ θ) (cocycleCorepresentableBy φ hφ θ') (FreeGroup.map g)
    (fun _ ↦ by rw [MonoidHom.comp_assoc, h]) (FreeGroup.of j) x
  rw [FreeGroup.map.of, cocycleCorepresentableBy_homEquiv_apply_of,
    cocycleCorepresentableBy_homEquiv_apply_of] at he
  -- In `he`, `ofConv` cancels `toConv`. Each identity morphism has underlying map
  -- `AlgHom.id`, so its composite with a factor inclusion is that inclusion by definition.
  exact (PiTensorProduct.fiberwiseMul_singleAlgHom (R := k) (A := fun _ : ι ↦ H) g j x).trans
    he.symm

/-- The reindexing of the coordinates of tuples commutes with the actions by conjugation. -/
theorem coact_fiberwiseMul [Finite ι] [Fintype κ] (g : κ → ι) {θ : FreeGroup κ →* Q}
    {θ' : FreeGroup ι →* Q} (h : ∀ i, θ' (.of (g i)) = θ (.of i)) (a : ⨂[k] _ : κ, H) :
    letI := (tupleAction φ hφ θ).toComoduleAlgebra
    letI := (tupleAction φ hφ θ').toComoduleAlgebra
    Comodule.coact (R := k) (C := H)
        (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g a) =
      Algebra.TensorProduct.map (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
  have he : θ'.comp (FreeGroup.map g) = θ := by
    apply FreeGroup.ext_hom
    intro j
    simpa using h j
  rw [fiberwiseMul_eq_comapHom φ hφ g he]
  exact crossedCocycleFunctor.coact_comapHom_apply 𝐏[k, H] φ hφ (𝟙 _)
    (cocycleCorepresentableBy φ hφ θ) (cocycleCorepresentableBy φ hφ θ') (FreeGroup.map g) he a

variable {Γ : Type w} [Group Γ] {η : Γ →* Q} {φ hφ} {S : CommAlgCat.{u} k}

/-- The translate of the evaluation at `x` by `g` is the evaluation at the conjugate of `x` by
`g⁻¹`. -/
theorem pointAct_tupleEval [Fintype ι] (δ : ι → Γ) (x : ι → 𝐏[k, H].obj S)
    (g : 𝐏[k, H].obj S) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).pointAct g =
      tupleEval fun i ↦ g⁻¹ * x i * (φ S (η (δ i)) g⁻¹)⁻¹ := by
  refine (NaturalAction.pointAct_toComoduleAlgebra _ _ g).trans
    ((tupleAction_act_tupleEval φ hφ _ S x g).trans ?_)
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]

/-- The point `g⁻¹` fixes the evaluation at `x` exactly when the conjugation by `g` fixes `x`. -/
theorem pointAct_inv_tupleEval_eq_iff [Fintype ι] (δ : ι → Γ)
    (x : ι → 𝐏[k, H].obj S) (g : 𝐏[k, H].obj S) :
    letI := (tupleAction φ hφ (η.comp (FreeGroup.lift δ))).toComoduleAlgebra
    (tupleEval x).pointAct g⁻¹ = tupleEval x ↔
      ∀ i, g * x i * (φ S (η (δ i)) g)⁻¹ = x i := by
  have h := pointAct_tupleEval (φ := φ) (hφ := hφ) (η := η) δ x g⁻¹
  rw [inv_inv] at h
  exact (Eq.congr_left h).trans (tupleEval_injective.eq_iff.trans funext_iff)

end

end TauCeti.InvariantWordAlgebra
