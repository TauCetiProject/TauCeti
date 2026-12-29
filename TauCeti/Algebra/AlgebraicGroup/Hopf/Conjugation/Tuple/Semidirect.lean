/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
public import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing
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
  exact pointsHomEquiv_apply H (CommAlgCat.ofHom
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ H) i) ≫ f)

/-- The point of the crossed cocycle with the values `x` on the generators is the evaluation at
`x`. -/
theorem cocycleCorepresentableBy_homEquiv_symm_ofFreeGroup [Fintype ι] (θ : FreeGroup ι →* Q)
    (S : CommAlgCat.{u} k) (x : ι → 𝐏[k, H].obj S) :
    ((cocycleCorepresentableBy φ hφ θ).homEquiv (Y := S)).symm
        (CrossedCocycle.ofFreeGroup (α := (φ S).comp θ) x) =
      CommAlgCat.ofHom (tupleEval (S := S) x) := by
  refine (crossedCocycleFunctor.corepresentableByCofan_homEquiv_symm_apply _ _ _ _ _ _ _).trans <|
    Limits.Cofan.IsColimit.hom_ext (CommAlgCat.isColimitTensorCofan _) _ _ fun i ↦ ?_
  rw [Limits.Cofan.IsColimit.fac, CrossedCocycle.ofFreeGroup_of, pointsCorepresentableBy_homEquiv]
  -- `rw` does not find the next left sides: `x i` has the type `𝐏[k, H].obj S`, which is
  -- `WithConv (H →ₐ[k] S)` only after `HopfAlgebra.pointsFunctor` unfolds.
  exact (pointsHomEquiv_symm_apply H (x i)).trans <|
    (congrArg CommAlgCat.ofHom (tupleEval_comp_singleAlgHom (S := S) x i).symm).trans <|
      (CommAlgCat.ofHom_comp _ _).trans <|
        congrArg (· ≫ CommAlgCat.ofHom (tupleEval (S := S) x))
          (CommAlgCat.tensorCofan_inj (fun _ : ι ↦ .of k H) i).symm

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
  exact (congrArg (fun p ↦ (tupleAction φ hφ θ).act p g) e₁).symm.trans (h.trans e₂)

/-- The reindexing of the coordinates of tuples commutes with the actions by conjugation. -/
theorem coact_fiberwiseMul [Finite ι] [Fintype κ] (g : κ → ι) {θ : FreeGroup κ →* Q}
    {θ' : FreeGroup ι →* Q} (h : ∀ i, θ' (.of (g i)) = θ (.of i)) (a : ⨂[k] _ : κ, H) :
    letI := (tupleAction φ hφ θ).toComoduleAlgebra
    letI := (tupleAction φ hφ θ').toComoduleAlgebra
    Comodule.coact (R := k) (C := H)
        (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g a) =
      Algebra.TensorProduct.map (PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
  let f : (⨂[k] _ : κ, H) →ₐ[k] ⨂[k] _ : ι, H :=
    PiTensorProduct.fiberwiseMul (R := k) (A := fun _ : ι ↦ H) g
  let r := FreeGroup.lift (FreeGroup.of ∘ g)
  have he : θ'.comp r = θ := by
    apply FreeGroup.ext_hom
    intro i
    simpa [r] using h i
  let e := cocycleCorepresentableBy φ hφ θ
  let e' := cocycleCorepresentableBy φ hφ θ'
  let t := CommAlgCat.ofHom f
  let S := CommAlgCat.of k (⨂[k] _ : ι, H)
  have ht (w : FreeGroup κ) :
      DFunLike.coe (F := CrossedCocycle ((φ S).comp θ)) (e.homEquiv t) w =
        DFunLike.coe (F := CrossedCocycle ((φ S).comp θ')) (e'.homEquiv (𝟙 _)) (r w) := by
    have hα : (φ S).comp θ = ((φ S).comp θ').comp r :=
      (congrArg (fun q ↦ (φ S).comp q) he).symm
    let c' : CrossedCocycle ((φ S).comp θ') := e'.homEquiv (𝟙 _)
    refine (CrossedCocycle.apply_eq_apply_of_freeGroup hα
      (c := e.homEquiv t) (c' := c'.comap r) ?_ w).trans
        (CrossedCocycle.comap_apply c' r w)
    intro i
    rw [CrossedCocycle.comap_apply]
    dsimp only [c']
    have hi : r (FreeGroup.of i) = FreeGroup.of (g i) := by simp [r]
    rw [hi]
    dsimp only [e, e']
    rw [cocycleCorepresentableBy_homEquiv_apply_of, cocycleCorepresentableBy_homEquiv_apply_of]
    let inc := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : κ ↦ H) i
    have hinc : f.comp inc =
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ H) (g i) :=
      AlgHom.ext fun x ↦ PiTensorProduct.fiberwiseMul_singleAlgHom
        (R := k) (A := fun _ : ι ↦ H) g i x
    exact congrArg toConv hinc
  have hc := crossedCocycleFunctor.gaugeAction_coactAlgHom_comp 𝐏[k, H] φ hφ
    e e' (f := r) (t := t) ht (𝟙 _) (fun w ↦ DFunLike.congr_fun he w)
  rw [NaturalAction.coact_toComoduleAlgebra, NaturalAction.coact_toComoduleAlgebra]
  exact AlgHom.congr_fun hc a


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
