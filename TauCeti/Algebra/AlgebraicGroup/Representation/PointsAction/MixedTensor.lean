/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Comodule.TensorAlgebra.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.MixedTensor
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation

/-!
# Points fixing a mixed tensor

Let `V` be a finite projective comodule over a Hopf algebra `H` over `R`, the representation of an
affine group `G`. The mixed tensors `TensorAlgebra R (V × Vᵛ)` form a comodule, so a point
`g ∈ G(A)` acts on their scalar extension `A ⊗[R] TensorAlgebra R (V × Vᵛ)`. On the other hand `g`
is an automorphism `TauCeti.Comodule.pointsAction V g` of `A ⊗[R] V`, which acts on the mixed
tensors of `A ⊗[R] V` over `A` by `LinearEquiv.mixedTensorAction`.

This file shows that the two actions agree: a mixed tensor `t` over `R` is fixed by `g` in the
comodule exactly when its scalar extension `TauCeti.mixedTensorBaseChange A t` is fixed by the
automorphism `pointsAction V g`. The comparison passes through the identification
`A ⊗[R] (V × Vᵛ) ≃ (A ⊗[R] V) × (A ⊗[R] V)ᵛ`, under which a point acts on the dual by the
contragredient (`TauCeti.Comodule.baseChangeEvaluation_dual_endOfPoint`). Scheme-theoretic
stabilizers of mixed tensors, computed with comodules, thereby become stabilizers for the action
of automorphisms on mixed tensors over every commutative coefficient algebra, nonreduced ones
included.

## Main declarations

* `TauCeti.Comodule.mixedTensorAction_pointsAction_mixedTensorBaseChange_eq_iff`: a point fixes
  a mixed tensor in the comodule exactly when its automorphism fixes the scalar extension of the
  tensor.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [Module.Finite R V] [Module.Projective R V]
  [CommSemiring A] [Algebra R A]

attribute [local instance] dual Prod tensorAlgebra

/-- The identification `A ⊗[R] (V × Vᵛ) ≃ (A ⊗[R] V) × (A ⊗[R] V)ᵛ` of the scalar extension of the
generators of the mixed tensors of `V` with the generators of the mixed tensors of `A ⊗[R] V`. -/
private noncomputable def mixedScalarExtension :
    A ⊗[R] (V × Module.Dual R V) ≃ₗ[A] (A ⊗[R] V) × Module.Dual A (A ⊗[R] V) :=
  (TensorProduct.prodRight R A A V (Module.Dual R V)).trans
    ((LinearEquiv.refl A (A ⊗[R] V)).prodCongr Module.Dual.baseChangeEvaluationEquiv)

private theorem mixedScalarExtension_apply (z : A ⊗[R] (V × Module.Dual R V)) :
    mixedScalarExtension z = ((LinearMap.fst R V (Module.Dual R V)).baseChange A z,
      Module.Dual.baseChangeEvaluation ((LinearMap.snd R V (Module.Dual R V)).baseChange A z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [mixedScalarExtension]
  | add z w hz hw => simp only [map_add, hz, hw, Prod.mk_add_mk]

/-- Under `mixedScalarExtension`, a point acts on the generators of the mixed tensors by its
automorphism of `A ⊗[R] V` on vectors and by the contragredient on functionals. -/
private theorem mixedScalarExtension_endOfPoint (g : WithConv (H →ₐ[R] A))
    (z : A ⊗[R] (V × Module.Dual R V)) :
    mixedScalarExtension (endOfPoint (V × Module.Dual R V) g.ofConv z) =
      ((pointsAction V g).toLinearMap.prodMap (pointsAction V g).symm.toLinearMap.dualMap)
        (mixedScalarExtension z) := by
  have hfst := LinearMap.congr_fun
    (baseChange_comp_endOfPoint (prodFst (M := V) (N := Module.Dual R V)) g.ofConv) z
  have hsnd := LinearMap.congr_fun
    (baseChange_comp_endOfPoint (prodSnd (M := V) (N := Module.Dual R V)) g.ofConv) z
  simp only [LinearMap.comp_apply, prodFst_toLinearMap, prodSnd_toLinearMap] at hfst hsnd
  rw [mixedScalarExtension_apply, mixedScalarExtension_apply, hfst, hsnd, LinearMap.prodMap_apply]
  refine Prod.ext (by simp) (LinearMap.ext fun y ↦ ?_)
  dsimp only
  rw [baseChangeEvaluation_dual_endOfPoint, LinearMap.dualMap_apply', LinearMap.comp_apply,
    ← pointsAction_toLinearMap V g⁻¹, map_inv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_inv]

/-- **Points fixing a mixed tensor.** A point `g` fixes a mixed tensor `t` of `V` in the comodule
`TensorAlgebra R (V × Vᵛ)` exactly when the automorphism `pointsAction V g` of `A ⊗[R] V` fixes
the scalar extension of `t` to a mixed tensor of `A ⊗[R] V`. -/
theorem mixedTensorAction_pointsAction_mixedTensorBaseChange_eq_iff (g : WithConv (H →ₐ[R] A))
    (t : TensorAlgebra R (V × Module.Dual R V)) :
    (pointsAction V g).mixedTensorAction (mixedTensorBaseChange A t) = mixedTensorBaseChange A t ↔
      endOfPoint (TensorAlgebra R (V × Module.Dual R V)) g.ofConv (1 ⊗ₜ[R] t) = 1 ⊗ₜ[R] t := by
  let e := (mixedScalarExtension (R := R) (V := V) (A := A)).toLinearMap
  have hinj : Function.Injective (TensorAlgebra.map A e) :=
    Function.LeftInverse.injective
      (g := TensorAlgebra.map A (mixedScalarExtension (R := R) (V := V) (A := A)).symm.toLinearMap)
      fun x ↦ by
        rw [← AlgHom.comp_apply, TensorAlgebra.map_comp_map]
        simp [e]
  -- `TauCeti.mixedTensorBaseChange` is `TensorAlgebra.baseChange` followed by `e`.
  have hbc :
      TensorAlgebra.map A e (TensorAlgebra.baseChange R _ A t) = mixedTensorBaseChange A t := by
    have : ((TensorAlgebra.map A e).restrictScalars R).comp
        (TensorAlgebra.baseChange R (V × Module.Dual R V) A) = mixedTensorBaseChange A :=
      TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ by
        simp [e, mixedScalarExtension_apply, Module.Dual.baseChangeEvaluation_tmul_eq_smul]
    exact DFunLike.congr_fun this t
  -- `e` intertwines the two actions on generators, hence on tensors.
  have hact (y : TensorAlgebra A (A ⊗[R] (V × Module.Dual R V))) :
      TensorAlgebra.map A e (TensorAlgebra.lift A
          (TensorAlgebra.ι A ∘ₗ endOfPoint (V × Module.Dual R V) g.ofConv) y) =
        (pointsAction V g).mixedTensorAction (TensorAlgebra.map A e y) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun (TensorAlgebra.hom_ext (LinearMap.ext fun z ↦ ?_)) y
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      TensorAlgebra.lift_ι_apply, TensorAlgebra.map_apply_ι, LinearEquiv.mixedTensorAction_ι,
      e, LinearEquiv.coe_toLinearMap, mixedScalarExtension_endOfPoint, LinearMap.prodMap_apply,
      LinearMap.dualMap_apply']
  rw [endOfPoint_tensorAlgebra_one_tmul_eq_iff, ← hinj.eq_iff, hact, hbc]

end TauCeti.Comodule
