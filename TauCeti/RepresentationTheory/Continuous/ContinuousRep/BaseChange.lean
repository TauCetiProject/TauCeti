/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Intertwiner

/-!
# Extension of scalars commutes with the operations on continuous representations

For a continuous coefficient map `A → B` and continuous representations on finite `A`-modules,
extension of scalars `M ↦ B ⊗[A] M` (`TauCeti.ContinuousRep.baseChange`) commutes with

* restriction along a continuous monoid homomorphism, as an equality;
* products, through `TensorProduct.prodRight : B ⊗ (M × N) ≃ (B ⊗ M) × (B ⊗ N)`;
* twists by a continuous character `χ`, as an equality, the base-changed twist being by the image
  of `χ` in `Bˣ`;
* tensor products, through
  `TensorProduct.AlgebraTensorModule.distribBaseChange : B ⊗ (M ⊗ N) ≃ (B ⊗ M) ⊗_B (B ⊗ N)`;
* contragredients of finite projective modules, through
  `TauCeti.Module.Dual.baseChangeEvaluationEquiv : B ⊗ M^∨ ≃ (B ⊗ M)^∨`;
* internal Hom, with its conjugation action, for a finite projective source;
* continuous intertwiners, when `B` is free over `A`, via
  the algebraic comparison in
  `TauCeti.RepresentationTheory.BaseChange.Intertwiner`.

The raw reduction `TauCeti.ContinuousRep.reduction` to the residue field is a base change, so it
commutes with the product, tensor product, and contragredient operations through the same
identifications.

## Main results

* `TauCeti.ContinuousRep.baseChange_res`: `B ⊗ Res_φ M = Res_φ (B ⊗ M)`.
* `TauCeti.ContinuousRep.baseChangeProdIso`: `B ⊗ (M × N) ≅ (B ⊗ M) × (B ⊗ N)`.
* `TauCeti.ContinuousRep.baseChange_twist`: `B ⊗ M(χ) = (B ⊗ M)(χ_B)`.
* `TauCeti.ContinuousRep.baseChangeTprodIso`: `B ⊗ (M ⊗ N) ≅ (B ⊗ M) ⊗_B (B ⊗ N)`.
* `TauCeti.ContinuousRep.baseChangeDualIso`: `B ⊗ M^∨ ≅ (B ⊗ M)^∨` for finite projective `M`.
* `TauCeti.ContinuousRep.baseChangeLinHomIso`: `B ⊗ Hom_A(M, N) ≅ Hom_B(B ⊗ M, B ⊗ N)`.
* `TauCeti.ContinuousRep.baseChangeHomEquiv`: `B ⊗ Hom(ρ, σ) ≃ Hom(B ⊗ ρ, B ⊗ σ)`
  for `B` free over `A`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.ContinuousRep

section Semiring

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommSemiring A] [TopologicalSpace A]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N] [Module.Finite A N]

variable (B : Type*) [Ring B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] N)]

/-- **Extension of scalars commutes with restriction**: `B ⊗ Res_φ M = Res_φ (B ⊗ M)`. -/
theorem baseChange_res {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] (ρ : ContinuousRep Γ A M)
    (φ : Γ' →ₜ* Γ) : (ρ.res φ).baseChange B = (ρ.baseChange B).res φ :=
  ext fun g x ↦ by simp [baseChange_apply]

variable [TopologicalSpace (B ⊗[A] (M × N))] [IsModuleTopology B (B ⊗[A] (M × N))]

/-- **Extension of scalars commutes with products**: `B ⊗ (M × N) ≅ (B ⊗ M) × (B ⊗ N)`, through
`TensorProduct.prodRight`. -/
def baseChangeProdIso (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    Iso ((ρ.prod σ).baseChange B) ((ρ.baseChange B).prod (σ.baseChange B)) :=
  .ofEquiv (.mk (TensorProduct.prodRight A B B M N) fun g ↦ by
    refine TensorProduct.AlgebraTensorModule.ext fun b x ↦ ?_
    simp)

@[simp]
theorem baseChangeProdIso_tmul (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) (b : B)
    (x : M × N) : baseChangeProdIso B ρ σ (b ⊗ₜ x) = (b ⊗ₜ x.1, b ⊗ₜ x.2) := by
  simp [baseChangeProdIso]

@[simp]
theorem baseChangeProdIso_symm_tmul (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) (b : B)
    (x : M) (y : N) : (baseChangeProdIso B ρ σ).symm (b ⊗ₜ x, b ⊗ₜ y) = b ⊗ₜ (x, y) := by
  simp [baseChangeProdIso]

end Semiring

section Twist

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommSemiring A] [TopologicalSpace A]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]

/-- **Extension of scalars commutes with twisting**: `B ⊗ M(χ) = (B ⊗ M)(χ_B)`, where `χ_B` is
the image of `χ` in `Bˣ`. -/
theorem baseChange_twist (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) :
    haveI := IsModuleTopology.toContinuousSMul A M
    haveI := IsModuleTopology.toContinuousSMul B (B ⊗[A] M)
    (ρ.twist χ).baseChange B = (ρ.baseChange B).twist (unitsMapCharacter B χ) := by
  have := IsModuleTopology.toContinuousSMul A M
  have := IsModuleTopology.toContinuousSMul B (B ⊗[A] M)
  refine ext fun g x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b x =>
    rw [twist_apply]
    simp [baseChange_apply, TensorProduct.tmul_smul, Algebra.smul_def, TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, hx, hy, map_add]

end Twist

section Tensor

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] [AddCommGroup N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N]
  [Module.Finite A N] [TopologicalSpace (M ⊗[A] N)] [IsModuleTopology A (M ⊗[A] N)]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] N)]
  [TopologicalSpace (B ⊗[A] (M ⊗[A] N))] [IsModuleTopology B (B ⊗[A] (M ⊗[A] N))]
  [TopologicalSpace ((B ⊗[A] M) ⊗[B] (B ⊗[A] N))]
  [IsModuleTopology B ((B ⊗[A] M) ⊗[B] (B ⊗[A] N))]

/-- **Extension of scalars commutes with tensor products**:
`B ⊗ (M ⊗ N) ≅ (B ⊗ M) ⊗_B (B ⊗ N)`, through
`TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
def baseChangeTprodIso (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    Iso ((ρ.tprod σ).baseChange B) ((ρ.baseChange B).tprod (σ.baseChange B)) :=
  .ofEquiv (.mk (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N) fun g ↦ by
    refine TensorProduct.AlgebraTensorModule.ext fun b x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
      rw [hx, hy])

@[simp]
theorem baseChangeTprodIso_tmul (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) (b : B)
    (x : M) (y : N) : baseChangeTprodIso B ρ σ (b ⊗ₜ (x ⊗ₜ y)) = (b ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) := by
  simp [baseChangeTprodIso]

@[simp]
theorem baseChangeTprodIso_symm_tmul (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N)
    (a b : B) (x : M) (y : N) :
    (baseChangeTprodIso B ρ σ).symm ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y)) = (a * b) ⊗ₜ (x ⊗ₜ y) := by
  simp [baseChangeTprodIso]

end Tensor

section Dual

variable {Γ A M : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ] [CommRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M] [Module.Finite A M] [Module.Projective A M]
  [TopologicalSpace (Module.Dual A M)] [IsModuleTopology A (Module.Dual A M)]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] Module.Dual A M)] [IsModuleTopology B (B ⊗[A] Module.Dual A M)]
  [TopologicalSpace (Module.Dual B (B ⊗[A] M))] [IsModuleTopology B (Module.Dual B (B ⊗[A] M))]

/-- **Extension of scalars commutes with contragredients** of finite projective modules:
`B ⊗ M^∨ ≅ (B ⊗ M)^∨`, through `TauCeti.Module.Dual.baseChangeEvaluationEquiv`, which pairs
`b ⊗ ψ` with `c ⊗ x` to `b c ψ(x)`. For `B` the residue field this says that the raw reduction of
the contragredient is the contragredient of the raw reduction. -/
def baseChangeDualIso (ρ : ContinuousRep Γ A M) :
    Iso (ρ.dual.baseChange B) ((ρ.baseChange B).dual) :=
  .ofEquiv (.mk (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B) (M := M))
    fun g ↦ by
      refine TensorProduct.AlgebraTensorModule.ext fun b ψ ↦ ?_
      refine TensorProduct.AlgebraTensorModule.ext fun c x ↦ ?_
      simp [Module.Dual.transpose_apply])

/-- The dual base-change isomorphism is the scalar-extended evaluation
`TauCeti.Module.Dual.baseChangeEvaluation`. -/
theorem baseChangeDualIso_apply (ρ : ContinuousRep Γ A M) (z : B ⊗[A] Module.Dual A M) :
    baseChangeDualIso B ρ z = TauCeti.Module.Dual.baseChangeEvaluation (R := A) (A := B) z := by
  simp [baseChangeDualIso]

@[simp]
theorem baseChangeDualIso_symm_baseChange (ρ : ContinuousRep Γ A M) (ψ : Module.Dual A M) :
    (baseChangeDualIso B ρ).symm (Module.Dual.baseChange B ψ) = 1 ⊗ₜ ψ := by
  rw [← TauCeti.Module.Dual.baseChangeEvaluation_one_tmul, ← baseChangeDualIso_apply B ρ,
    Iso.symm_apply_apply]

@[simp]
theorem baseChangeDualIso_tmul_tmul (ρ : ContinuousRep Γ A M) (b c : B) (ψ : Module.Dual A M)
    (x : M) : baseChangeDualIso B ρ (b ⊗ₜ ψ) (c ⊗ₜ x) = b * c * algebraMap A B (ψ x) := by
  simp [baseChangeDualIso]

end Dual

section LinHom

variable {Γ A M N : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] [Module.Projective A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N] [Module.Finite A N]
  [TopologicalSpace (M →ₗ[A] N)] [IsModuleTopology A (M →ₗ[A] N)]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] N)]
  [TopologicalSpace (B ⊗[A] (M →ₗ[A] N))] [IsModuleTopology B (B ⊗[A] (M →ₗ[A] N))]
  [TopologicalSpace (B ⊗[A] M →ₗ[B] B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] M →ₗ[B] B ⊗[A] N)]

/-- Scalar extension commutes with the conjugation action on all linear maps from a finite
projective source. This is the continuous form of `Representation.baseChangeLinHomEquiv`.
It applies even to reduction modulo a maximal ideal, where taking invariants can fail to
commute with scalar extension. -/
def baseChangeLinHomIso (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    haveI : Module.Finite A (M →ₗ[A] N) := .equiv (dualTensorHomEquiv A M N)
    Iso ((ρ.linHom σ).baseChange B) ((ρ.baseChange B).linHom (σ.baseChange B)) :=
  let e := Representation.baseChangeLinHomEquiv (L := B) ρ.toRepresentation σ.toRepresentation
  Iso.ofEquiv <| .mk e.toLinearEquiv fun g ↦ by
    simp only [toRepresentation_baseChange, toRepresentation_linHom]
    exact e.toIntertwiningMap.isIntertwining' g

@[simp]
theorem baseChangeLinHomIso_tmul (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N)
    (b : B) (f : M →ₗ[A] N) :
    baseChangeLinHomIso B ρ σ (b ⊗ₜ[A] f) = b • f.baseChange B := by
  simp [baseChangeLinHomIso]

@[simp]
theorem baseChangeLinHomIso_symm_baseChange (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N)
    (f : M →ₗ[A] N) :
    (baseChangeLinHomIso B ρ σ).symm (f.baseChange B) = 1 ⊗ₜ[A] f := by
  apply (baseChangeLinHomIso B ρ σ).injective
  simp

end LinHom

section IntertwiningMap

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N] [Module.Finite A N]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] N)]

/-- Algebraic and continuous base change give the same intertwining condition on linear maps. -/
private def baseChangeIntertwiningMapEquiv (ρ : ContinuousRep Γ A M)
    (σ : ContinuousRep Γ A N) :
    (ρ.toRepresentation.baseChange B).IntertwiningMap (σ.toRepresentation.baseChange B)
      ≃ₗ[B] (ρ.baseChange B).toRepresentation.IntertwiningMap
        (σ.baseChange B).toRepresentation where
  toFun := intertwiningMapOfBaseChange B
  invFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' g := by
        rw [← toRepresentation_baseChange, ← toRepresentation_baseChange]
        exact f.isIntertwining' g }
  left_inv f := Representation.IntertwiningMap.ext (intertwiningMapOfBaseChange_toLinearMap B f)
  right_inv _ := Representation.IntertwiningMap.ext (intertwiningMapOfBaseChange_toLinearMap B _)
  map_add' _ _ := Representation.IntertwiningMap.ext (by
    simp only [Representation.IntertwiningMap.add_toLinearMap,
      intertwiningMapOfBaseChange_toLinearMap])
  map_smul' _ _ := Representation.IntertwiningMap.ext (by
    simp only [RingHom.id_apply, Representation.IntertwiningMap.toLinearMap_smul,
      intertwiningMapOfBaseChange_toLinearMap])

variable [Module.Free A B]

/-- For a finite source and an algebra `B` free over `A`, scalar extension of the
continuous intertwiners agrees with the space of intertwiners after base change. -/
def baseChangeHomEquiv (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    haveI := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
    B ⊗[A] Hom ρ σ ≃ₗ[B] Hom (ρ.baseChange B) (σ.baseChange B) :=
  haveI := IsModuleTopology.toContinuousAdd A N
  haveI := IsModuleTopology.toContinuousSMul A N
  haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  haveI := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    Hom.intertwiningMapEquiv).trans <|
      (ρ.toRepresentation.intertwiningMapBaseChangeEquivOfFree σ.toRepresentation).trans <|
        (baseChangeIntertwiningMapEquiv B ρ σ).trans Hom.intertwiningMapEquiv.symm

/-- The underlying linear map of `baseChangeHomEquiv` is computed by the algebraic comparison. -/
private theorem toLinearMap_baseChangeHomEquiv (ρ : ContinuousRep Γ A M)
    (σ : ContinuousRep Γ A N) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    haveI := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
    ∀ x : B ⊗[A] Hom ρ σ,
      (ρ.baseChangeHomEquiv B σ x).toLinearMap =
        (ρ.toRepresentation.intertwiningMapBaseChangeEquivOfFree σ.toRepresentation
          (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
            Hom.intertwiningMapEquiv x)).toLinearMap := by
  have := IsModuleTopology.toContinuousAdd A N
  have := IsModuleTopology.toContinuousSMul A N
  have := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  have := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
  intro x
  rw [baseChangeHomEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Hom.intertwiningMapEquiv_symm_apply]
  refine (congrArg Representation.IntertwiningMap.toLinearMap
    (Hom.toIntertwiningMap_ofIntertwiningMap _)).trans ?_
  exact intertwiningMapOfBaseChange_toLinearMap B _

/-- The intertwiner comparison sends a pure tensor to a scalar multiple of the
base-changed morphism. -/
@[simp]
theorem baseChangeHomEquiv_tmul (ρ : ContinuousRep Γ A M)
    (σ : ContinuousRep Γ A N) (b : B) (f : Hom ρ σ) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    ρ.baseChangeHomEquiv B σ (b ⊗ₜ[A] f) = b • f.baseChange B := by
  have := IsModuleTopology.toContinuousAdd A N
  have := IsModuleTopology.toContinuousSMul A N
  have := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  have := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
  apply Hom.toIntertwiningMap_injective
  rw [Hom.toIntertwiningMap_smul]
  apply Representation.IntertwiningMap.ext
  simp only [toLinearMap_baseChangeHomEquiv, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, Hom.intertwiningMapEquiv_apply,
    Representation.intertwiningMapBaseChangeEquivOfFree_tmul,
    Representation.IntertwiningMap.toLinearMap_smul,
    Representation.IntertwiningMap.toLinearMap_baseChange]
  exact congrArg (b • ·) (Hom.toLinearMap_baseChange B f).symm

/-- The inverse of scalar extension sends a base-changed continuous intertwiner to the
pure tensor with scalar `1`. -/
@[simp]
theorem baseChangeHomEquiv_symm_baseChange (ρ : ContinuousRep Γ A M)
    (σ : ContinuousRep Γ A N) (f : Hom ρ σ) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    (ρ.baseChangeHomEquiv B σ).symm (f.baseChange B) = 1 ⊗ₜ[A] f := by
  have := IsModuleTopology.toContinuousAdd A N
  have := IsModuleTopology.toContinuousSMul A N
  have := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  rw [LinearEquiv.symm_apply_eq, baseChangeHomEquiv_tmul, one_smul]
end IntertwiningMap

end TauCeti.ContinuousRep
