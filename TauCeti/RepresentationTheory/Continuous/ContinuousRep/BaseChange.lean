/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.BaseChange.Invariants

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
* fixed vectors and continuous intertwiners, via the algebraic comparisons in
  `TauCeti.RepresentationTheory.BaseChange.Invariants` and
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
* `TauCeti.ContinuousRep.fixedPointsBaseChangeEquiv`: scalar extension of the fixed submodule.
* `TauCeti.ContinuousRep.intertwiningMapBaseChangeEquiv`: scalar extension of
  continuous intertwiners.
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

section FixedPointsBaseChange

variable {Γ A M : Type*} [Group Γ] [TopologicalSpace Γ]
  [CommRing A] [TopologicalSpace A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M]
variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [ContinuousSMul A B] [Module.Free A B] [IsModuleTopology A M] [Module.Finite A M]
  [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]

/-- Extension to an algebra `B` free over `A` identifies the scalar extension of the invariant
submodule with the invariant submodule of the scalar-extended representation. -/
def fixedPointsBaseChangeEquiv (ρ : ContinuousRep Γ A M) :
    B ⊗[A] ρ.toRepresentation.invariants ≃ₗ[B]
      (ρ.baseChange B).toRepresentation.invariants :=
  (ρ.toRepresentation.invariantsBaseChangeEquivOfFree (A := B)).trans <|
    LinearEquiv.ofEq _ _ (congrArg Representation.invariants (ρ.toRepresentation_baseChange B).symm)

/-- The fixed-point comparison is induced by scalar extension of the submodule inclusion. -/
@[simp]
theorem coe_fixedPointsBaseChangeEquiv_apply (ρ : ContinuousRep Γ A M)
    (z : B ⊗[A] ρ.toRepresentation.invariants) :
    (ρ.fixedPointsBaseChangeEquiv B z : B ⊗[A] M) =
      ρ.toRepresentation.invariants.subtype.lTensor B z := by
  rw [fixedPointsBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Representation.coe_invariantsBaseChangeEquivOfFree]

end FixedPointsBaseChange

section IntertwiningMap

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N] [Module.Finite A N]

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [ContinuousSMul A B] [Module.Free A B] [Module.Projective A M]
  [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] N)] [IsModuleTopology B (B ⊗[A] N)]

/-- For a finite projective source and an algebra `B` free over `A`, scalar extension of the
continuous intertwiners agrees with the space of intertwiners after base change. -/
def intertwiningMapBaseChangeEquiv (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    haveI := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
    B ⊗[A] Hom ρ σ ≃ₗ[B] Hom (ρ.baseChange B) (σ.baseChange B) := by
  letI := IsModuleTopology.toContinuousAdd A N
  letI := IsModuleTopology.toContinuousSMul A N
  letI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  letI := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
  let transport := LinearEquiv.cast (R := B)
    (M := fun p : Representation B Γ (B ⊗[A] M) × Representation B Γ (B ⊗[A] N) ↦
      p.1.IntertwiningMap p.2)
    (congrArg₂ Prod.mk (ρ.toRepresentation_baseChange B).symm
      (σ.toRepresentation_baseChange B).symm)
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    Hom.intertwiningMapEquiv).trans <|
      (ρ.toRepresentation.intertwiningMapBaseChangeEquivOfFree σ.toRepresentation).trans <|
        transport.trans Hom.intertwiningMapEquiv.symm

/-- The intertwiner comparison sends a pure tensor to a scalar multiple of the
base-changed morphism. -/
@[simp]
theorem intertwiningMapBaseChangeEquiv_tmul (ρ : ContinuousRep Γ A M)
    (σ : ContinuousRep Γ A N)
    (b : B) (f : Hom ρ σ) :
    haveI := IsModuleTopology.toContinuousAdd A N
    haveI := IsModuleTopology.toContinuousSMul A N
    haveI := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
    ρ.intertwiningMapBaseChangeEquiv B σ (b ⊗ₜ[A] f) = b • f.baseChange B := by
  let := IsModuleTopology.toContinuousAdd A N
  let := IsModuleTopology.toContinuousSMul A N
  let := IsModuleTopology.toContinuousAdd B (B ⊗[A] N)
  let := IsModuleTopology.toContinuousSMul B (B ⊗[A] N)
  rw [intertwiningMapBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.trans_apply, Representation.intertwiningMapBaseChangeEquivOfFree_tmul,
    LinearEquiv.trans_apply]
  have hcast {p q : Representation B Γ (B ⊗[A] M) × Representation B Γ (B ⊗[A] N)}
      (h : p = q) (u : p.1.IntertwiningMap p.2) :
      (LinearEquiv.cast (R := B) (M := fun p ↦ p.1.IntertwiningMap p.2) h u).toLinearMap =
        u.toLinearMap := by
    subst q
    rfl
  apply Hom.ext
  intro x
  simp only [Hom.intertwiningMapEquiv_symm_apply, Hom.ofIntertwiningMap_apply, ←
    Representation.IntertwiningMap.coe_toLinearMap, hcast, Hom.intertwiningMapEquiv_apply,
    Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply,
    Representation.IntertwiningMap.toLinearMap_baseChange]
  exact congrArg (fun u : (B ⊗[A] M) →ₗ[B] (B ⊗[A] N) ↦ b • u x)
    (Hom.toLinearMap_baseChange B f).symm

end IntertwiningMap

end TauCeti.ContinuousRep
