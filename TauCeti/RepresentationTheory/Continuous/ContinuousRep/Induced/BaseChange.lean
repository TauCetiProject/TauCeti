/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic

/-!
# Continuous induction commutes with extension of scalars

Let `H` be an open subgroup of finite index of a locally compact group `Γ`, `σ` a continuous
representation of `H` on a finite `A`-module `U` with its module topology, and `B` a commutative
topological `A`-algebra. Extension of scalars commutes with induction:

`B ⊗[A] Ind_H^Γ U ≅ Ind_H^Γ (B ⊗[A] U)`, `b ⊗ f ↦ (x ↦ b ⊗ f(x))`

(`TauCeti.ContinuousRep.baseChangeIndIso`). In the coordinates of a finite right transversal `S`
of `H` (`TauCeti.ContinuousRep.indVEquivPi`) the map is `TensorProduct.piRight`, so it is bijective;
it does not depend on `S` (`TauCeti.ContinuousRep.baseChangeIndIso_tmul_apply`), and the statement
only assumes that `H` has finite index.

## Main definitions

* `TauCeti.ContinuousRep.baseChangeIndIso`: `(Ind_H^Γ σ)_B ≅ Ind_H^Γ (σ_B)` as an isomorphism of
  continuous representations over `B`.
-/

public section

open TensorProduct

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A]
  [AddCommGroup U] [Module A U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousSMul A U] [IsModuleTopology A U] [Module.Finite A U]
  (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra A B]
  [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] U)] [IsModuleTopology B (B ⊗[A] U)]
  {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) (σ : ContinuousRep H A U)

/-- The `B`-linear equivalence `B ⊗[A] Ind_H^Γ U ≃ Ind_H^Γ (B ⊗[A] U)`, built in the coordinates
of a finite right transversal `S`. -/
private noncomputable def baseChangeIndLinearEquiv {S : Set Γ}
    (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S] :
    haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
    B ⊗[A] indV H σ ≃ₗ[B] indV H (σ.baseChange B) :=
  haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
  haveI := Fintype.ofFinite S
  haveI := Classical.decEq S
  AlgebraTensorModule.congr (LinearEquiv.refl B B) (indVEquivPi σ hH hS).toLinearEquiv ≪≫ₗ
    TensorProduct.piRight A B B (fun _ : S ↦ U) ≪≫ₗ
    (indVEquivPi (σ.baseChange B) hH hS).symm.toLinearEquiv

/-- `baseChangeIndLinearEquiv` on pure tensors: `b ⊗ f ↦ (x ↦ b ⊗ f(x))`; in particular the map
does not depend on the transversal. -/
private theorem baseChangeIndLinearEquiv_tmul_apply {S : Set Γ}
    (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S] (b : B) (f : indV H σ) (x : Γ) :
    haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
    (baseChangeIndLinearEquiv B hH σ hS (b ⊗ₜ f) : C(Γ, B ⊗[A] U)) x =
      b ⊗ₜ (f : C(Γ, U)) x := by
  classical
  have hf := (mem_indV _).1 f.property (hS.equiv x).1 (hS.equiv x).2
  rw [hS.equiv_fst_mul_equiv_snd x] at hf
  simp only [baseChangeIndLinearEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, ContinuousLinearEquiv.coe_toLinearEquiv, piRight_apply,
    piRightHom_tmul, indVEquivPi_symm_apply, transversalExtend_apply, baseChange_apply,
    LinearMap.baseChange_tmul, indVEquivPi_apply]
  rw [hf]

variable [H.FiniteIndex]

/-- **Continuous induction commutes with extension of scalars**: for `H` open of finite index,
`(Ind_H^Γ σ)_B ≅ Ind_H^Γ (σ_B)`, `b ⊗ f ↦ (x ↦ b ⊗ f(x))`. -/
noncomputable def baseChangeIndIso [LocallyCompactSpace Γ] [TopologicalSpace (B ⊗[A] indV H σ)]
    [IsModuleTopology B (B ⊗[A] indV H σ)] :
    haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
    haveI := isModuleTopology_indV_of_finiteIndex σ hH
    haveI := moduleFinite_indV σ hH
    Iso ((ind H σ).baseChange B) (ind H (σ.baseChange B)) :=
  haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
  haveI := isModuleTopology_indV_of_finiteIndex σ hH
  haveI := moduleFinite_indV σ hH
  haveI := isModuleTopology_indV_of_finiteIndex (σ.baseChange B) hH
  haveI hT := (default : H.RightTransversal).property
  haveI := hT.finite_right_iff.2 ‹H.FiniteIndex›
  Iso.ofEquiv (Representation.Equiv.mk (baseChangeIndLinearEquiv B hH σ hT) fun g ↦
    LinearMap.ext fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add, map_add, hy, hz]
      | tmul b f =>
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
          baseChange_apply, LinearMap.baseChange_tmul, baseChangeIndLinearEquiv_tmul_apply,
          ind_apply_apply])

/-- `baseChangeIndIso` on pure tensors: `b ⊗ f ↦ (x ↦ b ⊗ f(x))`. -/
@[simp]
theorem baseChangeIndIso_tmul_apply [LocallyCompactSpace Γ] [TopologicalSpace (B ⊗[A] indV H σ)]
    [IsModuleTopology B (B ⊗[A] indV H σ)] (b : B) (f : indV H σ) (x : Γ) :
    haveI := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
    (baseChangeIndIso B hH σ (b ⊗ₜ f) : C(Γ, B ⊗[A] U)) x = b ⊗ₜ (f : C(Γ, U)) x := by
  have := IsModuleTopology.isTopologicalAddGroup B (B ⊗[A] U)
  have hT := (default : H.RightTransversal).property
  have := hT.finite_right_iff.2 ‹H.FiniteIndex›
  have := isModuleTopology_indV_of_finiteIndex (σ.baseChange B) hH
  rw [baseChangeIndIso, Iso.ofEquiv_apply]
  exact baseChangeIndLinearEquiv_tmul_apply B hH σ hT b f x

end ContinuousRep

end TauCeti
