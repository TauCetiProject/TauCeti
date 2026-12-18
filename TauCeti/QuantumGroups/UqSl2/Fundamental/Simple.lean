/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Fundamental.Rep
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simplicity of the fundamental Uq(sl₂)-module

The fundamental representation acts through the full algebra of `2 × 2` matrices. Consequently,
every nonzero invariant subspace contains every vector: a matrix can send either nonzero coordinate
of a chosen vector to an arbitrary target vector. This proves simplicity at every parameter for
which the fundamental representation is defined, without a generic-parameter hypothesis.

The original ladder-basis coordinate equivalence identifies the positive highest-weight-one
module with this column module. Hence L₁⁺ is also simple at every admissible parameter.
No orthonormal basis or generic-parameter assumption is required.

## Main results

* `TauCeti.UqSl2.fundamentalRep_isSimpleModule`: the module defined by the fundamental
  representation is simple.
* `TauCeti.UqSl2.fundamentalLadderEquiv`: the native L₁⁺ action equivalence at β=1.
* `TauCeti.UqSl2.LadderModule.isSimpleModule_one`: native L₁⁺ simplicity.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.UqSl2

private theorem isSimpleModule_matrix_fin_two :
    IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) := by
  let b := Pi.basisFun ℂ (Fin 2)
  let σ : Matrix (Fin 2) (Fin 2) ℂ →+* Module.End ℂ (Fin 2 → ℂ) :=
    (Matrix.toLinAlgEquiv b).toRingEquiv.toRingHom
  let l : (Fin 2 → ℂ) →ₛₗ[σ] (Fin 2 → ℂ) :=
    { toFun := id
      map_add' := by simp
      map_smul' := by
        intro A v
        change A *ᵥ v = Matrix.toLinAlgEquiv b A v
        rw [Matrix.toLinAlgEquiv_apply]
        ext i
        fin_cases i <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] }
  let : RingHomSurjective σ := ⟨(Matrix.toLinAlgEquiv b).surjective⟩
  exact (l.isSimpleModule_iff_of_bijective
    ⟨Function.injective_id, Function.surjective_id⟩).mpr inferInstance

/-- The two-dimensional module defined by the fundamental representation is simple for every
admissible parameter. -/
theorem fundamentalRep_isSimpleModule (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    letI : Module (UqSl2 q) (Fin 2 → ℂ) :=
      Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq β).toRingHom
    IsSimpleModule (UqSl2 q) (Fin 2 → ℂ) := by
  let : Module (UqSl2 q) (Fin 2 → ℂ) :=
    Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq β).toRingHom
  let σ := (fundamentalRep q hq β).toRingHom
  let l : (Fin 2 → ℂ) →ₛₗ[σ] (Fin 2 → ℂ) :=
    { toFun := id
      map_add' := by simp
      map_smul' := by intros; rfl }
  let : RingHomSurjective σ := ⟨fundamentalRep_surjective q hq β⟩
  let : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) :=
    isSimpleModule_matrix_fin_two
  exact (l.isSimpleModule_iff_of_bijective
    ⟨Function.injective_id, Function.surjective_id⟩).mpr inferInstance


/-- Original ladder coordinates intertwine the fundamental matrix action at β=1. -/
theorem fundamentalLadderCoordinates_smul (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (x : UqSl2 q) (v : LadderModule q 1 1),
    (LadderModule.basis q 1 1).equivFun (x • v) =
      fundamentalRep q hq 1 x *ᵥ (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro x v
  rw [LadderModule.smul_def, fundamentalRep_one_eq_toMatrixAlgEquiv_basis]
  simpa [AlgHom.comp_apply, LinearMap.toMatrixAlgEquiv, Module.Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr (LadderModule.basis q 1 1)
      (LadderModule.basis q 1 1) (LadderModule.rep q 1 1 x) v).symm

/-- The native positive ladder module L₁⁺ is equivalent to the fundamental column module. -/
def fundamentalLadderEquiv (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    letI : Module (UqSl2 q) (Fin 2 → ℂ) :=
      Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom
    LadderModule q 1 1 ≃ₗ[UqSl2 q] (Fin 2 → ℂ) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let : Module (UqSl2 q) (Fin 2 → ℂ) :=
    Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom
  exact { (LadderModule.basis q 1 1).equivFun.toAddEquiv with
    map_smul' := fun x v => fundamentalLadderCoordinates_smul q hq x v }

/-- The action equivalence uses the original ladder-basis coordinates. -/
theorem fundamentalLadderEquiv_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (v : LadderModule q 1 1),
    letI : Module (UqSl2 q) (Fin 2 → ℂ) :=
      Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom
    fundamentalLadderEquiv q hq v = (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro v
  rfl

/-- The inverse action equivalence reconstructs the original ladder-basis vector. -/
theorem fundamentalLadderEquiv_symm_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (w : Fin 2 → ℂ),
    letI : Module (UqSl2 q) (Fin 2 → ℂ) :=
      Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom
    (fundamentalLadderEquiv q hq).symm w = (LadderModule.basis q 1 1).equivFun.symm w := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro w
  rfl

/-- The positive highest-weight-one ladder module is simple at every admissible parameter. -/
theorem LadderModule.isSimpleModule_one (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    IsSimpleModule (UqSl2 q) (LadderModule q 1 1) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let : Module (UqSl2 q) (Fin 2 → ℂ) :=
    Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom
  let : IsSimpleModule (UqSl2 q) (Fin 2 → ℂ) := fundamentalRep_isSimpleModule q hq 1
  exact IsSimpleModule.congr (fundamentalLadderEquiv q hq)

end TauCeti.UqSl2
