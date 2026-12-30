/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass

/-!
# Scalar automorphisms acting on isometries

Scalar automorphisms act on the isometry group of a scalar extension by conjugation.
Open the scope `LinearMap.BilinForm` to use this action.
-/

public section

open TauCeti
open LinearMap (BilinForm)
open scoped TensorProduct LinearEquiv

namespace LinearMap.BilinForm

variable {k L V : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [AddCommMonoid V] [Module k V]

/-- The scalar automorphism group acts on the isometry group of `B_L` by conjugation. -/
noncomputable scoped instance isometryGroupGaloisAction (B : BilinForm k V) :
    MulDistribMulAction (L ≃ₐ[k] L) (isometryGroup (B.baseChange L)) :=
  letI : SMul (L ≃ₐ[k] L) (isometryGroup (B.baseChange L)) :=
    ⟨fun σ e ↦ ⟨σ • (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V), mem_isometryGroup_iff.2 fun x y ↦ by
      rw [LinearEquiv.conj_smul_apply, LinearEquiv.conj_smul_apply,
        baseChange_smul_smul,
        isometryGroup_map_app, ← baseChange_smul_smul,
        ScalarAut.smul_inv_smul_tensor, ScalarAut.smul_inv_smul_tensor]⟩⟩
  Subtype.coe_injective.mulDistribMulAction (isometryGroup (B.baseChange L)).subtype
    (fun _ _ ↦ rfl)

/-- The scalar action on the isometry group is the conjugation action on the linear
automorphisms. -/
@[simp]
theorem _root_.AlgEquiv.coe_smul_isometryGroup {B : BilinForm k V} (σ : L ≃ₐ[k] L)
    (e : isometryGroup (B.baseChange L)) :
    ((σ • e : isometryGroup (B.baseChange L)) : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) =
      σ • (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) :=
  (rfl)

end LinearMap.BilinForm
