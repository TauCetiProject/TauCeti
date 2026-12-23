/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.LinearAlgebra.Coevaluation

/-!
# Coevaluation of finite projective comodules

Let `M` be a finite projective right comodule over a Hopf algebra `H` over a commutative semiring
`R`. The canonical element `TauCeti.coevaluationTensor R M` of `M ⊗ Mᵛ` is coinvariant for the
diagonal coaction, so `r ↦ r • coevaluationTensor R M` is a morphism of comodules from the trivial
comodule `R` to `M ⊗ Mᵛ`. It is the companion of the evaluation `Mᵛ ⊗ M → R`, which is
`TauCeti.Comodule.Hom.contractLeft`. The two morphisms make `Mᵛ` a right dual of `M`.

The Hopf algebra need not be commutative, and its antipode need not be bijective.

## Main declarations

* `TauCeti.Comodule.tensorCoact_coevaluationTensor`: the coevaluation tensor is coinvariant.
* `TauCeti.Comodule.Hom.coevaluation`: coevaluation as a morphism of comodules.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Section 2.10 and Section 5.3.
-/

public section

open TensorProduct

namespace TauCeti.Comodule

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M]

/-- Read a tensor in `(M ⊗ Mᵛ) ⊗ H` as a linear map `M → M ⊗ H`, by evaluation of the dual
factor. -/
private noncomputable def evalDual :
    (M ⊗[R] Module.Dual R M) ⊗[R] H →ₗ[R] M →ₗ[R] M ⊗[R] H :=
  dualTensorHom R M (M ⊗[R] H) ∘ₗ
    ((TensorProduct.comm R M (Module.Dual R M)).rTensor H ≪≫ₗ
      TensorProduct.assoc R (Module.Dual R M) M H).toLinearMap

private theorem evalDual_tmul (t : M ⊗[R] Module.Dual R M) (h : H) (x : M) :
    evalDual (t ⊗ₜ[R] h) x = dualTensorHom R M M (TensorProduct.comm R _ _ t) x ⊗ₜ[R] h := by
  induction t using TensorProduct.inductionOn with
  | tmul m φ => simp [evalDual, TensorProduct.smul_tmul']
  | add t t' ht ht' => simp only [add_tmul, map_add, LinearMap.add_apply, ht, ht']

private theorem evalDual_tensorCombine (a : M ⊗[R] H) (b : Module.Dual R M ⊗[R] H) (x : M) :
    evalDual (tensorCombine (R := R) (C := H) (a ⊗ₜ[R] b)) x =
      (LinearMap.mul' R H).lTensor M
        (TensorProduct.assoc R M H H (a ⊗ₜ[R] dualTensorHom R M H b x)) := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [add_tmul, map_add, LinearMap.add_apply, ha, ha']
  | tmul m c =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [tmul_add, map_add, LinearMap.add_apply, hb, hb']
    | tmul φ d => simp [evalDual_tmul, TensorProduct.smul_tmul]

private theorem evalDual_injective [Module.Finite R M] [Module.Projective R M] :
    Function.Injective (evalDual (R := R) (H := H) (M := M)) :=
  dualTensorHom_bijective.1.comp (LinearEquiv.injective _)

variable [Comodule R H M]

/-- Multiplying the coefficients of the iterated coaction, after the antipode on the second one,
gives the trivial coefficient. -/
private theorem lTensor_mul_map_coact_antipode_coact (x : M) :
    (LinearMap.mul' R H).lTensor M (TensorProduct.assoc R M H H
      (TensorProduct.map (coact (R := R) (C := H) (M := M)) (HopfAlgebra.antipode R)
        (coact (R := R) (C := H) x))) = x ⊗ₜ[R] (1 : H) := by
  have h (z : (M ⊗[R] H) ⊗[R] H) :
      TensorProduct.assoc R M H H ((HopfAlgebra.antipode R).lTensor (M ⊗[R] H) z) =
        ((HopfAlgebra.antipode R).lTensor H).lTensor M (TensorProduct.assoc R M H H z) := by
    simp [LinearMap.lTensor_tensor]
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, h, coassoc_apply,
    ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc,
    HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.lTensor_comp_apply, lTensor_counit_coact]
  simp

variable [Module.Finite R M] [Module.Projective R M]

attribute [local instance] dual

private theorem evalDual_tensorCoact (t : M ⊗[R] Module.Dual R M) (x : M) :
    evalDual (tensorCoact (R := R) (C := H) t) x =
      (LinearMap.mul' R H).lTensor M (TensorProduct.assoc R M H H
        (TensorProduct.map (coact (R := R) (C := H) (M := M)) (HopfAlgebra.antipode R)
          ((dualTensorHom R M M (TensorProduct.comm R _ _ t)).rTensor H
            (coact (R := R) (C := H) x)))) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, ht, ht']
  | tmul m φ =>
    rw [tensorCoact_tmul, dual_coact, evalDual_tensorCombine, dualTensorHom_dualCoact_apply,
      matrixCoefficient_def]
    induction coact (R := R) (C := H) x using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, tmul_add, hy, hz]
    | tmul y c => simp [← TensorProduct.smul_tmul']

variable (R H M) in
/-- The coevaluation tensor of a finite projective comodule is coinvariant for the diagonal
coaction on `M ⊗ Mᵛ`. -/
theorem tensorCoact_coevaluationTensor :
    tensorCoact (R := R) (C := H) (coevaluationTensor R M) =
      coevaluationTensor R M ⊗ₜ[R] (1 : H) := by
  apply evalDual_injective
  ext x
  rw [evalDual_tensorCoact, evalDual_tmul, dualTensorHom_comm_coevaluationTensor,
    LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.id_apply,
    lTensor_mul_map_coact_antipode_coact]

attribute [local instance] tensor

variable (R H M) in
/-- **Coevaluation is a morphism of comodules.** For a finite projective comodule `M` over a Hopf
algebra, `r ↦ r • coevaluationTensor R M` is a morphism from the trivial comodule `R` to
`M ⊗ Mᵛ`. -/
noncomputable def Hom.coevaluation :
    letI : Comodule R H R := trivial
    Hom R H R (M ⊗[R] Module.Dual R M) :=
  letI : Comodule R H R := trivial
  { toLinearMap := LinearMap.toSpanSingleton R _ (coevaluationTensor R M)
    map_coact := by
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, trivial_coact_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, tensor_coact, LinearMap.toSpanSingleton_apply, one_smul,
        tensorCoact_coevaluationTensor] }

/-- The linear map underlying the coevaluation morphism sends `1` to the coevaluation tensor. -/
@[simp]
theorem Hom.coevaluation_toLinearMap :
    letI : Comodule R H R := trivial
    (Hom.coevaluation R H M).toLinearMap =
      LinearMap.toSpanSingleton R _ (coevaluationTensor R M) :=
  (rfl)

/-- The coevaluation morphism sends `r` to `r • coevaluationTensor R M`. -/
@[simp]
theorem Hom.coevaluation_apply (r : R) :
    letI : Comodule R H R := trivial
    Hom.coevaluation R H M r = r • coevaluationTensor R M :=
  (rfl)

end TauCeti.Comodule
