/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
import TauCeti.Algebra.DirectSum.Internal

/-!
# Scalar automorphisms and weight spaces of a base-changed comodule

Let `C` be a coalgebra over `k` and `M` a `C`-comodule. An automorphism `σ` of `L` over `k` acts on
the scalar extensions `L ⊗[k] M` and `L ⊗[k] C`, compatibly with the base-changed coaction. So it
carries the weight space of a group-like element `χ` of `L ⊗[k] C` into that of `σ • χ`.

Suppose that `L` is a domain and that `L ⊗[k] C` is torsion-free and spanned by its group-like
elements, so that `L ⊗[k] M` is the direct sum of its weight spaces. If `σ` fixes every group-like
element, then the weight components of the vectors `1 ⊗ m` are fixed by `σ`. So the weight vectors
which are fixed by `σ` span `L ⊗[k] M`, and they contain a basis if `L` is a field.

For an extension `K` of `L`, the map `L ⊗[k] M → K ⊗[k] M` carries weight vectors to weight vectors
in the same way.

## Main results

* `TauCeti.Comodule.baseChangeCoact_rTensor`, `TauCeti.Comodule.rTensor_mem_groupLikeWeightSpace`:
  the base-changed coaction and the weight spaces are compatible with an extension of scalars from
  `L` to `K`.
* `TauCeti.Comodule.baseChangeCoact_smul`: the base-changed coaction is equivariant.
* `TauCeti.Comodule.smul_mem_groupLikeWeightSpace`: `σ` maps the weight space of `χ` into that of
  `σ • χ`.
* `TauCeti.Comodule.span_mem_groupLikeWeightSpace_and_smul_eq_eq_top`: the weight vectors which are
  fixed by `σ` span.
* `TauCeti.Comodule.exists_basis_mem_groupLikeWeightSpace_smul_eq`: a basis of weight vectors which
  are fixed by `σ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section CommSemiring

variable {k L C M : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [AddCommMonoid C]
  [Module k C] [Coalgebra k C] [AddCommMonoid M] [Module k M] [Comodule k C M]

section Tower

variable {K : Type*} [CommSemiring K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- The base-changed coaction is compatible with a further extension of scalars `L → K`. -/
theorem baseChangeCoact_rTensor (x : L ⊗[k] M) :
    baseChangeCoact (R := k) (H := C) K ((IsScalarTower.toAlgHom k L K).toLinearMap.rTensor M x) =
      TensorProduct.map
        ((LinearMap.id : M →ₗ[k] M).baseChangeₛₗ (τ := algebraMap L K)
          fun r ↦ (IsScalarTower.algebraMap_apply k L K r).symm)
        ((LinearMap.id : C →ₗ[k] C).baseChangeₛₗ (τ := algebraMap L K)
          fun r ↦ (IsScalarTower.algebraMap_apply k L K r).symm)
        (baseChangeCoact (R := k) (H := C) L x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, baseChangeCoact_tmul, baseChangeCoact_tmul]
    induction coact (R := k) (C := C) m with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m c => simp

/-- Extending the scalars of a weight vector from `L` to `K` gives a weight vector, of weight the
extension of the group-like element. -/
theorem rTensor_mem_groupLikeWeightSpace {χ : GroupLike L (L ⊗[k] C)} {ψ : GroupLike K (K ⊗[k] C)}
    (hψ : ψ.val = (IsScalarTower.toAlgHom k L K).toLinearMap.rTensor C χ.val) {x : L ⊗[k] M}
    (hx : letI := baseChange (R := k) (H := C) (M := M) L
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) :
    letI := baseChange (R := k) (H := C) (M := M) K
    (IsScalarTower.toAlgHom k L K).toLinearMap.rTensor M x ∈
      GroupLike.weightSpace (M := K ⊗[k] M) ψ := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  let _ := baseChange (R := k) (H := C) (M := M) K
  rw [GroupLike.mem_weightSpace, baseChange_coact] at hx ⊢
  rw [baseChangeCoact_rTensor, hx, TensorProduct.map_tmul, hψ]
  congr 1 <;> exact congrFun (LinearMap.coe_baseChangeₛₗ_id (IsScalarTower.toAlgHom k L K)) _

end Tower

/-- The base-changed coaction is equivariant for the scalar action of an automorphism of `L`. -/
theorem baseChangeCoact_smul (σ : L ≃ₐ[k] L) (x : L ⊗[k] M) :
    baseChangeCoact (R := k) (H := C) L (σ • x) =
      TensorProduct.map (ScalarAut.semilinearMap (A := M) σ) (ScalarAut.semilinearMap (A := C) σ)
        (baseChangeCoact (R := k) (H := C) L x) := by
  induction x with
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, hx, hy, map_add]
  | tmul a m =>
    rw [ScalarAut.smul_tmul, baseChangeCoact_tmul, baseChangeCoact_tmul]
    induction coact (R := k) (C := C) m with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m c =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
        ScalarAut.semilinearMap_apply, ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul,
        ScalarAut.smul_tmul, map_one]

/-- **Scalar automorphisms permute weight spaces**: `σ` maps the weight space of a group-like
element `χ` into the weight space of `σ • χ`. -/
theorem smul_mem_groupLikeWeightSpace (σ : L ≃ₐ[k] L) {χ : GroupLike L (L ⊗[k] C)} {x : L ⊗[k] M}
    (hx : letI := baseChange (R := k) (H := C) (M := M) L
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    σ • x ∈ GroupLike.weightSpace (M := L ⊗[k] M) (σ • χ) := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  rw [GroupLike.mem_weightSpace, baseChange_coact] at hx ⊢
  rw [baseChangeCoact_smul, hx, TensorProduct.map_tmul, ScalarAut.semilinearMap_apply,
    ScalarAut.semilinearMap_apply, ScalarAut.val_smul]

end CommSemiring

section Domain

variable {k L C M : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [AddCommGroup C]
  [Module k C] [Coalgebra k C] [Module.IsTorsionFree L (L ⊗[k] C)] [AddCommGroup M] [Module k M]
  [Comodule k C M]

/-- Suppose that the group-like elements span `L ⊗[k] C` and that `σ` fixes them. Then the weight
vectors of `L ⊗[k] M` which are fixed by `σ` span `L ⊗[k] M`. -/
theorem span_mem_groupLikeWeightSpace_and_smul_eq_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[k] C) Set.univ = ⊤)
    {σ : L ≃ₐ[k] L} (hσ : ∀ χ : GroupLike L (L ⊗[k] C), σ • χ = χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    Submodule.span L {x : L ⊗[k] M | (∃ χ : GroupLike L (L ⊗[k] C),
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) ∧ σ • x = x} = ⊤ := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  let _ : DecidableEq (GroupLike L (L ⊗[k] C)) := Classical.decEq _
  let W : GroupLike L (L ⊗[k] C) → Submodule L (L ⊗[k] M) := GroupLike.weightSpace
  let _ : DirectSum.Decomposition W := (isInternal_groupLikeWeightSpace hC).chooseDecomposition
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a m =>
    classical
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      ← DirectSum.sum_support_decompose W (1 ⊗ₜ m)]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ ↦
      Submodule.subset_span ⟨⟨χ, SetLike.coe_mem _⟩, ?_⟩)
    -- `σ` preserves the weight spaces and fixes `1 ⊗ m`, so it fixes the components of `1 ⊗ m`
    have h := DirectSum.map_decompose_shift W W (ScalarAut.semilinearMap σ).toAddMonoidHom id
      Function.injective_id (fun χ x hx ↦ by
        rw [LinearMap.toAddMonoidHom_coe, ScalarAut.semilinearMap_apply]
        exact hσ χ ▸ smul_mem_groupLikeWeightSpace σ hx) χ (1 ⊗ₜ m)
    rwa [LinearMap.toAddMonoidHom_coe, ScalarAut.semilinearMap_apply,
      ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul, map_one] at h

end Domain

section Field

variable {k L C M : Type*} [CommRing k] [Field L] [Algebra k L] [AddCommGroup C] [Module k C]
  [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M]

/-- **A basis of fixed weight vectors.** If the group-like elements span `L ⊗[k] C` and `σ` fixes
them, then `L ⊗[k] M` has a basis of weight vectors which are fixed by `σ`. -/
theorem exists_basis_mem_groupLikeWeightSpace_smul_eq
    (hC : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[k] C) Set.univ = ⊤)
    {σ : L ≃ₐ[k] L} (hσ : ∀ χ : GroupLike L (L ⊗[k] C), σ • χ = χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    ∃ (s : Set (L ⊗[k] M)) (e : Module.Basis s L (L ⊗[k] M)) (χ : s → GroupLike L (L ⊗[k] C)),
      ∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] M) (χ i) ∧ σ • e i = e i := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  have hspan := (span_mem_groupLikeWeightSpace_and_smul_eq_eq_top (M := M) hC hσ).ge
  have h (i) := Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  choose χ hχ using fun i ↦ (h i).1
  exact ⟨_, .ofSpan hspan, χ, fun i ↦ ⟨hχ i, (h i).2⟩⟩

end Field

end TauCeti.Comodule
