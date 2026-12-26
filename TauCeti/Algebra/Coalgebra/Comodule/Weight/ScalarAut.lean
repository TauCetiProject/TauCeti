/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Coalgebra.Comodule.Weight.BaseChange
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

## Main results

* `TauCeti.Comodule.baseChangeCoact_smul`: the base-changed coaction is equivariant.
* `TauCeti.Comodule.smul_mem_groupLikeWeightSpace`: `σ` maps the weight space of `χ` into that of
  `σ • χ`.
* `TauCeti.Comodule.span_mem_groupLikeWeightSpace_and_smul_eq_eq_top`: the weight vectors which are
  fixed by `σ` span.
* `TauCeti.Comodule.exists_basis_mem_groupLikeWeightSpace_smul_eq`: a basis of weight vectors which
  are fixed by `σ`.
* `TauCeti.Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace_smul_eq`: a group-like
  element fixed by `σ` is the weight of a nonzero vector, fixed by `σ`, of the scalar extension of a
  finite-dimensional subcomodule of the regular comodule.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section CommSemiring

variable {k L C M : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [AddCommMonoid C]
  [Module k C] [Coalgebra k C] [AddCommMonoid M] [Module k M] [Comodule k C M]

/-- The base-changed coaction is equivariant for the scalar action of an automorphism of `L`. -/
theorem baseChangeCoact_smul (σ : L ≃ₐ[k] L) (x : L ⊗[k] M) :
    baseChangeCoact (R := k) (H := C) L (σ • x) =
      TensorProduct.map (ScalarAut.semilinearMap (A := M) σ) (ScalarAut.semilinearMap (A := C) σ)
        (baseChangeCoact (R := k) (H := C) L x) := by
  have h := baseChangeCoact_rTensor (H := C) (σ : L →ₐ[k] L) x
  rw [LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap, ScalarAut.tensorProductMap_eq_smul] at h
  rw [h]
  induction baseChangeCoact (R := k) (H := C) L x with
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul y z =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.coe_baseChangeₛₗ_id,
      LinearMap.coe_baseChangeₛₗ_id, LinearMap.rTensor_def, LinearMap.rTensor_def,
      AlgEquiv.toAlgHom_toLinearMap, ScalarAut.tensorProductMap_eq_smul,
      ScalarAut.tensorProductMap_eq_smul, ScalarAut.semilinearMap_apply,
      ScalarAut.semilinearMap_apply]

/-- **Scalar automorphisms permute weight spaces**: `σ` maps the weight space of a group-like
element `χ` into the weight space of `σ • χ`. -/
theorem smul_mem_groupLikeWeightSpace (σ : L ≃ₐ[k] L) {χ : GroupLike L (L ⊗[k] C)} {x : L ⊗[k] M}
    (hx : letI := baseChange (R := k) (H := C) (M := M) L
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    σ • x ∈ GroupLike.weightSpace (M := L ⊗[k] M) (σ • χ) := by
  have h := rTensor_mem_groupLikeWeightSpace (σ : L →ₐ[k] L) (χ := χ) (ψ := σ • χ) (by
    rw [ScalarAut.val_smul, LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap,
      ScalarAut.tensorProductMap_eq_smul]) hx
  rwa [LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap,
    ScalarAut.tensorProductMap_eq_smul] at h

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

section Regular

variable {k C K : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] [CommRing K]
  [Algebra k K]

/-- If an automorphism `σ` of `K` over `k` fixes the group-like element `χ` of `K ⊗[k] C`, there is
a finite-dimensional subcomodule `N` of the regular comodule `C` such that `K ⊗[k] N` contains a
nonzero vector of weight `χ` which is fixed by `σ`. -/
theorem exists_finite_subcomodule_mem_groupLikeWeightSpace_smul_eq [Nontrivial K] {σ : K ≃ₐ[k] K}
    {χ : GroupLike K (K ⊗[k] C)} (hχ : σ • χ = χ) :
    ∃ N : Subcomodule k C C, Module.Finite k N ∧
      letI := baseChange (R := k) (H := C) (M := N) K
      ∃ x ∈ GroupLike.weightSpace (M := K ⊗[k] N) χ, x ≠ 0 ∧ σ • x = x := by
  obtain ⟨N, hN, x, hx, hxχ⟩ := exists_finite_subcomodule_mem_groupLikeWeightSpace χ
  refine ⟨N, hN, x, hx, ?_, ?_⟩
  · rintro rfl
    exact χ.isGroupLikeElem_val.ne_zero (by rw [← hxχ, map_zero])
  · refine Module.Flat.lTensor_preserves_injective_linearMap _ N.subtype_injective ?_
    rw [← LinearMap.baseChange_eq_lTensor,
      ScalarAut.map_smul_eq_of_forall_one_tmul σ _ (ScalarAut.semilinearMap σ) (fun _ ↦ by
        rw [LinearMap.baseChange_tmul, ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul,
          map_one]),
      hxχ, ScalarAut.semilinearMap_apply, ← ScalarAut.val_smul, hχ]

end Regular

end TauCeti.Comodule
