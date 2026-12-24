/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut

/-!
# Scalar automorphisms and weight spaces of a base-changed comodule

Let `C` be a coalgebra over `k` and `M` a `C`-comodule. An automorphism `σ` of `L` over `k` acts on
the scalar extensions `L ⊗[k] M` and `L ⊗[k] C`, compatibly with the base-changed coaction. So it
carries the weight space of a group-like element `χ` of `L ⊗[k] C` into that of `σ • χ`.

Suppose that `k` and `L` are fields and that the group-like elements span `L ⊗[k] C`, so that
`L ⊗[k] M` is the direct sum of its weight spaces. If `σ` fixes every group-like element, then
`L ⊗[k] M` has a basis of weight vectors which are fixed by `σ`: the weight components of the
vectors `1 ⊗ m` are fixed by `σ`.

## Main results

* `TauCeti.Comodule.baseChangeCoact_smul`: the base-changed coaction is equivariant.
* `TauCeti.Comodule.smul_mem_groupLikeWeightSpace`: `σ` maps the weight space of `χ` into that of
  `σ • χ`.
* `TauCeti.Comodule.exists_basis_mem_groupLikeWeightSpace_smul_eq`: a basis of weight vectors which
  are fixed by `σ`.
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

section Field

variable {k L C M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup C] [Module k C]
  [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M]

/-- Suppose that the group-like elements span `L ⊗[k] C` and that `σ` fixes them. Then the weight
vectors of `L ⊗[k] M` which are fixed by `σ` span `L ⊗[k] M`. -/
theorem span_mem_groupLikeWeightSpace_smul_eq
    (hC : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[k] C) Set.univ = ⊤)
    {σ : L ≃ₐ[k] L} (hσ : ∀ χ : GroupLike L (L ⊗[k] C), σ • χ = χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    Submodule.span L {x : L ⊗[k] M | (∃ χ : GroupLike L (L ⊗[k] C),
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) ∧ σ • x = x} = ⊤ := by
  classical
  let _ := baseChange (R := k) (H := C) (M := M) L
  let W : GroupLike L (L ⊗[k] C) → Submodule L (L ⊗[k] M) := GroupLike.weightSpace
  have hstable (χ : GroupLike L (L ⊗[k] C)) (x : L ⊗[k] M) (hx : x ∈ W χ) :
      ScalarAut.semilinearMap σ x ∈ W χ := by
    rw [ScalarAut.semilinearMap_apply]
    exact hσ χ ▸ smul_mem_groupLikeWeightSpace σ hx
  -- the action of `σ` on the direct sum of the weight spaces
  let T : (Π₀ χ, W χ) →+ Π₀ χ, W χ := DFinsupp.mapRange.addMonoidHom fun χ ↦
    ((ScalarAut.semilinearMap σ).restrict (hstable χ)).toAddMonoidHom
  let S : (Π₀ χ, W χ) →+ L ⊗[k] M := DFinsupp.sumAddHom fun χ ↦ (W χ).subtype.toAddMonoidHom
  have hS : Function.Injective S := (iSupIndep_groupLikeWeightSpace_of_groupLikeSetSpan_eq_top
    (M := L ⊗[k] M) hC).dfinsupp_lsum_injective
  have hST (f : Π₀ χ, W χ) : S (T f) = σ • S f := by
    rw [← ScalarAut.semilinearMap_apply]
    refine DFunLike.congr_fun (f := S.comp T)
      (g := (ScalarAut.semilinearMap (A := M) σ).toAddMonoidHom.comp S)
      (DFinsupp.addHom_ext fun χ x ↦ ?_) f
    simp only [S, T, AddMonoidHom.comp_apply, DFinsupp.mapRange.addMonoidHom_apply,
      DFinsupp.mapRange_single, DFinsupp.sumAddHom_single]
    -- both sides are `σ` applied to the vector `x`
    rfl
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a m =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨f, hf⟩ : ∃ f, S f = 1 ⊗ₜ m := by
      have h : (1 : L) ⊗ₜ[k] m ∈ ⨆ χ, W χ :=
        iSup_groupLikeWeightSpace_eq_top (M := L ⊗[k] M) hC ▸ Submodule.mem_top
      exact (Submodule.mem_iSup_iff_exists_dfinsupp _ _).mp h
    -- the components of `1 ⊗ m` are fixed by `σ`
    have hTf : T f = f := hS (by rw [hST, hf, ScalarAut.smul_tmul, map_one])
    rw [← hf]
    refine Submodule.dfinsuppSumAddHom_mem _ _ _ fun χ _ ↦
      Submodule.subset_span ⟨⟨χ, (f χ).property⟩, ?_⟩
    rw [← ScalarAut.semilinearMap_apply]
    exact congr(($hTf χ : L ⊗[k] M))

/-- **A basis of fixed weight vectors.** If the group-like elements span `L ⊗[k] C` and `σ` fixes
them, then `L ⊗[k] M` has a basis of weight vectors which are fixed by `σ`. -/
theorem exists_basis_mem_groupLikeWeightSpace_smul_eq
    (hC : Subcoalgebra.groupLikeSetSpan (R := L) (C := L ⊗[k] C) Set.univ = ⊤)
    {σ : L ≃ₐ[k] L} (hσ : ∀ χ : GroupLike L (L ⊗[k] C), σ • χ = χ) :
    letI := baseChange (R := k) (H := C) (M := M) L
    ∃ (s : Set (L ⊗[k] M)) (e : Module.Basis s L (L ⊗[k] M)) (χ : s → GroupLike L (L ⊗[k] C)),
      ∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] M) (χ i) ∧ σ • e i = e i := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  have hspan := (span_mem_groupLikeWeightSpace_smul_eq (M := M) hC hσ).ge
  have h (i) := Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  choose χ hχ using fun i ↦ (h i).1
  exact ⟨_, .ofSpan hspan, χ, fun i ↦ ⟨hχ i, (h i).2⟩⟩

end Field

end TauCeti.Comodule
