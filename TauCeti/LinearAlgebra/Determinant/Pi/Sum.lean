/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.Determinant.Pi.Basic
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# Ordered determinant lines of a disjoint union of families

Let `U` be a family of finite-dimensional spaces indexed by a disjoint union `ι₁ ⊕ ι₂`, and let
`e₁ : Fin m ≃ ι₁` and `e₂ : Fin n ≃ ι₂` be enumerations of the two parts. Listing the factors of
`ι₁` in the order of `e₁` and then those of `ι₂` in the order of `e₂` is the enumeration
`finSumFinEquiv.symm.trans (e₁.sumCongr e₂)` of `ι₁ ⊕ ι₂`. Its ordered determinant isomorphism
(`TauCeti.detLinePiOrderedEquiv`) is assembled from the ordered isomorphisms of the two parts and
the binary isomorphism `det V ⊗ det W ≃ det (V × W)` (`TauCeti.detLineProdEquiv`), through
`Πᵢ U i ≃ (Πᵢ U (inl i)) × (Πⱼ U (inr j))` (`LinearEquiv.sumPiEquivProdPi`) and the splitting of the
tensor product over `ι₁ ⊕ ι₂` (`PiTensorProduct.tmulEquivDep`)
(`TauCeti.detLinePiOrderedEquiv_finSumFinEquiv_symm_trans_sumCongr`).

This is the iterated associativity of ordered determinant lines: the ordered isomorphism of a
concatenation of blocks of factors is that of the blocks, followed by the binary isomorphism of
the two blocks. For example the determinant line of the operators on the pieces of a broken
configuration, ordered piece by piece, splits along any decomposition of the configuration into an
initial and a final segment.

## Main results

* `TauCeti.detLinePiOrderedEquiv_finSumFinEquiv_symm_trans_sumCongr`: the ordered determinant
  isomorphism of the concatenation of two enumerations is the binary isomorphism of the ordered
  determinant isomorphisms of the two parts.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

variable (K : Type*) [Field K] {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  (U : ι₁ ⊕ ι₂ → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

variable [Fintype ι₁] [Fintype ι₂] [∀ i, FiniteDimensional K (U i)] {m n : ℕ}

/-- **Iterated associativity of ordered determinant lines.** List the factors of a family indexed
by `ι₁ ⊕ ι₂` by those of `ι₁` in the order of `e₁`, followed by those of `ι₂` in the order of `e₂`.
The ordered determinant isomorphism of this enumeration sends `x ⊗ y`, for `x` and `y` in the
tensor products of the determinant lines of the two parts, to the image under
`Πᵢ U (inl i) × Πⱼ U (inr j) ≃ Πₖ U k` of the binary product (`TauCeti.detLineProdEquiv`) of the
ordered determinant isomorphisms of `x` and `y`. -/
theorem detLinePiOrderedEquiv_finSumFinEquiv_symm_trans_sumCongr (e₁ : Fin m ≃ ι₁)
    (e₂ : Fin n ≃ ι₂) (x : ⨂[K] i, detLine K (U (.inl i)))
    (y : ⨂[K] j, detLine K (U (.inr j))) :
    detLinePiOrderedEquiv K U (finSumFinEquiv.symm.trans (e₁.sumCongr e₂))
        (PiTensorProduct.tmulEquivDep K (fun i ↦ detLine K (U i)) (x ⊗ₜ y)) =
      (LinearEquiv.sumPiEquivProdPi K ι₁ ι₂ U).symm.detLineCongr
        (detLineProdEquiv K _ _ (detLinePiOrderedEquiv K (fun i ↦ U (.inl i)) e₁ x ⊗ₜ
          detLinePiOrderedEquiv K (fun j ↦ U (.inr j)) e₂ y)) := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | smul_tprod r a =>
  induction y using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | smul_tprod s b =>
    simp only [TensorProduct.smul_tmul_smul, map_smul]
    refine congrArg _ (Subtype.ext ?_)
    -- Both sides are the exterior product of the images of the `a i` in the order of `e₁`,
    -- followed by that of the images of the `b j` in the order of `e₂`.
    rw [PiTensorProduct.tmulEquivDep_apply, coe_detLinePiOrderedEquiv_tprod,
      LinearEquiv.coe_detLineCongr, coe_detLineProdEquiv_tmul_eq_mul,
      coe_detLinePiOrderedEquiv_tprod, coe_detLinePiOrderedEquiv_tprod, map_mul, List.ofFn_add,
      List.prod_append]
    -- `List.ofFn_add` lists the first `m` positions through `Fin.castLE`, that is `Fin.castAdd`.
    have hk (k : Fin m) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right m n) k) =
        (.inl k : Fin m ⊕ Fin n) := finSumFinEquiv_symm_apply_castAdd k
    simp only [map_list_prod, List.map_ofFn]
    congr 1 <;> refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_)) <;>
      simp only [Function.comp_apply]
    · rw [Equiv.trans_apply, hk, Equiv.sumCongr_apply, Sum.map_inl,
        ← LinearEquiv.sumPiEquivProdPi_symm_comp_inl_comp_single, ← ExteriorAlgebra.map_comp_map,
        ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply]
    · rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, ← LinearEquiv.sumPiEquivProdPi_symm_comp_inr_comp_single,
        ← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
        AlgHom.comp_apply]

end TauCeti
