/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Basic facts about indexed tensor products

A scalar that annihilates one factor annihilates the whole indexed tensor product. For the scalar
`2`, this says that if every element of one factor is its own additive inverse, then so is every
element of the indexed tensor product. That holds over a ring of characteristic two and also, for
instance, for a module of `𝔽₂`-valued cochains regarded over `ℤ`; it is how terms appearing twice
cancel in sign-free constructions on tensor powers. Over a single index, every element of a tensor
power is a pure tensor. Reindexing a tensor over a sum `ι ⊕ ι₂` along a sum of two bijections
reindexes the two blocks of `PiTensorProduct.tmulEquiv` separately.

## Main results

* `PiTensorProduct.smul_eq_zero_of_forall_smul_eq_zero`: a scalar that annihilates one factor
  annihilates every element of the indexed tensor product.
* `PiTensorProduct.reindex_sumCongr_tmulEquiv`: reindexing along a sum of bijections acts block by
  block on `PiTensorProduct.tmulEquiv`.
* `TauCeti.PiTensorProduct.exists_eq_tprod_of_subsingleton`: over a single index, every element
  of a tensor power is a pure tensor.
-/

public section

open Function
open scoped TensorProduct

universe uι uR uM

namespace PiTensorProduct

variable {ι : Type uι} {R : Type uR} [CommSemiring R] {M : ι → Type uM}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- If the scalar `r` annihilates the factor at `i`, then it annihilates every element of the
indexed tensor product. No hypothesis is needed on the other factors. -/
theorem smul_eq_zero_of_forall_smul_eq_zero (x : ⨂[R] i, M i) (i : ι) {r : R}
    (hr : ∀ m : M i, r • m = 0) : r • x = 0 := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod s m =>
    have h := (tprod R).map_update_smul m i r (m i)
    rw [update_eq_self, hr, MultilinearMap.map_update_zero, RingHom.id_apply] at h
    rw [smul_comm, ← h, smul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- Reindexing a tensor over `ι ⊕ ι₂` along a sum of two bijections reindexes the two blocks of
`tmulEquiv` separately. -/
theorem reindex_sumCongr_tmulEquiv {ι₂ κ κ₂ N : Type*} [AddCommMonoid N] [Module R N]
    (e : ι ≃ κ) (e₂ : ι₂ ≃ κ₂) (x : ⨂[R] _ : ι, N) (y : ⨂[R] _ : ι₂, N) :
    reindex R (fun _ ↦ N) (e.sumCongr e₂) (tmulEquiv R N (x ⊗ₜ y)) =
      tmulEquiv R N (reindex R (fun _ ↦ N) e x ⊗ₜ reindex R (fun _ ↦ N) e₂ y) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s b =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, tmulEquiv_apply,
        reindex_tprod]
      congr 3
      funext k
      rcases k with i | j <;> simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']

end PiTensorProduct

namespace TauCeti.PiTensorProduct

variable {ι : Type uι} {R : Type uR} {M : Type uM} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a single index `i₀`, every element of a tensor power of `M` is a pure tensor
`tprod R fun _ ↦ y`. -/
theorem exists_eq_tprod_of_subsingleton [Subsingleton ι] (i₀ : ι) (x : ⨂[R] _ : ι, M) :
    ∃ y, x = PiTensorProduct.tprod R fun _ ↦ y :=
  ⟨_, ((PiTensorProduct.subsingletonEquiv i₀).symm_apply_apply x).symm.trans
    (PiTensorProduct.subsingletonEquiv_symm_apply' _ _)⟩

end TauCeti.PiTensorProduct
