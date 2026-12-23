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
cancel in sign-free constructions on tensor powers. Over a single index, the tensor product is its
one factor: factorwise maps are their component there, and every element of a tensor power is a
pure tensor. Reindexing a tensor over a sum `ι ⊕ ι₂` along a sum of two bijections reindexes the
two blocks of `PiTensorProduct.tmulEquiv` separately.

## Main results

* `PiTensorProduct.smul_eq_zero_of_forall_smul_eq_zero`: a scalar that annihilates one factor
  annihilates every element of the indexed tensor product.
* `PiTensorProduct.reindex_sumCongr_tmulEquiv`: reindexing along a sum of bijections acts block by
  block on `PiTensorProduct.tmulEquiv`.
* `PiTensorProduct.subsingletonEquiv_map`: over a single index, a factorwise map is its component
  at that index.
* `PiTensorProduct.reindex_perm_comp`: composing permutation reindexings of a constant family;
  `PiTensorProduct.reindex_perm_pow`: their powers.
* `PiTensorProduct.induction_on_int`: over `ℤ`, a property closed under sums and negatives that
  holds on pure tensors holds everywhere.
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

/-- On a tensor product with a single factor `i₀`, `PiTensorProduct.subsingletonEquiv` turns a
factorwise map into its component at `i₀`. -/
theorem subsingletonEquiv_map [Subsingleton ι] (i₀ : ι) {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i) (x : ⨂[R] i, M i) :
    subsingletonEquiv i₀ (map f x) = f i₀ (subsingletonEquiv i₀ x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m => simp only [map_smul, map_tprod, subsingletonEquiv_apply_tprod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Induction over the integers.** Over `ℤ` the pure tensors generate an indexed tensor product
as an additive group, so a property closed under sums and negatives that holds on pure tensors
holds everywhere. Unlike `PiTensorProduct.induction_on`, there is no case for scalar multiples,
so it applies even when the `Module ℤ` instances on the factors are not definitionally the
canonical `AddCommGroup.toIntModule` (they are always propositionally equal). -/
@[elab_as_elim]
theorem induction_on_int {ι : Type uι} {M : ι → Type uM} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℤ (M i)] {motive : (⨂[ℤ] i, M i) → Prop} (z : ⨂[ℤ] i, M i)
    (tprod : ∀ x, motive (tprod ℤ x)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction r using Int.induction_on with
    | zero => simpa using add _ _ (tprod x) (neg _ (tprod x))
    | succ n ih => rw [add_smul, one_smul]; exact add _ _ ih (tprod x)
    | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact add _ _ ih (neg _ (tprod x))
  | add a b ha hb => exact add a b ha hb

section

variable {ι : Type uι} (R : Type uR) [CommSemiring R]
  (M : Type uM) [AddCommMonoid M] [Module R M]

/-- Composing reindexings of a constant tensor family corresponds to multiplying the
permutations, with the right permutation applied first. -/
theorem reindex_perm_comp (a b : Equiv.Perm ι) :
    (reindex R (fun _ : ι ↦ M) a).toLinearMap ∘ₗ (reindex R (fun _ : ι ↦ M) b).toLinearMap =
      (reindex R (fun _ : ι ↦ M) (a * b)).toLinearMap := by
  rw [Equiv.Perm.mul_def, ← reindex_trans]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]

/-- Powers of the reindexing of a constant tensor family by a permutation are the reindexings by
its powers. -/
theorem reindex_perm_pow (a : Equiv.Perm ι) (k : ℕ) :
    (reindex R (fun _ : ι ↦ M) a).toLinearMap ^ k =
      (reindex R (fun _ : ι ↦ M) (a ^ k)).toLinearMap := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Equiv.Perm.one_def, reindex_refl]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, reindex_perm_comp]

end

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
