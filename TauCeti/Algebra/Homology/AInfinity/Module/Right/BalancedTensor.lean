/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The balanced tensor product of a differential module with an `A∞` module

Let `(A, dA)` and `(B, dB)` be differential algebras over a ring of characteristic two, and `Q` an
ungraded `A∞` right module over `A` which is also a left `B`-module, such that `m₁` satisfies the
Leibniz rule for the left action of `B` and the operations `m_{n+1}`, `n ≥ 1`, are left `B`-linear
(`TauCeti.UngradedAInfinityRightModule.IsLeftDG`). For a differential right `B`-module `(M, dM)`,
the tensor product `M ⊗_B Q` is again an `A∞` right module over `A`
(`TauCeti.UngradedAInfinityRightModule.balancedTensor`), with operations

`m₁(x ⊗ q) = dM x ⊗ q + x ⊗ m₁ q` and `m_{n+1}(x ⊗ q, a₁, …, aₙ) = x ⊗ m_{n+1}(q, a₁, …, aₙ)`

for `n ≥ 1`. So its differential is the tensor differential
`TauCeti.BalancedTensorProduct.ungradedDifferential`. On pure tensors the `A∞` relation of length
`n` is `x` tensored with the relation of `Q`, plus the term `dM x ⊗ m_{n+1}(q, a₁, …, aₙ)` twice,
from `m₁` acting before and after `m_{n+1}`; these cancel in characteristic two.

A map of differential right `B`-modules `f : M → M'` induces the strict morphism `f ⊗ 1` of `A∞`
modules (`TauCeti.UngradedAInfinityRightModuleHom.balancedRTensor`), functorially in `f`.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.IsLeftDG`: the compatibility of the operations with a left
  action of a differential algebra.
* `TauCeti.UngradedAInfinityRightModule.balancedTensor`: the `A∞` module `M ⊗_B Q`.
* `TauCeti.UngradedAInfinityRightModuleHom.balancedRTensor`: the strict morphism `f ⊗ 1`.

## Main results

* `TauCeti.UngradedAInfinityRightModule.balancedTensor_act_tmul`: the operations on pure tensors.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.balancedTensor`: `M ⊗_B Q` is strictly
  unital when `Q` is.
* `TauCeti.UngradedAInfinityRightModuleHom.balancedRTensor_comp`: functoriality of `f ⊗ 1`.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (`A∞` modules).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (bimodules over differential algebras and their tensor products, over `𝔽₂`).
-/

public section

namespace TauCeti

variable {R A B M Q : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M] [AddCommGroup Q] [Module R Q] [Module B Q]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dM : M →ₗ[R] M}

namespace UngradedAInfinityRightModule

/-- An `A∞` right module `Q` over `A` with a left action of the differential algebra `(B, dB)` is
**left differential graded** over `B` when `m₁` satisfies the Leibniz rule for the left action and
the operations `m_{n+1}`, `n ≥ 1`, are left `B`-linear. -/
structure IsLeftDG (Qm : UngradedAInfinityRightModule dA Q) (dB : B →ₗ[R] B) : Prop where
  /-- The Leibniz rule `m₁(b • q) = dB b • q + b • m₁ q`. -/
  act_zero_smul (a : Fin 0 → A) (b : B) (q : Q) :
    Qm.act 0 a (b • q) = dB b • q + b • Qm.act 0 a q
  /-- The operations with at least one algebra input are left `B`-linear. -/
  act_smul_of_ne_zero {n : ℕ} (hn : n ≠ 0) (a : Fin n → A) (b : B) (q : Q) :
    Qm.act n a (b • q) = b • Qm.act n a q

variable {Qm : UngradedAInfinityRightModule dA Q}

/-- The operations of `M ⊗_B Q`: the tensor differential in arity zero, and `1 ⊗ m_{n+1}` in
arity `n ≥ 1`. -/
private noncomputable def balancedTensorAct (hM : IsUngradedDGRightModule dB dM)
    (hQ : Qm.IsLeftDG dB) : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A)
      (BalancedTensorProduct R B M Q →ₗ[R] BalancedTensorProduct R B M Q)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _
      (BalancedTensorProduct.ungradedDifferential hM.map_smul (hQ.act_zero_smul Fin.elim0))
  | n + 1 =>
    { toFun a := BalancedTensorProduct.map LinearMap.id (Qm.act (n + 1) a) (fun _ _ => rfl)
        (hQ.act_smul_of_ne_zero n.succ_ne_zero a)
      map_update_add' a i x y := BalancedTensorProduct.hom_ext fun m q => by
        simp [BalancedTensorProduct.tmul_add]
      map_update_smul' a i r x := BalancedTensorProduct.hom_ext fun m q => by simp }

private theorem balancedTensorAct_tmul (hM : IsUngradedDGRightModule dB dM)
    (hQ : Qm.IsLeftDG dB) (n : ℕ) (a : Fin n → A) (m : M) (q : Q) :
    balancedTensorAct hM hQ n a (BalancedTensorProduct.tmul R B m q) =
      BalancedTensorProduct.tmul R B m (Qm.act n a q) +
        if n = 0 then BalancedTensorProduct.tmul R B (dM m) q else 0 := by
  cases n with
  | zero => simp [balancedTensorAct, add_comm, Subsingleton.elim a Fin.elim0]
  | succ n => simp [balancedTensorAct]

private theorem balancedTensorAct_comp_tmul (hM : IsUngradedDGRightModule dB dM)
    (hQ : Qm.IsLeftDG dB) {n : ℕ} (k : Fin (n + 1)) (a : Fin n → A) (m : M) (q : Q) :
    balancedTensorAct hM hQ (n - k) (fun l => a ⟨k + l, by omega⟩)
        (balancedTensorAct hM hQ k (fun l => a ⟨l, by omega⟩)
          (BalancedTensorProduct.tmul R B m q)) =
      BalancedTensorProduct.tmul R B m
          (Qm.act (n - k) (fun l => a ⟨k + l, by omega⟩) (Qm.act k (fun l => a ⟨l, by omega⟩) q)) +
        (if (k : ℕ) = n then BalancedTensorProduct.tmul R B (dM m) (Qm.act n a q) else 0) +
        (if (k : ℕ) = 0 then BalancedTensorProduct.tmul R B (dM m) (Qm.act n a q) else 0) := by
  have hk := k.isLt
  rw [balancedTensorAct_tmul, map_add, balancedTensorAct_tmul]
  simp only [apply_ite (balancedTensorAct hM hQ (n - k) _), balancedTensorAct_tmul, hM.map_map,
    BalancedTensorProduct.zero_tmul, ite_self, add_zero, map_zero]
  simp only [show (n - k = 0) = ((k : ℕ) = n) from propext (by omega)]
  -- When `k = n` (resp. `k = 0`) the inner (resp. outer) operation is the one of arity `n`.
  congr 1
  · congr 1
    split_ifs with h
    · rw [show Qm.act k (fun l => a ⟨l, by omega⟩) = Qm.act n a from
        multilinearFamily_congr Qm.act h fun _ => rfl]
    · rfl
  · split_ifs with h
    · rw [show Qm.act (n - k) (fun l => a ⟨k + l, by omega⟩) = Qm.act n a from
        multilinearFamily_congr Qm.act (by omega) fun l => congrArg a (Fin.ext (by simp [h]))]
    · rfl

variable [CharP R 2]

private theorem balancedTensorAct_stasheff (hM : IsUngradedDGRightModule dB dM)
    (hQ : Qm.IsLeftDG dB) (n : ℕ) (a : Fin n → A) (z : BalancedTensorProduct R B M Q) :
    ungradedStasheffComp (balancedTensorAct hM hQ) n a z +
      ungradedStasheffDiff (balancedTensorAct hM hQ) dA n a z +
      ungradedStasheffMul (balancedTensorAct hM hQ) n a z = 0 := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' =>
    rw [← ungradedStasheffCompMultilinear_apply] at hz hz' ⊢
    simp only [map_add]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hz hz').trans (add_zero 0))
    abel
  | ht m q =>
    have hdiff : ungradedStasheffDiff (balancedTensorAct hM hQ) dA n a
        (BalancedTensorProduct.tmul R B m q) =
          BalancedTensorProduct.tmul R B m (ungradedStasheffDiff Qm.act dA n a q) := by
      rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply, BalancedTensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [balancedTensorAct_tmul, ite_eq_right l.pos.ne', add_zero]
    have hmul : ungradedStasheffMul (balancedTensorAct hM hQ) n a
        (BalancedTensorProduct.tmul R B m q) =
          BalancedTensorProduct.tmul R B m (ungradedStasheffMul Qm.act n a q) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply,
          BalancedTensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [balancedTensorAct_tmul, ite_eq_right l.pos.ne', add_zero]
    -- The terms `m ⊗ (…)` add up to `m ⊗` the `A∞` relation of `Q`, and the two terms
    -- `dM m ⊗ m_{n+1}(q, a)`, from the cuts `k = 0` and `k = n`, cancel in characteristic two.
    have h := congrArg (BalancedTensorProduct.tmul R B m) (Qm.stasheff n a q)
    rw [ungradedStasheffComp_def] at h ⊢
    simp only [BalancedTensorProduct.tmul_add, BalancedTensorProduct.tmul_zero] at h
    have hx := add_self_eq_zero_of_charTwo R
      (BalancedTensorProduct.tmul R B (dM m) (Qm.act n a q))
    simp only [Finset.sum_congr rfl fun k _ => balancedTensorAct_comp_tmul hM hQ k a m q,
      Finset.sum_add_distrib, sum_ite_val_eq, dite_eq_left n.lt_succ_self,
      dite_eq_left n.succ_pos, hdiff, hmul, ← BalancedTensorProduct.tmul_sum]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h hx).trans (add_zero 0))
    abel

/-- **The `A∞` module `M ⊗_B Q` over `A`** of a differential right `B`-module `(M, dM)` and an `A∞`
right module `Q` over `A` which is left differential graded over `B`, over a ring of characteristic
two: `m₁` is the tensor differential `dM ⊗ 1 + 1 ⊗ m₁`, and the other operations are those of
`Q` applied to the second factor (`TauCeti.UngradedAInfinityRightModule.balancedTensor_act_tmul`).
-/
noncomputable def balancedTensor (hM : IsUngradedDGRightModule dB dM) (hQ : Qm.IsLeftDG dB) :
    UngradedAInfinityRightModule dA (BalancedTensorProduct R B M Q) where
  act := balancedTensorAct hM hQ
  stasheff := balancedTensorAct_stasheff hM hQ

variable (hM : IsUngradedDGRightModule dB dM) (hQ : Qm.IsLeftDG dB)

/-- **The operations of `M ⊗_B Q` on pure tensors**:
`m_{n+1}(m ⊗ q, a₁, …, aₙ) = m ⊗ m_{n+1}(q, a₁, …, aₙ)`, plus `dM m ⊗ q` when `n = 0`. -/
@[simp]
theorem balancedTensor_act_tmul (n : ℕ) (a : Fin n → A) (m : M) (q : Q) :
    (balancedTensor hM hQ).act n a (BalancedTensorProduct.tmul R B m q) =
      BalancedTensorProduct.tmul R B m (Qm.act n a q) +
        if n = 0 then BalancedTensorProduct.tmul R B (dM m) q else 0 :=
  balancedTensorAct_tmul hM hQ n a m q

/-- The operation `m₁` of `M ⊗_B Q` is the tensor differential. -/
theorem balancedTensor_act_zero (a : Fin 0 → A) :
    (balancedTensor hM hQ).act 0 a =
      BalancedTensorProduct.ungradedDifferential hM.map_smul (hQ.act_zero_smul a) :=
  BalancedTensorProduct.hom_ext fun m q => by simp [add_comm]

/-- The operation `m_{n+1}` of `M ⊗_B Q`, `n ≥ 1`, vanishes when that of `Q` does. -/
theorem balancedTensor_act_eq_zero {n : ℕ} (hn : n ≠ 0) (a : Fin n → A) (h : Qm.act n a = 0) :
    (balancedTensor hM hQ).act n a = 0 :=
  BalancedTensorProduct.hom_ext fun m q => by simp [h, hn]

/-- **`M ⊗_B Q` is strictly unital when `Q` is.** -/
theorem IsStrictlyUnital.balancedTensor {S : Type*} {ι : S → A} (hQu : Qm.IsStrictlyUnital ι) :
    (balancedTensor hM hQ).IsStrictlyUnital ι :=
  (isStrictlyUnital_iff _).2 fun _ hn a _ _ hi =>
    balancedTensor_act_eq_zero hM hQ (by omega) a (hQu.act_eq_zero hn hi)

end UngradedAInfinityRightModule

/-! ### Functoriality in the differential module -/

namespace UngradedAInfinityRightModuleHom

open UngradedAInfinityRightModule

variable [CharP R 2] {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [Module Bᵐᵒᵖ M']
  [AddCommGroup M''] [Module R M''] [Module Bᵐᵒᵖ M''] {dM' : M' →ₗ[R] M'} {dM'' : M'' →ₗ[R] M''}
  [LinearMap.CompatibleSMul M M' R Bᵐᵒᵖ] [LinearMap.CompatibleSMul M' M'' R Bᵐᵒᵖ]
  [LinearMap.CompatibleSMul M M'' R Bᵐᵒᵖ]
  {Qm : UngradedAInfinityRightModule dA Q} (hM : IsUngradedDGRightModule dB dM)
  (hM' : IsUngradedDGRightModule dB dM') (hM'' : IsUngradedDGRightModule dB dM'')
  (hQ : Qm.IsLeftDG dB)

/-- The **strict morphism `f ⊗ 1 : M ⊗_B Q → M' ⊗_B Q`** of `A∞` modules induced by a map `f` of
differential right `B`-modules. -/
noncomputable def balancedRTensor (f : M →ₗ[Bᵐᵒᵖ] M') (hf : ∀ m, f (dM m) = dM' (f m)) :
    UngradedAInfinityRightModuleHom (balancedTensor hM hQ) (balancedTensor hM' hQ) :=
  ofLinearMap _ _ (BalancedTensorProduct.rTensor R Q f) fun n a z => by
    induction z using BalancedTensorProduct.induction_on with
    | ht m q =>
      rw [balancedTensor_act_tmul, BalancedTensorProduct.rTensor_tmul, balancedTensor_act_tmul]
      split_ifs <;> simp [hf]
    | ha z z' hz hz' => simp only [map_add, hz, hz']

/-- The first component of `f ⊗ 1`. -/
@[simp]
theorem balancedRTensor_map_zero (f : M →ₗ[Bᵐᵒᵖ] M') (hf : ∀ m, f (dM m) = dM' (f m))
    (a : Fin 0 → A) (z : BalancedTensorProduct R B M Q) :
    (balancedRTensor hM hM' hQ f hf).map 0 a z = BalancedTensorProduct.rTensor R Q f z := by
  rw [balancedRTensor, ofLinearMap_map_zero]

/-- The higher components of `f ⊗ 1` vanish. -/
@[simp]
theorem balancedRTensor_map_add_one (f : M →ₗ[Bᵐᵒᵖ] M') (hf : ∀ m, f (dM m) = dM' (f m)) (n : ℕ) :
    (balancedRTensor hM hM' hQ f hf).map (n + 1) = 0 := by
  rw [balancedRTensor, ofLinearMap_map_add_one]

/-- The identity induces the identity of `M ⊗_B Q`. -/
@[simp]
theorem balancedRTensor_id [LinearMap.CompatibleSMul M M R Bᵐᵒᵖ] :
    balancedRTensor hM hM hQ LinearMap.id (fun _ => rfl) = id (balancedTensor hM hQ) := by
  ext n a z
  cases n <;> simp

/-- Composites induce composites: `(g ∘ f) ⊗ 1 = (g ⊗ 1) ∘ (f ⊗ 1)`. -/
theorem balancedRTensor_comp (f : M →ₗ[Bᵐᵒᵖ] M') (hf : ∀ m, f (dM m) = dM' (f m))
    (g : M' →ₗ[Bᵐᵒᵖ] M'') (hg : ∀ m, g (dM' m) = dM'' (g m)) :
    balancedRTensor hM hM'' hQ (g ∘ₗ f) (fun m => by simp [hf, hg]) =
      (balancedRTensor hM' hM'' hQ g hg).comp (balancedRTensor hM hM' hQ f hf) := by
  simp only [balancedRTensor, ofLinearMap_comp_ofLinearMap, BalancedTensorProduct.rTensor_comp]

end UngradedAInfinityRightModuleHom

end TauCeti
