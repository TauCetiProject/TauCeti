/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD

/-!
# The box tensor product of a type `D` structure with a type `AA` bimodule

Let `M` be a type `AA` bimodule `_B M_A`, an ungraded `A∞` bimodule
(`TauCeti.UngradedAInfinityBimodule`), and `Q` a type `D` structure over `Bᵐᵒᵖ`. The box tensor
product `Q ⊠ M` is the type `A` module over `A` with

`m_{n+1}(φ, a₁, …, aₙ) = ∑_k (m_{k,1,n} ⊗ 1)(δ^k_Q, φ, a₁, …, aₙ)`:

its operations twist the left action of `M` by the coefficient matrix of `Q`, as those of the box
tensor product `M ⊠ N` of `TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD`
(`TauCeti.TypeDStructure.typeAABoxModule`) twist its right action by the coefficient matrix of a
type `D` structure `N` over `A`. It is built from that construction applied to the opposite
bimodule `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` (`TauCeti.UngradedAInfinityBimodule.op`), whose box tensor product
with `Q` is a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A` through `AlgEquiv.opOp`
(`TauCeti.UngradedAInfinityRightModule.restrictScalars`). It needs `Q` to be bounded or, for each
number of right inputs, the operations of `M` to vanish from some number of left inputs on.

The box tensor product proper is the submodule `Q ⊗_I M` of row vectors over the idempotents
(`TauCeti.TypeDStructure.mem_typeABoxTensor_op_iff`). When `M` is strictly unital and the
idempotents of `Q` are cycles, over a ring of characteristic two, the operations of `Q ⊠ M`
preserve it, so it is a type `A` module (`TauCeti.TypeDStructure.boxTypeAATensorModule`). It is
homotopy invariant in both factors; see
`TauCeti.LowDimTopology.Bordered.TypeAA.TypeDBox.Invariance`.

## Main definitions

* `TauCeti.TypeDStructure.boxTypeAAModule`: the box tensor product `Q ⊠ M` of a type `D` structure
  with a type `AA` bimodule, a type `A` module over `A`.
* `TauCeti.TypeDStructure.boxTypeAATensorModule`: the box tensor product `Q ⊗_I M` over the
  idempotents.

## Main results

* `TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`: the operations of `Q ⊠ M` as sums
  over the paths of `Q`.
* `TauCeti.TypeDStructure.boxTypeAAModule_act_eq_zero`: `Q ⊠ M` has no operation with `n` inputs
  from `A` when `M` has none with `n` right inputs.
* `TauCeti.TypeDStructure.mem_typeABoxTensor_op_iff`: the row vectors in `Q ⊗_I M`.
* `TauCeti.TypeDStructure.isStrictlyUnital_boxTypeAAModule` and
  `TauCeti.TypeDStructure.isStrictlyUnital_boxTypeAATensorModule`: `Q ⊠ M` and `Q ⊗_I M` are
  strictly unital.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `AA` bimodules with type `D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S' : Type*} {ιB : S' → Bᵐᵒᵖ}
  {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The box tensor product of a type `D` structure with a type `AA` bimodule.** Let `M` be a
type `AA` bimodule `_B M_A` and `Q` a type `D` structure over `Bᵐᵒᵖ`, and suppose that `Q` is
bounded or that, for each number of right inputs, the operations of `M` vanish from some number of
left inputs on. Then the row vectors `Y → M` form an `A∞` right module `Q ⊠ M` over `A`, with
`m_{n+1}(φ, a₁, …, aₙ) = ∑_k (m_{k,1,n} ⊗ 1)(δ^k_Q, φ, a₁, …, aₙ)`, the coefficients of `Q` read in
reverse and unopposed (`TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`). It is the box
tensor product `TauCeti.TypeDStructure.typeAABoxModule` of `Q` with the opposite bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`, a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A`. -/
noncomputable def boxTypeAAModule (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) :
    UngradedAInfinityRightModule dA (Y → M) :=
  (Q.typeAABoxModule Mm.op (h.imp_right Mm.exists_op_act_eq_zero)).restrictScalars
    (AlgEquiv.opOp R A).toAlgHom dA.conj_conj_opLinearEquiv_opOp

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of `Q ⊠ M` is the operation of the box tensor product of
`Q` with the opposite bimodule on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem boxTypeAAModule_act (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) (n : ℕ) (a : Fin n → A) :
    (Q.boxTypeAAModule Mm h).act n a =
      Q.typeAABoxAct Mm.op n fun l => op (a (Fin.rev l)) := by
  simp only [boxTypeAAModule, UngradedAInfinityRightModule.restrictScalars_act,
    typeAABoxModule_act, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- **The operations of `Q ⊠ M` as sums over paths.** When the operations of the matrix bimodule of
the opposite bimodule vanish along the coefficient matrix of `Q` for `k ≥ K`, the `z`-component of
`m_{n+1}(φ, a₁, …, aₙ)` is the sum, over the paths `y₀ → ⋯ → y_k = z` of length `k < K`, of
`m_{k,1,n}(unop δ_{k-1}, …, unop δ₀, φ y₀, a₁, …, aₙ)`, where `δₗ = δ yₗ yₗ₊₁` are the coefficients
of `Q` along the path. -/
theorem boxTypeAAModule_act_apply_eq_sum (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ c : Fin n → Aᵐᵒᵖ, (Mm.op.matrixAct Y n k c fun _ => Q.coeff) = 0)
    (a : Fin n → A) (φ : Y → M) (z : Y) :
    (Q.boxTypeAAModule Mm h).act n a φ z = ∑ k ∈ range K, ∑ y : Fin (k + 1) → Y,
      if y (Fin.last k) = z then
        Mm.act k n (fun l => unop (Q.coeff (y (Fin.rev l).castSucc) (y (Fin.rev l).succ))) a
          (φ (y 0))
      else 0 := by
  rw [boxTypeAAModule_act, Q.typeAABoxAct_apply_eq_sum Mm.op hK]
  simp only [UngradedAInfinityBimodule.op_act, Fin.rev_rev, unop_op]

/-- The box tensor product `Q ⊠ M` has no operation with `n` inputs from `A` when `M` has none
with `n` right inputs. -/
theorem boxTypeAAModule_act_eq_zero (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n : ℕ}
    (hn : ∀ k, Mm.act k n = 0) : (Q.boxTypeAAModule Mm h).act n = 0 := by
  refine MultilinearMap.ext fun a => ?_
  rw [boxTypeAAModule_act, Q.typeAABoxAct_eq_zero Mm.op (K := 0) (fun k _ c => by
    rw [Mm.op.matrixAct_eq_zero_of_act_eq_zero Y (Mm.op_act_eq_zero_iff.2 (hn k)),
      zero_apply, zero_apply]) fun k hk => absurd hk k.not_lt_zero, zero_apply, zero_apply]

/-! ### The box tensor product over the idempotents -/

section StrictUnit

variable {S : Type*} {ι : S → A}

/-- **`Q ⊠ M` is strictly unital** for the units `ι s` of `A` when the bimodule is strictly
unital. No condition on the idempotents of `B` is needed. -/
theorem isStrictlyUnital_boxTypeAAModule (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    (Q.boxTypeAAModule Mm h).IsStrictlyUnital ι :=
  UngradedAInfinityRightModule.IsStrictlyUnital.restrictScalars
    (Q.isStrictlyUnital_typeAABoxModule Mm.op _ hMm.op) _

omit [DecidableEq Y] in
/-- Membership in the box tensor product `Q ⊗_I M` over the idempotents, a submodule of the row
vectors `Y → M`: the idempotent of each generator `y` of `Q` fixes the component `φ y` through the
left action of `M`. -/
theorem mem_typeABoxTensor_op_iff {Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y}
    {Mm : UngradedAInfinityBimodule dB dA M} {φ : Y → M} :
    φ ∈ Q.typeABoxTensor Mm.op.toRightModule ↔
      ∀ y, Mm.act 1 0 (fun _ => unop (ιB (Q.idem y))) Fin.elim0 (φ y) = φ y := by
  rw [mem_typeABoxTensor_iff]
  refine forall_congr' fun y => ?_
  rw [UngradedAInfinityBimodule.toRightModule_act, UngradedAInfinityBimodule.op_act,
    Subsingleton.elim (fun l : Fin 0 => unop _) Fin.elim0]

/-- **The box tensor product over the idempotents of a type `D` structure with a strictly unital
type `AA` bimodule.** Let `M` be a strictly unital type `AA` bimodule `_B M_A` over a ring of
characteristic two and `Q` a type `D` structure over `Bᵐᵒᵖ` whose idempotents are cycles, with `Q`
bounded or, for each number of right inputs, the operations of `M` vanishing from some number of
left inputs on. Then the box tensor product `Q ⊗_I M` over the idempotents
(`TauCeti.TypeDStructure.mem_typeABoxTensor_op_iff`) is an `A∞` right module over `A`, with the
operations of `TauCeti.TypeDStructure.boxTypeAAModule`. -/
noncomputable def boxTypeAATensorModule [CharP R 2]
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    UngradedAInfinityRightModule dA (Q.typeABoxTensor Mm.op.toRightModule) :=
  (Q.typeAABoxTensorModule Mm.op (h.imp_right Mm.exists_op_act_eq_zero) hMm.op
    fun s => dB.conj_opLinearEquiv_apply_eq_zero_iff.2 (hιB s)).restrictScalars
      (AlgEquiv.opOp R A).toAlgHom dA.conj_conj_opLinearEquiv_opOp

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of `Q ⊗_I M` is the operation of the box tensor product
`TauCeti.TypeDStructure.typeAABoxTensorModule` of `Q` with the opposite bimodule on the inputs
`op (op a₁), …, op (op aₙ)`. This is the form in which morphisms into and out of `Q ⊗_I M` are
constructed. -/
theorem boxTypeAATensorModule_act [CharP R 2]
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) (n : ℕ)
    (a : Fin n → A) :
    (Q.boxTypeAATensorModule Mm h hMm hιB).act n a =
      (Q.typeAABoxTensorModule Mm.op (h.imp_right Mm.exists_op_act_eq_zero) hMm.op
        fun s => dB.conj_opLinearEquiv_apply_eq_zero_iff.2 (hιB s)).act n
          fun l => (AlgEquiv.opOp R A).toAlgHom (a l) := by
  rw [boxTypeAATensorModule, UngradedAInfinityRightModule.restrictScalars_act]

/-- The operations of `Q ⊗_I M` are those of `Q ⊠ M` on all row vectors. -/
@[simp]
theorem coe_boxTypeAATensorModule_act_apply [CharP R 2]
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) (n : ℕ)
    (a : Fin n → A) (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((Q.boxTypeAATensorModule Mm h hMm hιB).act n a φ : Y → M) =
      Q.typeAABoxAct Mm.op n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorModule_act, coe_typeAABoxTensorModule_act_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- **Forgetting the right action.** The operation `m₁` of `Q ⊗_I M` is the box tensor differential
on the box tensor product over the idempotents of the underlying right module over `Bᵐᵒᵖ` of the
opposite bimodule with `Q`. -/
theorem boxTypeAATensorModule_act_zero [CharP R 2]
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (a : Fin 0 → A) :
    (Q.boxTypeAATensorModule Mm h hMm hιB).act 0 a =
      Q.typeABoxTensorDifferential hMm.op.toRightModule
        fun s => dB.conj_opLinearEquiv_apply_eq_zero_iff.2 (hιB s) := by
  rw [boxTypeAATensorModule_act, typeAABoxTensorModule_act_zero]

/-- **`Q ⊗_I M` is strictly unital** for the units `ι s` of `A`. -/
theorem isStrictlyUnital_boxTypeAATensorModule [CharP R 2]
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    (Q.boxTypeAATensorModule Mm h hMm hιB).IsStrictlyUnital ι :=
  UngradedAInfinityRightModule.IsStrictlyUnital.restrictScalars
    (Q.isStrictlyUnital_typeAABoxTensorModule Mm.op _ hMm.op _) _

end StrictUnit

end TypeDStructure

end TauCeti
