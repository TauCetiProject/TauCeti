/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
bimodule `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` (`TauCeti.UngradedAInfinityBimodule.opposite`), whose box tensor product
with `Q` is a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A` through `AlgEquiv.opOp`
(`TauCeti.UngradedAInfinityRightModule.restrictScalars`). It needs `Q` to be bounded or, for each
number of right inputs, the operations of `M` to vanish from some number of left inputs on.

## Main definitions

* `TauCeti.TypeDStructure.boxTypeAAModule`: the box tensor product `Q ⊠ M` of a type `D` structure
  with a type `AA` bimodule, a type `A` module over `A`.

## Main results

* `TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`: the operations of `Q ⊠ M` as sums
  over the paths of `Q`.
* `TauCeti.TypeDStructure.boxTypeAAModule_act_eq_zero`: `Q ⊠ M` has no operation with `n` inputs
  from `A` when `M` has none with `n` right inputs.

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

/-- The differential `op ∘ (op ∘ dA ∘ unop) ∘ unop` of `Aᵐᵒᵖᵐᵒᵖ` is `dA` read through
`AlgEquiv.opOp`. -/
private theorem conj_conj_opOp (dA : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj dA) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (dA a) := by
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, unop_op]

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
  (Q.typeAABoxModule Mm.opposite (h.imp_right fun h j => (h j).imp fun _ hK n hn =>
    Mm.opposite_act_eq_zero (hK n hn))).restrictScalars (AlgEquiv.opOp R A).toAlgHom
      (conj_conj_opOp dA)

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of `Q ⊠ M` is the operation of the box tensor product of
`Q` with the opposite bimodule on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem boxTypeAAModule_act (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) (n : ℕ) (a : Fin n → A) :
    (Q.boxTypeAAModule Mm h).act n a =
      Q.typeAABoxAct Mm.opposite n fun l => op (a (Fin.rev l)) := by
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
    (hK : ∀ k, K ≤ k → ∀ c : Fin n → Aᵐᵒᵖ, (Mm.opposite.matrixAct Y n k c fun _ => Q.coeff) = 0)
    (a : Fin n → A) (φ : Y → M) (z : Y) :
    (Q.boxTypeAAModule Mm h).act n a φ z = ∑ k ∈ range K, ∑ y : Fin (k + 1) → Y,
      if y (Fin.last k) = z then
        Mm.act k n (fun l => unop (Q.coeff (y (Fin.rev l).castSucc) (y (Fin.rev l).succ))) a
          (φ (y 0))
      else 0 := by
  rw [boxTypeAAModule_act, Q.typeAABoxAct_apply_eq_sum Mm.opposite hK]
  simp only [UngradedAInfinityBimodule.opposite_act, Fin.rev_rev, unop_op]

/-- The box tensor product `Q ⊠ M` has no operation with `n` inputs from `A` when `M` has none
with `n` right inputs. -/
theorem boxTypeAAModule_act_eq_zero (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n : ℕ}
    (hn : ∀ k, Mm.act k n = 0) : (Q.boxTypeAAModule Mm h).act n = 0 := by
  refine MultilinearMap.ext fun a => ?_
  rw [boxTypeAAModule_act, Q.typeAABoxAct_eq_zero Mm.opposite (K := 0) (fun k _ c => by
    rw [Mm.opposite.matrixAct_eq_zero_of_act_eq_zero Y (Mm.opposite_act_eq_zero (hn k)),
      zero_apply, zero_apply]) fun k hk => absurd hk k.not_lt_zero, zero_apply, zero_apply]

end TypeDStructure

end TauCeti
