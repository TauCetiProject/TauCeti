/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Left `A∞` modules as right `A∞` modules over the opposite algebra

Let `(B, d)` be an algebra with a linear map `d`, thought of as an ungraded differential algebra.
Operations `m_{n+1} : B^{⊗ n} ⊗ M → M` with the algebra inputs on the left satisfy the relations
of a left `A∞` module over `B` when the composites
`m_{p+1}(b₁, …, b_p, m_{n-p+1}(b_{p+1}, …, bₙ, m))`, the differential terms and the product terms
sum to zero. Reversing the order of the algebra inputs turns them into operations
`m_{n+1}(m, c₁, …, cₙ) = m_{n+1}(unop cₙ, …, unop c₁, m)` with inputs in the opposite algebra
`Bᵐᵒᵖ`, and these satisfy the relations of an ungraded `A∞` right module over `Bᵐᵒᵖ` with the
differential `op ∘ d ∘ unop` (`TauCeti.UngradedAInfinityRightModule.ofLeft`). Each kind of term of
the relations over `Bᵐᵒᵖ` is the corresponding term over `B` on the reversed tuple; for the product
terms, reversing the tuple reverses the products, which `unop` turns back into products in `B`.

This is the form in which left modules arise in bordered Floer homology: a type `AA` bimodule is
right over both of its algebras, that is left over the opposite of one of them, and its box tensor
product with a type `D` structure is a type `A` module, right over that algebra.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.ofLeft`: a left `A∞` module over `B` as a right `A∞`
  module over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.ungradedStasheffComp_op`, `TauCeti.ungradedStasheffDiff_op` and
  `TauCeti.ungradedStasheffMul_op`: the terms of the relations of a right module over `Bᵐᵒᵖ` are
  those of a left module over `B` on the reversed tuple.
* `TauCeti.UngradedAInfinityRightModule.ofLeft_act`: the operations of the module over `Bᵐᵒᵖ`
  are the left operations on the reversed, unopposed inputs.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R B M : Type*} [CommRing R] [Ring B] [Algebra R B] [AddCommGroup M] [Module R M]

section Opposite

variable (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M))
  (L' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) (M →ₗ[R] M))
  (hL : ∀ n c, L' n c = L n fun l => unop (c (Fin.rev l)))

section Reversal

include hL

/-- The composite terms of the relations of a right module over `Bᵐᵒᵖ` are those of a left
module over `B` on the reversed tuple. -/
theorem ungradedStasheffComp_op (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M) :
    ungradedStasheffComp L' n c m =
      ∑ p : Fin (n + 1), L p (fun l => unop (c (Fin.rev ⟨l, by omega⟩)))
        (L (n - p) (fun l => unop (c (Fin.rev ⟨p + l, by omega⟩))) m) := by
  rw [ungradedStasheffComp_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have hk := k.isLt
  simp only [hL, Fin.revPerm_apply]
  refine (LinearMap.congr_fun (multilinearFamily_congr L (by simp) fun l => ?_) _).trans
    (congrArg _ (LinearMap.congr_fun (multilinearFamily_congr L (by simp; omega) fun l => ?_) m))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))

/-- The differential terms of the relations of a right module over `Bᵐᵒᵖ` are those of a left
module over `B` on the reversed tuple. -/
theorem ungradedStasheffDiff_op (dB : B →ₗ[R] B) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M) :
    ungradedStasheffDiff L' ((opLinearEquiv R).conj dB) n c m =
      ungradedStasheffDiff L dB n (fun l => unop (c (Fin.rev l))) m := by
  rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
  rw [hL, Fin.revPerm_apply]
  congr 2
  funext t
  simp only [Function.update_apply, Fin.rev_eq_iff, Fin.rev_rev, LinearEquiv.conj_apply_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, apply_ite unop, unop_op]

/-- The product terms of the relations of a right module over `Bᵐᵒᵖ` are those of a left module
over `B` on the reversed tuple. -/
theorem ungradedStasheffMul_op (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M) :
    ungradedStasheffMul L' n c m = ungradedStasheffMul L n (fun l => unop (c (Fin.rev l))) m := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
    rw [hL, Fin.revPerm_apply]
    -- Reversing the tuple reverses the product, which `unop` turns back into that of `B`.
    have h := congrArg (unop ∘ ·) (Fin.contractNth_castSucc_comp_rev (· * ·) l c)
    rw [Fin.comp_contractNth _ (· * ·) (fun x y => unop_mul y x)] at h
    exact congrArg (fun b => L n b m) h

end Reversal

/-- **A left `A∞` module over `B` as a right `A∞` module over `Bᵐᵒᵖ`.** If operations
`m_{n+1} : B^{⊗ n} ⊗ M → M` satisfy the relations of a left `A∞` module over `B` (the composites
`m_{p+1}(b₁, …, b_p, m_{n-p+1}(b_{p+1}, …, bₙ, m))`, the differential terms and the product terms
sum to zero), then `m_{n+1}(m, c₁, …, cₙ) = m_{n+1}(unop cₙ, …, unop c₁, m)` makes `M` an `A∞` right
module over `Bᵐᵒᵖ`, with the differential `op ∘ d ∘ unop`. -/
noncomputable def UngradedAInfinityRightModule.ofLeft {dB : B →ₗ[R] B}
    (hstasheff : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), L p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff L dB n b m + ungradedStasheffMul L n b m = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) M where
  act n := ((L n).compLinearMap fun _ =>
    (opLinearEquiv R (M := B)).symm.toLinearMap).domDomCongr Fin.revPerm
  stasheff n c m := by
    have hL (k : ℕ) (c' : Fin k → Bᵐᵒᵖ) :
        ((L k).compLinearMap fun _ =>
          (opLinearEquiv R (M := B)).symm.toLinearMap).domDomCongr Fin.revPerm c' =
        L k fun l => unop (c' (Fin.rev l)) := by
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv_symm]
    rw [ungradedStasheffComp_op _ _ hL, ungradedStasheffDiff_op _ _ hL,
      ungradedStasheffMul_op _ _ hL]
    exact hstasheff n (fun l => unop (c (Fin.rev l))) m

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of a left module over `B` seen as a right module over
`Bᵐᵒᵖ` is the operation `m_{n+1}(unop cₙ, …, unop c₁, ·)` of the left module. -/
@[simp]
theorem UngradedAInfinityRightModule.ofLeft_act {dB : B →ₗ[R] B}
    (hstasheff : ∀ (n : ℕ) (b : Fin n → B) (m : M),
      ∑ p : Fin (n + 1), L p (fun l => b ⟨l, by omega⟩)
          (L (n - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff L dB n b m + ungradedStasheffMul L n b m = 0)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (UngradedAInfinityRightModule.ofLeft L hstasheff).act n c =
      L n fun l => unop (c (Fin.rev l)) :=
  (rfl)

end Opposite

end TauCeti
