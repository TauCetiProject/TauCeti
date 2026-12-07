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
These comparisons hold for any families of multilinear maps read on reversed inputs
(`TauCeti.revOpFamily`), so they apply equally to the components of morphisms of left modules
(`TauCeti.UngradedAInfinityRightModuleHom.ofLeft`).

This is the form in which left modules arise in bordered Floer homology: a type `AA` bimodule is
right over both of its algebras, that is left over the opposite of one of them, and its box tensor
product with a type `D` structure is a type `A` module, right over that algebra.

## Main definitions

* `TauCeti.revOpFamily`: a family of multilinear maps in inputs from `B`, read on reversed,
  unopposed inputs from `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityRightModule.ofLeft`: a left `A∞` module over `B` as a right `A∞`
  module over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.sum_comp_op`: the composite terms over `Bᵐᵒᵖ` of one family after another are those
  over `B` on the reversed tuple, still with the first family after the second, the two families
  exchanging which block of inputs they receive.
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

section Reversal

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- The composite terms over `Bᵐᵒᵖ` of a family `F` after a family `G` are those over `B` on the
reversed tuple, with the order of the inputs of the two families exchanged: if `F'` and `G'` are
`F` and `G` read on reversed, unopposed inputs, then
`∑_k F'_{n-k}(c_{k+1}, …, cₙ)(G'_k(c₁, …, c_k)(m))` is
`∑_p F_p(b₁, …, b_p)(G_{n-p}(b_{p+1}, …, bₙ)(m))` with `bₗ = unop c_{n+1-l}`. For `F = G` the
operations of a module these are its composite terms, and for one of them the components of a
morphism, the composite terms of the relations of the morphism. -/
theorem sum_comp_op (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M₂ →ₗ[R] M₃))
    (F' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) (M₂ →ₗ[R] M₃))
    (hF : ∀ n c, F' n c = F n fun l => unop (c (Fin.rev l)))
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M₁ →ₗ[R] M₂))
    (G' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) (M₁ →ₗ[R] M₂))
    (hG : ∀ n c, G' n c = G n fun l => unop (c (Fin.rev l))) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M₁) :
    ∑ k : Fin (n + 1), F' (n - k) (fun l => c ⟨k + l, by have := l.isLt; omega⟩)
        (G' k (fun l => c ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) =
      ∑ p : Fin (n + 1), F p (fun l => unop (c (Fin.rev ⟨l, by omega⟩)))
        (G (n - p) (fun l => unop (c (Fin.rev ⟨p + l, by omega⟩))) m) := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have hk := k.isLt
  simp only [hF, hG, Fin.revPerm_apply]
  refine (LinearMap.congr_fun (multilinearFamily_congr F (by simp) fun l => ?_) _).trans
    (congrArg _ (LinearMap.congr_fun (multilinearFamily_congr G (by simp; omega) fun l => ?_) m))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))
  · exact congrArg (fun k => unop (c k)) (Fin.ext (by simp; omega))

variable {V : Type*} [AddCommGroup V] [Module R V]
  (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) V)
  (L' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) V)
  (hL : ∀ n c, L' n c = L n fun l => unop (c (Fin.rev l)))

include hL

/-- The differential terms over `Bᵐᵒᵖ` of a family are those over `B` on the reversed tuple. -/
theorem ungradedStasheffDiff_op (dB : B →ₗ[R] B) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    ungradedStasheffDiff L' ((opLinearEquiv R).conj dB) n c =
      ungradedStasheffDiff L dB n (fun l => unop (c (Fin.rev l))) := by
  rw [ungradedStasheffDiff_def, ungradedStasheffDiff_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
  rw [hL, Fin.revPerm_apply]
  congr 1
  funext t
  simp only [Function.update_apply, Fin.rev_eq_iff, Fin.rev_rev, LinearEquiv.conj_apply_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, apply_ite unop, unop_op]

/-- The product terms over `Bᵐᵒᵖ` of a family are those over `B` on the reversed tuple. -/
theorem ungradedStasheffMul_op (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    ungradedStasheffMul L' n c = ungradedStasheffMul L n (fun l => unop (c (Fin.rev l))) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ, ungradedStasheffMul_succ]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_
    rw [hL, Fin.revPerm_apply]
    -- Reversing the tuple reverses the product, which `unop` turns back into that of `B`.
    have h := congrArg (unop ∘ ·) (Fin.contractNth_castSucc_comp_rev (· * ·) l c)
    rw [Fin.comp_contractNth _ (· * ·) (fun x y => unop_mul y x)] at h
    exact congrArg (L n) h

end Reversal

/-- The composite terms of the relations of a right module over `Bᵐᵒᵖ` are those of a left
module over `B` on the reversed tuple. -/
theorem ungradedStasheffComp_op
    (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M))
    (L' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) (M →ₗ[R] M))
    (hL : ∀ n c, L' n c = L n fun l => unop (c (Fin.rev l))) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (m : M) :
    ungradedStasheffComp L' n c m =
      ∑ p : Fin (n + 1), L p (fun l => unop (c (Fin.rev ⟨l, by omega⟩)))
        (L (n - p) (fun l => unop (c (Fin.rev ⟨p + l, by omega⟩))) m) := by
  rw [ungradedStasheffComp_def]
  exact sum_comp_op L L' hL L L' hL n c m

/-- A family of multilinear maps in inputs from `B`, **read on reversed, unopposed inputs** from
`Bᵐᵒᵖ`: `revOpFamily L n (c₁, …, cₙ) = L n (unop cₙ, …, unop c₁)`
(`TauCeti.revOpFamily_apply`). The operations of a left module over `B` read this way are those of
a right module over `Bᵐᵒᵖ` (`TauCeti.UngradedAInfinityRightModule.ofLeft`). -/
noncomputable def revOpFamily {V : Type*} [AddCommGroup V] [Module R V]
    (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) V) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => Bᵐᵒᵖ) V :=
  ((L n).compLinearMap fun _ => (opLinearEquiv R (M := B)).symm.toLinearMap).domDomCongr
    Fin.revPerm

@[simp]
theorem revOpFamily_apply {V : Type*} [AddCommGroup V] [Module R V]
    (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) V) (n : ℕ)
    (c : Fin n → Bᵐᵒᵖ) : revOpFamily L n c = L n fun l => unop (c (Fin.rev l)) := by
  simp only [revOpFamily, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv_symm]

variable (L : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => B) (M →ₗ[R] M))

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
  act := revOpFamily L
  stasheff n c m := by
    rw [ungradedStasheffComp_op _ _ (revOpFamily_apply L), ungradedStasheffDiff_op _ _
      (revOpFamily_apply L), ungradedStasheffMul_op _ _ (revOpFamily_apply L)]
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
  revOpFamily_apply L n c

end Opposite

end TauCeti
