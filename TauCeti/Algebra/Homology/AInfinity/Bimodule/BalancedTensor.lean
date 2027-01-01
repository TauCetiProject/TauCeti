/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.RightDG
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Opposite
import TauCeti.Data.Fin.Basic

/-!
# The balanced tensor product of an `A∞` bimodule with a differential left module

Let `(A, dA)` and `(B, dB)` be algebras with linear maps over a ring of characteristic two, `Q` an
ungraded `A∞` bimodule, left over `B` and right over `A`, which is right differential graded
(`TauCeti.UngradedAInfinityBimodule.IsRightDG`), and `(V, dV)` a differential left `A`-module. The
operations `m_{i,1,0}` of `Q` with `i ≥ 1` are right `A`-linear, so the ordinary tensor product
`Q ⊗_A V` carries operations with `i` left inputs in `B`,

`m₁(q ⊗ v) = m_{0,1,0} q ⊗ v + q ⊗ dV v` and
`m_{i+1}(b₁, …, bᵢ, q ⊗ v) = m_{i,1,0}(b₁, …, bᵢ, q) ⊗ v` for `i ≥ 1`.

They make `Q ⊗_A V` a left `A∞` module over `B`, here an `A∞` right module over `Bᵐᵒᵖ`
(`TauCeti.UngradedAInfinityBimodule.balancedTensor`). This is the counterpart, with the `A∞`
structure on the other factor, of `TauCeti.UngradedAInfinityRightModule.balancedTensor`.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.balancedTensor`: the `A∞` module `Q ⊗_A V` over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.balancedTensor_act_tmul`: the operations on pure tensors.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.balancedTensor`: `Q ⊗_A V` is strictly unital
  when `Q` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (bimodules over differential algebras and their tensor products, over `𝔽₂`).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace UngradedAInfinityBimodule

variable {R A B Q V : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup Q] [Module R Q] [Module Aᵐᵒᵖ Q] [AddCommGroup V] [Module R V] [Module A V]
  {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {dV : V →ₗ[R] V} {Qm : UngradedAInfinityBimodule dB dA Q}

/-- The operations of `Q ⊗_A V` with left inputs in `B`. -/
private noncomputable def balancedTensorAct (hQ : Qm.IsRightDG)
    (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v) :
    (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (BalancedTensorProduct R A Q V →ₗ[R] BalancedTensorProduct R A Q V)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _
      (BalancedTensorProduct.ungradedDifferential hQ.isUngradedDGRightModule.map_smul hV)
  | i + 1 => MultilinearMap.mk'
      (fun b => BalancedTensorProduct.map (Qm.act (i + 1) 0 b Fin.elim0) LinearMap.id
        (hQ.act_op_smul i.succ_ne_zero b Fin.elim0) (fun _ _ => rfl))
      (fun b l x y => BalancedTensorProduct.hom_ext fun q v => by
        simp [BalancedTensorProduct.add_tmul])
      (fun b l r x => BalancedTensorProduct.hom_ext fun q v => by simp)

private theorem balancedTensorAct_tmul (hQ : Qm.IsRightDG)
    (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v) (i : ℕ) (b : Fin i → B) (q : Q)
    (v : V) :
    balancedTensorAct hQ hV i b (BalancedTensorProduct.tmul R A q v) =
      BalancedTensorProduct.tmul R A (Qm.act i 0 b Fin.elim0 q) v +
        if i = 0 then BalancedTensorProduct.tmul R A q (dV v) else 0 := by
  cases i with
  | zero => simp [balancedTensorAct, Subsingleton.elim b Fin.elim0]
  | succ i => simp [balancedTensorAct]

/-- The composite terms of the operations of `Q ⊗_A V` on pure tensors. -/
private theorem balancedTensorAct_comp_tmul (hQ : Qm.IsRightDG)
    (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v) (hV₂ : ∀ v, dV (dV v) = 0) {i : ℕ}
    (b : Fin i → B) (p : Fin (i + 1)) (q : Q) (v : V) :
    balancedTensorAct hQ hV p (fun l => b ⟨l, by omega⟩)
        (balancedTensorAct hQ hV (i - p) (fun l => b ⟨p + l, by omega⟩)
          (BalancedTensorProduct.tmul R A q v)) =
      BalancedTensorProduct.tmul R A (Qm.act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
          (Qm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 q)) v +
        ((if p = 0 then BalancedTensorProduct.tmul R A (Qm.act i 0 b Fin.elim0 q) (dV v) else 0) +
          if p = Fin.last i then BalancedTensorProduct.tmul R A (Qm.act i 0 b Fin.elim0 q) (dV v)
            else 0) := by
  rw [balancedTensorAct_tmul, map_add, balancedTensorAct_tmul, add_assoc]
  congr 1
  congr 1
  · by_cases hp : p = 0
    · subst hp
      rw [ite_eq_left (Fin.val_zero _), ite_eq_left rfl]
      congr 1
      exact ungradedFamily_apply_congr Qm.act rfl rfl
        (fun l => congrArg b (Fin.ext (Nat.zero_add _))) (fun _ => rfl) rfl
    · rw [ite_eq_right (Fin.val_ne_zero_iff.mpr hp), ite_eq_right hp]
  · by_cases hp : p = Fin.last i
    · subst hp
      rw [ite_eq_left (by simp), ite_eq_left rfl, balancedTensorAct_tmul, hV₂]
      simp
    · have := Fin.val_lt_last hp
      rw [ite_eq_right (by omega), ite_eq_right hp, map_zero]

private theorem balancedTensorAct_stasheff (hQ : Qm.IsRightDG)
    (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v) (hV₂ : ∀ v, dV (dV v) = 0) (i : ℕ)
    (b : Fin i → B) (z : BalancedTensorProduct R A Q V) :
    ∑ p : Fin (i + 1), balancedTensorAct hQ hV p (fun l => b ⟨l, by omega⟩)
        (balancedTensorAct hQ hV (i - p) (fun l => b ⟨p + l, by omega⟩) z) +
      ungradedStasheffDiff (balancedTensorAct hQ hV) dB i b z +
      ungradedStasheffMul (balancedTensorAct hQ hV) i b z = 0 := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' =>
    simp only [map_add, sum_add_distrib]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hz hz').trans (add_zero 0))
    abel
  | ht q v =>
    have hD : ungradedStasheffDiff (balancedTensorAct hQ hV) dB i b
        (BalancedTensorProduct.tmul R A q v) = BalancedTensorProduct.tmul R A
          (ungradedStasheffDiff (ungradedBimoduleLeftFamily Qm.act 0 Fin.elim0) dB i b q) v := by
      rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply, BalancedTensorProduct.sum_tmul]
      refine sum_congr rfl fun l _ => ?_
      rw [balancedTensorAct_tmul, ite_eq_right l.pos.ne', add_zero,
        ungradedBimoduleLeftFamily_apply]
    have hE : ungradedStasheffMul (balancedTensorAct hQ hV) i b
        (BalancedTensorProduct.tmul R A q v) = BalancedTensorProduct.tmul R A
          (ungradedStasheffMul (ungradedBimoduleLeftFamily Qm.act 0 Fin.elim0) i b q) v := by
      cases i with
      | zero => simp
      | succ i =>
        rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply,
          BalancedTensorProduct.sum_tmul]
        refine sum_congr rfl fun l _ => ?_
        rw [balancedTensorAct_tmul, ite_eq_right l.pos.ne', add_zero,
          ungradedBimoduleLeftFamily_apply]
    -- The terms `(…) ⊗ v` add up to the left relation of `Q` tensored with `v`, and the two terms
    -- `m_{i,1,0}(b, q) ⊗ dV v`, from `p = 0` and `p = i`, cancel in characteristic two.
    have h := congrArg (BalancedTensorProduct.tmul R A · v) (Qm.stasheff_left i b q)
    simp only [BalancedTensorProduct.add_tmul, BalancedTensorProduct.zero_tmul,
      BalancedTensorProduct.sum_tmul] at h
    rw [sum_congr rfl fun p _ => balancedTensorAct_comp_tmul hQ hV hV₂ b p q v, hD, hE,
      sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), add_self_eq_zero_of_charTwo R, add_zero,
      h]

variable (hQ : Qm.IsRightDG) (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v)
  (hV₂ : ∀ v, dV (dV v) = 0)

/-- **The `A∞` module `Q ⊗_A V` over `Bᵐᵒᵖ`** of an `A∞` bimodule `Q`, left over `B` and right
differential graded over `A`, and a differential left `A`-module `(V, dV)`, over a ring of
characteristic two: `m₁` is the tensor differential, and the other operations are those of `Q`
applied to the first factor (`TauCeti.UngradedAInfinityBimodule.balancedTensor_act_tmul`). -/
noncomputable def balancedTensor :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (BalancedTensorProduct R A Q V) :=
  .ofLeft (balancedTensorAct hQ hV) (balancedTensorAct_stasheff hQ hV hV₂)

/-- **The operations of `Q ⊗_A V` on pure tensors**:
`m_{n+1}(q ⊗ v, c₁, …, cₙ) = m_{n,1,0}(unop cₙ, …, unop c₁, q) ⊗ v`, plus `q ⊗ dV v` when
`n = 0`. -/
@[simp]
theorem balancedTensor_act_tmul (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (q : Q) (v : V) :
    (balancedTensor hQ hV hV₂).act n c (BalancedTensorProduct.tmul R A q v) =
      BalancedTensorProduct.tmul R A (Qm.act n 0 (fun l => unop (c (Fin.rev l))) Fin.elim0 q) v +
        if n = 0 then BalancedTensorProduct.tmul R A q (dV v) else 0 := by
  rw [balancedTensor, UngradedAInfinityRightModule.ofLeft_act, balancedTensorAct_tmul]

/-- The operation `m₁` of `Q ⊗_A V` is the tensor differential. -/
theorem balancedTensor_act_zero (c : Fin 0 → Bᵐᵒᵖ) :
    (balancedTensor hQ hV hV₂).act 0 c =
      BalancedTensorProduct.ungradedDifferential hQ.isUngradedDGRightModule.map_smul hV :=
  BalancedTensorProduct.hom_ext fun q v => by
    rw [balancedTensor_act_tmul, BalancedTensorProduct.ungradedDifferential_tmul, ite_eq_left rfl,
      Subsingleton.elim (fun l => unop (c (Fin.rev l))) Fin.elim0]

/-- **`Q ⊗_A V` is strictly unital when `Q` is**, for the units `op (ιB s)` of `Bᵐᵒᵖ`. -/
theorem IsStrictlyUnital.balancedTensor {S T : Type*} {ιB : S → B} {ιA : T → A}
    (hQu : Qm.IsStrictlyUnital ιB ιA) :
    (balancedTensor hQ hV hV₂).IsStrictlyUnital fun s => op (ιB s) :=
  (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn c l s hl =>
    BalancedTensorProduct.hom_ext fun q v => by
      rw [balancedTensor_act_tmul, hQu.act_eq_zero_of_left (by omega) _ (l := Fin.rev l) (s := s)
        (by rw [Fin.rev_rev, hl, unop_op]), ite_eq_right (by omega)]
      simp

end UngradedAInfinityBimodule

end TauCeti
