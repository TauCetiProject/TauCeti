/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.OfLeft
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Opposite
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

A morphism `f : Q → Q'` of such bimodules whose components with a right input vanish has right
`A`-linear components `f_{i,1,0}`, and induces the morphism `f ⊗ 1` of `A∞` modules over `Bᵐᵒᵖ`
(`TauCeti.UngradedAInfinityBimoduleHom.balancedRTensor`) with components
`(b₁, …, bᵢ, q ⊗ v) ↦ f_{i,1,0}(b₁, …, bᵢ, q) ⊗ v`, functorially in `f`. It is not strict in
general.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.balancedTensor`: the `A∞` module `Q ⊗_A V` over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityBimoduleHom.balancedRTensor`: the morphism `f ⊗ 1`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.balancedTensor_act_tmul`: the operations on pure tensors.
* `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.balancedTensor`: `Q ⊗_A V` is strictly unital
  when `Q` is.
* `TauCeti.UngradedAInfinityBimoduleHom.balancedRTensor_id`,
  `TauCeti.UngradedAInfinityBimoduleHom.balancedRTensor_comp`: functoriality of `f ⊗ 1`.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.balancedRTensor`: `f ⊗ 1` is strictly
  unital when `f` is.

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
    -- With a left input, the operations act on `q ⊗ v` through `q` alone.
    have hT (k : ℕ) (hk : k ≠ 0) (b' : Fin k → B) :
        balancedTensorAct hQ hV k b' (BalancedTensorProduct.tmul R A q v) =
          (BalancedTensorProduct.mk R A).flip v
            (ungradedBimoduleLeftFamily Qm.act 0 Fin.elim0 k b' q) := by
      rw [balancedTensorAct_tmul, ite_eq_right hk, add_zero, ungradedBimoduleLeftFamily_apply,
        LinearMap.flip_apply, BalancedTensorProduct.mk_apply]
    -- The terms `(…) ⊗ v` add up to the left relation of `Q` tensored with `v`, and the two terms
    -- `m_{i,1,0}(b, q) ⊗ dV v`, from `p = 0` and `p = i`, cancel in characteristic two.
    have h := congrArg (BalancedTensorProduct.tmul R A · v) (Qm.stasheff_left i b q)
    simp only [BalancedTensorProduct.add_tmul, BalancedTensorProduct.zero_tmul,
      BalancedTensorProduct.sum_tmul] at h
    -- On `q ⊗ v`, the operations are those of `Q` on `q`, plus `dV` on `v` in arity zero.
    rw [sum_comp_apply_of_apply_eq_add_ite (fun i b => balancedTensorAct hQ hV i b)
      (fun y => BalancedTensorProduct.tmul R A y.1 y.2)
      (fun i b y => (Qm.act i 0 b Fin.elim0 y.1, y.2)) (fun y => (y.1, dV y.2))
      (fun i b y => balancedTensorAct_tmul hQ hV i b y.1 y.2)
      (fun y => by rw [hV₂, BalancedTensorProduct.tmul_zero]) i b (q, v)]
    dsimp only
    rw [ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ _ _ hT,
      ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ _ _ hT, LinearMap.flip_apply,
      LinearMap.flip_apply, BalancedTensorProduct.mk_apply, BalancedTensorProduct.mk_apply,
      add_self_eq_zero_of_charTwo R, add_zero, h]

variable (hQ : Qm.IsRightDG) (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v)
  (hV₂ : ∀ v, dV (dV v) = 0)

/-- **The `A∞` module `Q ⊗_A V` over `Bᵐᵒᵖ`** of an `A∞` bimodule `Q`, left over `B` and right
differential graded over `A`, and a differential left `A`-module `(V, dV)`, over a ring of
characteristic two: `m₁` is the tensor differential, and the other operations are those of `Q`
applied to the first factor (`TauCeti.UngradedAInfinityBimodule.balancedTensor_act_tmul`). -/
noncomputable def balancedTensor :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) (BalancedTensorProduct R A Q V) :=
  .ofLeft (balancedTensorAct hQ hV) (balancedTensorAct_stasheff hQ hV hV₂)

private theorem balancedTensor_act (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (balancedTensor hQ hV hV₂).act n c =
      balancedTensorAct hQ hV n fun l => unop (c (Fin.rev l)) := by
  rw [balancedTensor, UngradedAInfinityRightModule.ofLeft_act]

/-- **The operations of `Q ⊗_A V` on pure tensors**:
`m_{n+1}(q ⊗ v, c₁, …, cₙ) = m_{n,1,0}(unop cₙ, …, unop c₁, q) ⊗ v`, plus `q ⊗ dV v` when
`n = 0`. -/
@[simp]
theorem balancedTensor_act_tmul (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (q : Q) (v : V) :
    (balancedTensor hQ hV hV₂).act n c (BalancedTensorProduct.tmul R A q v) =
      BalancedTensorProduct.tmul R A (Qm.act n 0 (fun l => unop (c (Fin.rev l))) Fin.elim0 q) v +
        if n = 0 then BalancedTensorProduct.tmul R A q (dV v) else 0 := by
  rw [balancedTensor_act, balancedTensorAct_tmul]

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

/-! ### Functoriality in the bimodule -/

namespace UngradedAInfinityBimoduleHom

open UngradedAInfinityBimodule

variable {R A B Q Q' Q'' V : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [AddCommGroup Q] [Module R Q] [Module Aᵐᵒᵖ Q] [AddCommGroup Q'] [Module R Q']
  [Module Aᵐᵒᵖ Q'] [AddCommGroup Q''] [Module R Q''] [Module Aᵐᵒᵖ Q''] [AddCommGroup V]
  [Module R V] [Module A V] {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {dV : V →ₗ[R] V}
  {Qm : UngradedAInfinityBimodule dB dA Q} {Qm' : UngradedAInfinityBimodule dB dA Q'}
  {Qm'' : UngradedAInfinityBimodule dB dA Q''} (hQ : Qm.IsRightDG) (hQ' : Qm'.IsRightDG)
  (hQ'' : Qm''.IsRightDG) (hV : ∀ (a : A) (v : V), dV (a • v) = dA a • v + a • dV v)
  (hV₂ : ∀ v, dV (dV v) = 0) {f : UngradedAInfinityBimoduleHom Qm Qm'}
  (hf : ∀ i j, f.map i (j + 1) = 0)

/-- The components of `f ⊗ 1` with left inputs in `B`. -/
private noncomputable def balancedRTensorMap (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (BalancedTensorProduct R A Q V →ₗ[R] BalancedTensorProduct R A Q' V) :=
  MultilinearMap.mk'
    (fun b => BalancedTensorProduct.map (f.map i 0 b Fin.elim0) LinearMap.id
      (map_op_smul hQ hQ' hf i b Fin.elim0) (fun _ _ => rfl))
    (fun b l x y => BalancedTensorProduct.hom_ext fun q v => by
      simp [BalancedTensorProduct.add_tmul])
    (fun b l r x => BalancedTensorProduct.hom_ext fun q v => by simp)

private theorem balancedRTensorMap_tmul (i : ℕ) (b : Fin i → B) (q : Q) (v : V) :
    balancedRTensorMap hQ hQ' hf i b (BalancedTensorProduct.tmul R A q v) =
      BalancedTensorProduct.tmul R A (f.map i 0 b Fin.elim0 q) v := by
  simp [balancedRTensorMap]

private theorem balancedRTensorMap_stasheff (i : ℕ) (b : Fin i → B)
    (z : BalancedTensorProduct R A Q V) :
    ∑ p : Fin (i + 1), balancedRTensorMap hQ hQ' hf p (fun l => b ⟨l, by omega⟩)
        (balancedTensorAct hQ hV (i - p) (fun l => b ⟨p + l, by omega⟩) z) +
      ∑ p : Fin (i + 1), balancedTensorAct hQ' hV p (fun l => b ⟨l, by omega⟩)
        (balancedRTensorMap hQ hQ' hf (i - p) (fun l => b ⟨p + l, by omega⟩) z) +
      ungradedStasheffDiff (balancedRTensorMap hQ hQ' hf) dB i b z +
      ungradedStasheffMul (balancedRTensorMap hQ hQ' hf) i b z = 0 := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' =>
    simp only [map_add, sum_add_distrib]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hz hz').trans (add_zero 0))
    abel
  | ht q v =>
    have hT (k : ℕ) (_ : k ≠ 0) (b' : Fin k → B) :
        balancedRTensorMap hQ hQ' hf k b' (BalancedTensorProduct.tmul R A q v) =
          (BalancedTensorProduct.mk R A).flip v
            (ungradedBimoduleLeftFamily f.map 0 Fin.elim0 k b' q) := by
      rw [balancedRTensorMap_tmul, ungradedBimoduleLeftFamily_apply, LinearMap.flip_apply,
        BalancedTensorProduct.mk_apply]
    -- The terms `(…) ⊗ v` add up to the left relation of `f` tensored with `v`. The differential of
    -- `V` occurs in `f_{i,1,0}(b, q) ⊗ dV v` twice, for `p = i` in the first sum and for `p = 0` in
    -- the second; these cancel in characteristic two.
    have h := congrArg (BalancedTensorProduct.tmul R A · v) (f.stasheff_left i b Fin.elim0 q)
    simp only [BalancedTensorProduct.add_tmul, BalancedTensorProduct.zero_tmul,
      BalancedTensorProduct.sum_tmul] at h
    have h1 : ∑ p : Fin (i + 1), (if i - (p : ℕ) = 0 then BalancedTensorProduct.tmul R A
          (f.map p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0 q) (dV v) else 0) =
        BalancedTensorProduct.tmul R A (f.map i 0 b Fin.elim0 q) (dV v) := by
      rw [Fintype.sum_eq_single (Fin.last i) fun p hp => by
        have := Fin.val_lt_last hp
        rw [ite_eq_right (by omega)], ite_eq_left (by simp)]
      rfl
    have h2 : ∑ p : Fin (i + 1), (if (p : ℕ) = 0 then BalancedTensorProduct.tmul R A
          (f.map (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 q) (dV v) else 0) =
        BalancedTensorProduct.tmul R A (f.map i 0 b Fin.elim0 q) (dV v) := by
      rw [Fintype.sum_eq_single 0 fun p hp => ite_eq_right (Fin.val_ne_zero_iff.mpr hp),
        ite_eq_left (Fin.val_zero _)]
      exact congr(BalancedTensorProduct.tmul R A
        ($(ungradedFamily_sub_zero f.map i b) 0 Fin.elim0 q) (dV v))
    have h3 := add_self_eq_zero_of_charTwo R
      (BalancedTensorProduct.tmul R A (f.map i 0 b Fin.elim0 q) (dV v))
    rw [ungradedStasheffDiff_apply_eq_map_of_apply_eq_map _ _ _ hT,
      ungradedStasheffMul_apply_eq_map_of_apply_eq_map _ _ _ hT]
    simp only [balancedTensorAct_tmul, balancedRTensorMap_tmul, map_add, sum_add_distrib,
      apply_ite (balancedRTensorMap hQ hQ' hf _ _), map_zero, h1, h2, LinearMap.flip_apply,
      BalancedTensorProduct.mk_apply]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h h3).trans (add_zero 0))
    abel

/-- **The morphism `f ⊗ 1 : Q ⊗_A V → Q' ⊗_A V`** of `A∞` modules over `Bᵐᵒᵖ` induced by a morphism
`f` of right differential graded bimodules whose components with a right input vanish. -/
noncomputable def balancedRTensor :
    UngradedAInfinityRightModuleHom (balancedTensor hQ hV hV₂) (balancedTensor hQ' hV hV₂) :=
  .ofLeft (balancedTensor_act hQ hV hV₂) (balancedTensor_act hQ' hV hV₂)
    (balancedRTensorMap hQ hQ' hf) (balancedRTensorMap_stasheff hQ hQ' hV hf)

private theorem balancedRTensor_map (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (balancedRTensor hQ hQ' hV hV₂ hf).map n c =
      balancedRTensorMap hQ hQ' hf n fun l => unop (c (Fin.rev l)) := by
  rw [balancedRTensor, UngradedAInfinityRightModuleHom.ofLeft_map]

/-- **The components of `f ⊗ 1` on pure tensors**:
`(f ⊗ 1)_{n+1}(q ⊗ v, c₁, …, cₙ) = f_{n,1,0}(unop cₙ, …, unop c₁, q) ⊗ v`. -/
@[simp]
theorem balancedRTensor_map_tmul (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (q : Q) (v : V) :
    (balancedRTensor hQ hQ' hV hV₂ hf).map n c (BalancedTensorProduct.tmul R A q v) =
      BalancedTensorProduct.tmul R A
        (f.map n 0 (fun l => unop (c (Fin.rev l))) Fin.elim0 q) v := by
  rw [balancedRTensor_map, balancedRTensorMap_tmul]

/-- The component of `f ⊗ 1` with no algebra input is the map of tensor products induced by
`f_{0,1,0}`. -/
theorem balancedRTensor_map_zero (c : Fin 0 → Bᵐᵒᵖ) :
    (balancedRTensor hQ hQ' hV hV₂ hf).map 0 c =
      BalancedTensorProduct.map (f.map 0 0 Fin.elim0 Fin.elim0) LinearMap.id
        (map_op_smul hQ hQ' hf 0 Fin.elim0 Fin.elim0) (fun _ _ => rfl) :=
  BalancedTensorProduct.hom_ext fun q v => by
    rw [balancedRTensor_map_tmul, BalancedTensorProduct.map_tmul, LinearMap.id_apply,
      Subsingleton.elim (fun l => unop (c (Fin.rev l))) Fin.elim0]

/-- The identity induces the identity of `Q ⊗_A V`. -/
@[simp]
theorem balancedRTensor_id
    (h : ∀ i j, (UngradedAInfinityBimoduleHom.id Qm).map i (j + 1) = 0) :
    balancedRTensor hQ hQ hV hV₂ h = .id (balancedTensor hQ hV hV₂) :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun c =>
    BalancedTensorProduct.hom_ext fun q v => by
      rw [balancedRTensor_map_tmul]
      cases n <;> simp

/-- Composites induce composites: `(g ∘ f) ⊗ 1 = (g ⊗ 1) ∘ (f ⊗ 1)`. -/
theorem balancedRTensor_comp {g : UngradedAInfinityBimoduleHom Qm' Qm''}
    (hg : ∀ i j, g.map i (j + 1) = 0) :
    balancedRTensor hQ hQ'' hV hV₂ (comp_map_add_one_right hg hf) =
      (balancedRTensor hQ' hQ'' hV hV₂ hg).comp (balancedRTensor hQ hQ' hV hV₂ hf) :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun c =>
    BalancedTensorProduct.hom_ext fun q v => by
      rw [balancedRTensor_map_tmul, comp_map_zero_right,
        UngradedAInfinityRightModuleHom.comp_map_apply,
        sum_comp_op _ _ (balancedRTensor_map hQ' hQ'' hV hV₂ hg) _ _
          (balancedRTensor_map hQ hQ' hV hV₂ hf)]
      simp only [balancedRTensorMap_tmul, BalancedTensorProduct.sum_tmul]

/-- **`f ⊗ 1` is strictly unital when `f` is**, for the units `op (ιB s)` of `Bᵐᵒᵖ`. -/
theorem IsStrictlyUnital.balancedRTensor {S T : Type*} {ιB : S → B} {ιA : T → A}
    (hfu : f.IsStrictlyUnital ιB ιA) :
    (balancedRTensor hQ hQ' hV hV₂ hf).IsStrictlyUnital fun s => op (ιB s) :=
  UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.mpr fun n c l s hl =>
    BalancedTensorProduct.hom_ext fun q v => by
      rw [balancedRTensor_map_tmul, hfu.map_eq_zero_of_left _ (l := Fin.rev l) (s := s)
        (by rw [Fin.rev_rev, hl, unop_op])]
      simp

end UngradedAInfinityBimoduleHom

end TauCeti
