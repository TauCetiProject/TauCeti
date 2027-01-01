/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# `A∞` bimodules whose right structure is differential

Let `(B, dB)` and `(A, dA)` be algebras with linear maps. An ungraded `A∞` bimodule `_B P_A`
(`TauCeti.UngradedAInfinityBimodule`) is **right differential graded** when `P` is an ordinary right
`A`-module, `m_{0,1,1}` is the right action, and every other operation with a right input vanishes
(`TauCeti.UngradedAInfinityBimodule.IsRightDG`). The operations with no right input may be
arbitrary: `P` is then an `A∞` module over `B` on the left and a differential module over `A` on the
right. Over a ring of characteristic two the bimodule relations say that

* `m_{0,1,0}` is a differential satisfying the Leibniz rule for the right action
  (`TauCeti.UngradedAInfinityBimodule.IsRightDG.isUngradedDGRightModule`);
* the operations `m_{i,1,0}`, `i ≥ 1`, are right `A`-linear
  (`TauCeti.UngradedAInfinityBimodule.IsRightDG.act_op_smul`);
* the operations `m_{i,1,0}` satisfy the relations of a left `A∞` module over `B`
  (`TauCeti.UngradedAInfinityBimodule.stasheff_left`, which holds for every `A∞` bimodule).

Conversely these data define a right differential graded bimodule
(`TauCeti.UngradedAInfinityBimodule.ofRightDG`). The bar resolution of an `A∞` bimodule in its right
variable is the main example. An ordinary differential bimodule
(`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityBimodule`) is one in which the operations
`m_{i,1,0}`, `i ≥ 2`, vanish too.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.IsRightDG`: the right structure of the bimodule is that of a
  differential module.
* `TauCeti.UngradedAInfinityBimodule.ofRightDG`: the right differential graded bimodule of a
  differential right module with commuting left operations.

## Main results

* `TauCeti.UngradedAInfinityBimodule.IsRightDG.toRightModule_eq`: the underlying right module of a
  right differential graded bimodule is a differential module viewed as an `A∞` module.
* `TauCeti.UngradedAInfinityBimodule.isRightDG_ofRightDG`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂`).
-/

public section

open Finset MulOpposite

namespace TauCeti

open UngradedAInfinityRightModuleHom

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dB : B →ₗ[R] B} {dA : A →ₗ[R] A}

/-- The composite terms of two families of bimodule components are the sums, over the ways of
distributing the left inputs, of the composite terms of right-module components. -/
theorem ungradedBimoduleComp_eq_sum_compMap {M' N : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N]
    (φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp φ ψ i j b a m =
      ∑ p : Fin (i + 1), compMap (fun n => φ p n fun l => b ⟨l, by omega⟩)
        (fun n => ψ (i - p) n fun l => b ⟨p + l, by omega⟩) j a m := by
  simp only [ungradedBimoduleComp_def, compMap_apply]

/-- When all the left inputs are taken first, the remaining components have no left input. -/
theorem ungradedFamily_sub_last {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] N'))) (i : ℕ) (b : Fin i → B) :
    (fun n => F (i - Fin.last i) n fun l => b ⟨Fin.last i + l, by omega⟩) =
      fun n => F 0 n Fin.elim0 :=
  funext fun n => MultilinearMap.ext fun a => LinearMap.ext fun m =>
    ungradedFamily_apply_congr F (by simp) rfl (fun l => absurd l.isLt (by simp)) (fun _ => rfl) rfl

/-! ### The relations of operations without mixed inputs -/

section Mixed

variable (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
  (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M)))

/-- With no right input, the left-hand side of a bimodule relation is that of the relation of a left
module. -/
private theorem stasheffLHS_zero_right (dB : B →ₗ[R] B) (dA : A →ₗ[R] A) (i : ℕ) (b : Fin i → B)
    (m : M) :
    ungradedBimoduleComp F F i 0 b Fin.elim0 m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F 0 Fin.elim0) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F 0 Fin.elim0) i b m +
        ungradedStasheffDiff (fun n => F i n b) dA 0 Fin.elim0 m +
        ungradedStasheffMul (fun n => F i n b) 0 Fin.elim0 m =
      ∑ p : Fin (i + 1), F p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
          (F (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F 0 Fin.elim0) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F 0 Fin.elim0) i b m := by
  rw [ungradedStasheffMul_zero_apply, add_zero, ungradedStasheffDiff_apply (F i · b),
    Fin.sum_univ_zero, add_zero, ungradedBimoduleComp_def]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_one]
  exact ungradedFamily_apply_congr F rfl rfl (fun _ => rfl) (fun l => l.elim0)
    (ungradedFamily_apply_congr F rfl rfl (fun _ => rfl) (fun l => l.elim0) rfl)

variable {F}

/-- When the operations with both left and right inputs vanish, the left-hand side of a bimodule
relation with both left and right inputs has only two terms. -/
private theorem stasheffLHS_eq (hF : ∀ i j, i ≠ 0 → j ≠ 0 → F i j = 0) {i j : ℕ} (hi : i ≠ 0)
    (hj : j ≠ 0) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp F F i j b a m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m +
        ungradedStasheffDiff (fun n => F i n b) dA j a m +
        ungradedStasheffMul (fun n => F i n b) j a m =
      F 0 j Fin.elim0 a (F i 0 b Fin.elim0 m) + F i 0 b Fin.elim0 (F 0 j Fin.elim0 a m) := by
  have h0 {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (b : Fin i → B) (a : Fin j → A) (m : M) :
      F i j b a m = 0 := by rw [hF i j hi hj]; rfl
  have hdB : ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m = 0 := by
    rw [ungradedStasheffDiff_apply]
    exact sum_eq_zero fun l _ => by rw [ungradedBimoduleLeftFamily_apply, h0 hi hj]
  have hdA : ungradedStasheffDiff (fun n => F i n b) dA j a m = 0 := by
    rw [ungradedStasheffDiff_apply]
    exact sum_eq_zero fun l _ => h0 hi hj _ _ _
  have hmB : ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [ungradedStasheffMul_succ_apply]
    exact sum_eq_zero fun l _ => by rw [ungradedBimoduleLeftFamily_apply, h0 l.pos.ne' hj]
  have hmA : ungradedStasheffMul (fun n => F i n b) j a m = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [ungradedStasheffMul_succ_apply]
    exact sum_eq_zero fun l _ => h0 hi l.pos.ne' _ _ _
  rw [hdB, hdA, hmB, hmA, add_zero, add_zero, add_zero, add_zero,
    ungradedBimoduleComp_eq_sum_compMap,
    sum_eq_add (0 : Fin (i + 1)) (Fin.last i) (by simpa [Fin.ext_iff] using hi.symm) ?_ (by simp)
      (by simp)]
  · congr 1
    · rw [compMap_apply_of_map_add_one_eq_zero_right _ _ fun k => by
        rw [hF _ _ (by simpa using hi) k.succ_ne_zero, _root_.zero_apply]]
      exact ungradedFamily_apply_congr F rfl rfl (fun l => l.elim0) (fun _ => rfl)
        (ungradedFamily_apply_congr F rfl rfl
          (fun l => congrArg b (Fin.ext (Nat.zero_add _))) (fun _ => rfl) rfl)
    · rw [compMap_apply_of_map_add_one_eq_zero_left _ _ fun k => by
        rw [hF _ _ (by simpa using hi) k.succ_ne_zero, _root_.zero_apply]]
      exact ungradedFamily_apply_congr F rfl rfl (fun _ => rfl) (fun _ => rfl)
        (ungradedFamily_apply_congr F (by simp) rfl
          (fun l => absurd l.isLt (by simp)) (fun _ => rfl) rfl)
  · rintro p - ⟨hp0, hpi⟩
    have hp0 : (p : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hp0
    have hpi : (p : ℕ) < i := Fin.val_lt_last hpi
    rw [compMap_apply_of_map_add_one_eq_zero_left _ _ fun k => by
      rw [hF _ _ hp0 k.succ_ne_zero, _root_.zero_apply], h0 (by omega) hj, map_zero]

end Mixed

namespace UngradedAInfinityBimodule

variable (Mm : UngradedAInfinityBimodule dB dA M) in
/-- The operations with no right input of any `A∞` bimodule satisfy the relations of a left `A∞`
module over `B`. -/
theorem stasheff_left (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), Mm.act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
        (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act 0 Fin.elim0) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act 0 Fin.elim0) i b m = 0 := by
  rw [← stasheffLHS_zero_right Mm.act dB dA]
  exact Mm.stasheff i 0 b Fin.elim0 m

variable [Module Aᵐᵒᵖ M]

/-- An `A∞` bimodule is **right differential graded** when `m_{0,1,1}` is the right action of `A` on
the underlying module and every other operation with a right input vanishes. -/
structure IsRightDG (Mm : UngradedAInfinityBimodule dB dA M) : Prop where
  /-- The operation `m_{0,1,1}` is the right action. -/
  act_zero_one (b : Fin 0 → B) (a : Fin 1 → A) (m : M) : Mm.act 0 1 b a m = op (a 0) • m
  /-- The other operations with a right input vanish. -/
  act_eq_zero {i j : ℕ} (hj : j ≠ 0) (hij : 2 ≤ i + j) : Mm.act i j = 0

namespace IsRightDG

variable {Mm : UngradedAInfinityBimodule dB dA M} (hMm : Mm.IsRightDG)
include hMm

/-- **The underlying differential right module** of a right differential graded bimodule, with
differential `m_{0,1,0}`. -/
theorem isUngradedDGRightModule [CharP R 2] :
    IsUngradedDGRightModule dA (Mm.act 0 0 Fin.elim0 Fin.elim0) where
  map_smul c m := by
    have h := Mm.toRightModule.stasheff 1 (fun _ => c) m
    rw [ungradedStasheffComp_def, Fin.sum_univ_two, ungradedStasheffDiff_apply, Fin.sum_univ_one,
      ungradedStasheffMul_succ_apply, Fin.sum_univ_zero, add_zero] at h
    simp only [toRightModule_act] at h
    have h1 (x : M) := hMm.act_zero_one Fin.elim0 (fun _ => c) x
    have h2 := hMm.act_zero_one Fin.elim0 (fun _ => dA c) m
    rw [show Function.update (fun _ : Fin 1 => c) 0 (dA c) = fun _ => dA c from
      funext fun l => by rw [Subsingleton.elim l 0, Function.update_self], h2] at h
    have h3 : op c • Mm.act 0 0 Fin.elim0 Fin.elim0 m +
        Mm.act 0 0 Fin.elim0 Fin.elim0 (op c • m) + op (dA c) • m = 0 := by
      rw [← h1, ← h1, ← h]
      have h0 (e : Fin 0 → A) : Mm.act 0 0 Fin.elim0 e = Mm.act 0 0 Fin.elim0 Fin.elim0 :=
        congrArg _ (Subsingleton.elim _ _)
      congr! 3
      · exact congr($(h0 _) m).symm
      · exact (h0 _).symm
    rw [add_right_comm, add_eq_zero_iff_eq_of_charTwo R] at h3
    exact h3.symm
  map_map m := Mm.act_zero_zero_act_zero_zero _ _ _ _ m

/-- The underlying right module of a right differential graded bimodule is its underlying
differential module, viewed as an `A∞` module. -/
theorem toRightModule_eq [CharP R 2] [IsScalarTower R Aᵐᵒᵖ M] :
    Mm.toRightModule = hMm.isUngradedDGRightModule.toUngradedAInfinityRightModule := by
  ext n a m
  rw [toRightModule_act]
  match n with
  | 0 => rw [IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_zero,
      Subsingleton.elim a Fin.elim0]
  | 1 => rw [IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_one, hMm.act_zero_one]
  | n + 2 => rw [hMm.act_eq_zero (by omega) (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityRightModule_act_add_two]; rfl

/-- The operations with no right input and some left input are right `A`-linear. -/
theorem act_op_smul [CharP R 2] {i : ℕ} (hi : i ≠ 0) (b : Fin i → B) (a : Fin 0 → A) (c : A)
    (m : M) : Mm.act i 0 b a (op c • m) = op c • Mm.act i 0 b a m := by
  have h := Mm.stasheff i 1 b (fun _ => c) m
  rw [stasheffLHS_eq (fun _ _ _ hj => hMm.act_eq_zero hj (by omega)) hi one_ne_zero,
    hMm.act_zero_one, hMm.act_zero_one, add_eq_zero_iff_eq_of_charTwo R] at h
  rw [Subsingleton.elim a Fin.elim0, h]

end IsRightDG

/-! ### The bimodule of a differential right module with left operations -/

section OfRightDG

variable [IsScalarTower R Aᵐᵒᵖ M] [CharP R 2] {dM : M →ₗ[R] M}
  (hM : IsUngradedDGRightModule dA dM)
  (L : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M))

/-- The operations of `TauCeti.UngradedAInfinityBimodule.ofRightDG`. -/
private noncomputable def rightDGAct : (i j : ℕ) → MultilinearMap (RingHom.id R)
    (fun _ : Fin i => B) (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M))
  | 0, j => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (hM.toUngradedAInfinityRightModule.act j)
  | i + 1, 0 => (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 => A)
      (M →ₗ[R] M)).toLinearMap.compMultilinearMap (L (i + 1))
  | _ + 1, _ + 1 => 0

private theorem rightDGAct_eq_zero {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    rightDGAct hM L i j = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rfl

variable {L}

private theorem rightDGAct_zero_right (hL : ∀ b, L 0 b = dM) (i : ℕ) (b : Fin i → B)
    (a : Fin 0 → A) : rightDGAct hM L i 0 b a = L i b := by
  cases i with
  | zero => exact (LinearMap.ext fun m =>
      hM.toUngradedAInfinityRightModule_act_zero a m).trans (hL b).symm
  | succ i => rfl

/-- **A right differential graded bimodule from its left operations.** Over a ring of
characteristic two, let `(M, dM)` be a differential right module over `(A, dA)`, and let
`L i : B^{⊗ i} ⊗ M → M` be operations with `L 0 = dM` satisfying the relations of a left `A∞` module
over `B`, right `A`-linear for `i ≥ 1`. Then `m_{i,1,0} = L i` and the right action `m_{0,1,1}`
make `M` an `A∞` bimodule, with all other operations zero. -/
noncomputable def ofRightDG (hL : ∀ b, L 0 b = dM)
    (hsmul : ∀ i ≠ 0, ∀ (b : Fin i → B) (c : A) (m : M), L i b (op c • m) = op c • L i b m)
    (hstasheff : ∀ (i : ℕ) (b : Fin i → B) (m : M),
      ∑ p : Fin (i + 1), L p (fun l => b ⟨l, by omega⟩)
          (L (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff L dB i b m + ungradedStasheffMul L i b m = 0) :
    UngradedAInfinityBimodule dB dA M where
  act := rightDGAct hM L
  stasheff i j b a m := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (ungradedBimoduleStasheff_zero_left _ dB dA j b a m).trans
        (hM.toUngradedAInfinityRightModule.stasheff j a m)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hF : ungradedBimoduleLeftFamily (rightDGAct hM L) 0 Fin.elim0 = L := funext fun n =>
        MultilinearMap.ext fun b => by
          rw [ungradedBimoduleLeftFamily_apply, rightDGAct_zero_right hM hL]
      rw [Subsingleton.elim a Fin.elim0, stasheffLHS_zero_right, hF]
      simp only [rightDGAct_zero_right hM hL]
      exact hstasheff i b m
    · rw [stasheffLHS_eq (fun _ _ => rightDGAct_eq_zero hM L) hi.ne' hj.ne',
        rightDGAct_zero_right hM hL]
      change hM.toUngradedAInfinityRightModule.act j a (L i b m) +
        L i b (hM.toUngradedAInfinityRightModule.act j a m) = 0
      match j, hj with
      | 1, _ =>
        rw [hM.toUngradedAInfinityRightModule_act_one, hM.toUngradedAInfinityRightModule_act_one,
          hsmul i hi.ne']
        exact add_self_eq_zero_of_charTwo R _
      | j + 2, _ => simp

variable (hL : ∀ b, L 0 b = dM)
  (hsmul : ∀ i ≠ 0, ∀ (b : Fin i → B) (c : A) (m : M), L i b (op c • m) = op c • L i b m)
  (hstasheff : ∀ (i : ℕ) (b : Fin i → B) (m : M),
    ∑ p : Fin (i + 1), L p (fun l => b ⟨l, by omega⟩)
        (L (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff L dB i b m + ungradedStasheffMul L i b m = 0)

/-- The operations of `ofRightDG` with no right input are the given left operations. -/
@[simp]
theorem ofRightDG_act_zero_right (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) :
    (ofRightDG hM hL hsmul hstasheff).act i 0 b a = L i b :=
  rightDGAct_zero_right hM hL i b a

/-- The underlying right module of `ofRightDG` is the given differential module, viewed as an `A∞`
module. -/
@[simp]
theorem toRightModule_ofRightDG :
    (ofRightDG hM hL hsmul hstasheff).toRightModule = hM.toUngradedAInfinityRightModule :=
  UngradedAInfinityRightModule.ext <| funext fun _ => MultilinearMap.ext fun _ =>
    toRightModule_act _ _ _

/-- The operations of `ofRightDG` with left and right inputs vanish. -/
theorem ofRightDG_act_eq_zero {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    (ofRightDG hM hL hsmul hstasheff).act i j = 0 :=
  rightDGAct_eq_zero hM L hi hj

/-- The bimodule `ofRightDG` is right differential graded. -/
theorem isRightDG_ofRightDG : (ofRightDG hM hL hsmul hstasheff).IsRightDG where
  act_zero_one b a m := by
    rw [Subsingleton.elim b Fin.elim0, ← toRightModule_act, toRightModule_ofRightDG,
      hM.toUngradedAInfinityRightModule_act_one]
  act_eq_zero {i j} hj hij := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine MultilinearMap.ext fun b => MultilinearMap.ext fun a => ?_
      rw [Subsingleton.elim b Fin.elim0, ← toRightModule_act, toRightModule_ofRightDG,
        hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le (by omega)]
      rfl
    · exact ofRightDG_act_eq_zero hM hL hsmul hstasheff hi hj

end OfRightDG

end UngradedAInfinityBimodule

end TauCeti
