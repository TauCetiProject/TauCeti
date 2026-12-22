/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
public import TauCeti.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Extending an `A∞` module over `A` to an `A∞` module over `A ⊗ B`

Let `M` be an ungraded `A∞` right module over the differential algebra `(A, d)`, and `(B, d_B)` a
second ungraded differential algebra, over a ring of characteristic two. Then `B ⊗ M` is an
ungraded `A∞` right module over the tensor product algebra `A ⊗ B` with the differential
`d ⊗ 1 + 1 ⊗ d_B` (`TauCeti.UngradedAInfinityRightModule.lTensor`), whose operations are

`m_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ m_{n+1}(m, a₁, …, aₙ)` for `n ≥ 1`, and

`m₁(b₀ ⊗ m) = b₀ ⊗ m₁(m) + d_B b₀ ⊗ m`

(`TauCeti.UngradedAInfinityRightModule.lTensor_act_tmul_tmul`). In particular
`m₂(b₀ ⊗ m, a ⊗ 1) = b₀ ⊗ m₂(m, a)`. The operations commute with left multiplication on the
factor `B`, except that `m₁` satisfies the Leibniz rule for `d_B`
(`TauCeti.UngradedAInfinityRightModule.lTensor_act_smul`).

A type `DD` bimodule `N` over `A` and `B` is a type `D` structure over `A ⊗ B`, and its box tensor
product with `B ⊗ M` realizes the differential `B`-module `B ⊗ (M ⊠ N)` induced by the type `D`
structure `M ⊠ N` over `B`; see `TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`.

**The relations.** On pure tensors the `A∞` relation of `B ⊗ M` of length `n` is `b₀ b₁ ⋯ bₙ`
tensored with the relation of `M`, plus three terms carrying `d_B`, each tensored with
`m_{n+1}(m, a₁, …, aₙ)`: `d_B (b₀ b₁ ⋯ bₙ)` and `d_B b₀ · b₁ ⋯ bₙ` from the composite terms with
`m₁` outermost and innermost, and `b₀ · d_B (b₁ ⋯ bₙ)` from the differential terms. By the
Leibniz rule they add up to twice `d_B (b₀ ⋯ bₙ)`, which vanishes in characteristic two. The
relation is multilinear in the algebra inputs: `TauCeti.ungradedStasheffCompMultilinear`,
`TauCeti.ungradedStasheffDiffMultilinear` and `TauCeti.ungradedStasheffMulMultilinear` package its
three kinds of terms as multilinear maps. So it suffices to check it on pure tensors
(`MultilinearMap.ext_tmul`). In arities `n ≥ 1` the operations are the extensions
`MultilinearMap.lTensorMul` of the operations of `M` along `B`. The differential and product terms
of any family extended in this way, with values in linear maps `M → N`, are computed on pure tensors
in general (`TauCeti.ungradedStasheffDiff_lTensorMul_tmul`,
`TauCeti.ungradedStasheffMul_lTensorMul_tmul`); they also enter the relations of the morphisms and
homotopies `B ⊗ f` and `B ⊗ H` (`TauCeti.UngradedAInfinityRightModuleHom.lTensor`,
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.lTensor`).

The analogous construction for `ℤ`-graded `A∞` algebras, with Koszul signs, is
`TauCeti.AInfinityAlgebra.tensorDGAlgebra`.

Boundedness and strict unitality pass from `M` to `B ⊗ M`
(`TauCeti.UngradedAInfinityRightModule.lTensor_act_eq_zero`,
`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.lTensor`), the units of `A ⊗ B` being the
pure tensors of units.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.lTensor`: the `A∞` module `B ⊗ M` over `A ⊗ B`.

## Main results

* `TauCeti.ungradedStasheffDiff_lTensorMul_tmul` and `TauCeti.ungradedStasheffMul_lTensorMul_tmul`:
  the differential and product terms of a family extended along `B`, on pure tensors.
* `TauCeti.UngradedAInfinityRightModule.lTensor_act_tmul_tmul`: the operations on pure tensors.
* `TauCeti.UngradedAInfinityRightModule.lTensor_act_smul`: the operations are `B`-linear, up to the
  Leibniz rule of `m₁`.
* `TauCeti.UngradedAInfinityRightModule.lTensor_act_eq_zero`: `B ⊗ M` is bounded when `M` is.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.lTensor`: `B ⊗ M` is strictly unital
  when `M` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (`A∞` modules over `𝔽₂`, and type `DD` structures as type `D` structures over a tensor product
  of algebras).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (`A∞` modules).
-/

public section

open scoped TensorProduct
open Function

namespace TauCeti

/-! ### The terms of the relations of a family extended along `B` -/

section Terms

variable {R A M N B : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Ring B] [Algebra R B] {d : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- **The differential terms of a family extended along `B`.** For a family `F` of multilinear
maps with values in linear maps `M → N`, the differential terms of the family `B ⊗ F`
(`MultilinearMap.lTensorMul`) for the differential `d ⊗ 1 + 1 ⊗ d_B` of `A ⊗ B` are, on pure
tensors, `b₀ b₁ ⋯ bₙ` tensored with the differential terms of `F`, plus `b₀ d_B (b₁ ⋯ bₙ)` tensored
with `F (a₁, …, aₙ) m`, by the Leibniz rule for `d_B`. -/
theorem ungradedStasheffDiff_lTensorMul_tmul (hB : IsUngradedDGAlgebra dB)
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) (n : ℕ)
    (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    ungradedStasheffDiff (V := B ⊗[R] M →ₗ[R] B ⊗[R] N) (fun k => (F k).lTensorMul B)
        (ungradedTensorDifferential d dB) n (fun i => a i ⊗ₜ[R] b i) (b₀ ⊗ₜ[R] m) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R] ungradedStasheffDiff F d n a m +
        (b₀ * dB (List.ofFn b).prod) ⊗ₜ[R] F n a m := by
  rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply, TensorProduct.tmul_sum,
    map_prod_ofFn_of_leibniz dB hB.map_mul, Finset.mul_sum, TensorProduct.sum_tmul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Updating a tuple of pure tensors at `l` by a pure tensor updates both factor tuples.
  have hu (x : A) (y : B) : update (fun i => a i ⊗ₜ[R] b i) l (x ⊗ₜ[R] y) =
      fun i => update a l x i ⊗ₜ[R] update b l y i :=
    funext fun i => (apply_update₂ (fun _ => (· ⊗ₜ[R] ·)) a b l x y i).symm
  rw [ungradedTensorDifferential_tmul, MultilinearMap.map_update_add, LinearMap.add_apply]
  simp [hu]

/-- **The product terms of a family extended along `B`**: on pure tensors, `b₀ b₁ ⋯ bₙ` tensored
with the product terms of `F`. -/
theorem ungradedStasheffMul_lTensorMul_tmul
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)) (n : ℕ)
    (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    ungradedStasheffMul (V := B ⊗[R] M →ₗ[R] B ⊗[R] N) (fun k => (F k).lTensorMul B) n
        (fun i => a i ⊗ₜ[R] b i) (b₀ ⊗ₜ[R] m) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R] ungradedStasheffMul F n a m := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [funext (Algebra.TensorProduct.contractNth_tmul (R := R) l.castSucc a b),
      MultilinearMap.lTensorMul_tmul_tmul, List.prod_ofFn_contractNth]

end Terms

/-! ### The module `B ⊗ M` over `A ⊗ B` -/

namespace UngradedAInfinityRightModule

variable {R A M B : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Ring B] [Algebra R B]

variable {d : A →ₗ[R] A} (Mm : UngradedAInfinityRightModule d M) (dB : B →ₗ[R] B)

/-- `d_B ⊗ 1` satisfies the Leibniz rule for left multiplication on the factor `B`. -/
private theorem rTensor_smul {dB : B →ₗ[R] B} (hB : IsUngradedDGAlgebra dB) (b : B)
    (y : B ⊗[R] M) : dB.rTensor M (b • y) = dB b • y + b • dB.rTensor M y := by
  induction y using TensorProduct.inductionOn with
  | tmul b₀ m => simp [TensorProduct.smul_tmul', hB.map_mul, TensorProduct.add_tmul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']; abel

private noncomputable def lTensorAct : (n : ℕ) →
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] B) (B ⊗[R] M →ₗ[R] B ⊗[R] M)
  | 0 => (Mm.act 0).lTensorMul B + MultilinearMap.constOfIsEmpty (RingHom.id R) _ (dB.rTensor M)
  | n + 1 => (Mm.act (n + 1)).lTensorMul B

private theorem lTensorAct_tmul_tmul (n : ℕ) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    Mm.lTensorAct dB n (fun i => a i ⊗ₜ[R] b i) (b₀ ⊗ₜ[R] m) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R] Mm.act n a m + if n = 0 then dB b₀ ⊗ₜ[R] m else 0 := by
  cases n <;> simp [lTensorAct]

variable {dB}

private theorem lTensorAct_comp_tmul (hB : IsUngradedDGAlgebra dB) {n : ℕ} (k : Fin (n + 1))
    (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    Mm.lTensorAct dB (n - k) (fun l => a ⟨k + l, by omega⟩ ⊗ₜ[R] b ⟨k + l, by omega⟩)
        (Mm.lTensorAct dB k (fun l => a ⟨l, by omega⟩ ⊗ₜ[R] b ⟨l, by omega⟩) (b₀ ⊗ₜ[R] m)) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R]
          Mm.act (n - k) (fun l => a ⟨k + l, by omega⟩) (Mm.act k (fun l => a ⟨l, by omega⟩) m) +
        (if (k : ℕ) = n then dB (b₀ * (List.ofFn b).prod) ⊗ₜ[R] Mm.act n a m else 0) +
        (if (k : ℕ) = 0 then (dB b₀ * (List.ofFn b).prod) ⊗ₜ[R] Mm.act n a m else 0) := by
  have hk := k.isLt
  have hπ := List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp hk) b
  -- `m₁` of `d_B b₀ ⊗ m` adds `d_B (d_B b₀) ⊗ m = 0`; the `d_B` term of the outer operation
  -- survives only when it is `m₁`, that is when `k = n`.
  rw [lTensorAct_tmul_tmul, map_add, lTensorAct_tmul_tmul, mul_assoc, hπ]
  simp only [apply_ite (Mm.lTensorAct dB (n - k) _), lTensorAct_tmul_tmul, hB.map_map,
    TensorProduct.zero_tmul, ite_self, add_zero, map_zero]
  simp only [show (n - k = 0) = ((k : ℕ) = n) from propext (by omega)]
  -- When `k = n` (resp. `k = 0`) the inner (resp. outer) operation is the operation of arity `n`
  -- and the ordered product of the other block is empty.
  congr 1
  · congr 1
    split_ifs with h
    · have hact : Mm.act k (fun l => a ⟨l, by omega⟩) = Mm.act n a :=
        multilinearFamily_congr Mm.act h fun _ => rfl
      rw [hact, show List.ofFn (fun l : Fin k => b ⟨l, by omega⟩) = (List.ofFn b).take k from
        Fin.ofFn_take_eq_take_ofFn (by omega) b, List.take_of_length_le (by simp [h])]
    · rfl
  · split_ifs with h
    · have hact : Mm.act (n - k) (fun l => a ⟨k + l, by omega⟩) = Mm.act n a :=
        multilinearFamily_congr Mm.act (by omega) fun l => congrArg a (Fin.ext (by simp [h]))
      rw [hact, Fin.ofFn_drop_eq_drop_ofFn, h, List.drop_zero]
    · rfl

/-- The differential terms of `B ⊗ M` are those of the family `(Mm.act k).lTensorMul B`, which
differs from the operations of `B ⊗ M` only in arity `0`. -/
private theorem ungradedStasheffDiff_lTensorAct (D : A ⊗[R] B →ₗ[R] A ⊗[R] B) (n : ℕ) :
    ungradedStasheffDiff (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB) D n =
      ungradedStasheffDiff (fun k => (Mm.act k).lTensorMul B) D n := by
  funext a
  simp only [ungradedStasheffDiff_def]
  cases n with
  | zero => simp
  | succ n => simp only [lTensorAct]

/-- The product terms of `B ⊗ M` are those of the family `(Mm.act k).lTensorMul B`. -/
private theorem ungradedStasheffMul_lTensorAct (n : ℕ) :
    ungradedStasheffMul (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB) n =
      ungradedStasheffMul (fun k => (Mm.act k).lTensorMul B) n := by
  funext a
  rcases n with _ | _ | n
  · simp
  · simp [ungradedStasheffMul_succ]
  · simp only [ungradedStasheffMul_succ, lTensorAct]

private theorem lTensorAct_stasheff [CharP R 2] (hB : IsUngradedDGAlgebra dB) (n : ℕ)
    (x : Fin n → A ⊗[R] B) (y : B ⊗[R] M) :
    ungradedStasheffComp (Mm.lTensorAct dB) n x y +
        ungradedStasheffDiff (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB)
          (ungradedTensorDifferential d dB) n x y +
        ungradedStasheffMul (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB) n x y = 0 := by
  rw [← ungradedStasheffCompMultilinear_apply, ← ungradedStasheffDiffMultilinear_apply,
    ← ungradedStasheffMulMultilinear_apply, ← LinearMap.add_apply, ← LinearMap.add_apply,
    ← _root_.add_apply, ← _root_.add_apply]
  suffices h : ungradedStasheffCompMultilinear (Mm.lTensorAct dB) n +
      ungradedStasheffDiffMultilinear (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB)
        (ungradedTensorDifferential d dB) n +
      ungradedStasheffMulMultilinear (V := B ⊗[R] M →ₗ[R] B ⊗[R] M) (Mm.lTensorAct dB) n = 0 by
    simp [h]
  refine MultilinearMap.ext_tmul (R := R) (ι := Fin n) (A := A) (B := B)
    (N := B ⊗[R] M →ₗ[R] B ⊗[R] M) fun a b => ?_
  refine TensorProduct.ext' fun b₀ m => ?_
  simp only [_root_.add_apply, LinearMap.add_apply, _root_.zero_apply,
    LinearMap.zero_apply, ungradedStasheffCompMultilinear_apply,
    ungradedStasheffDiffMultilinear_apply, ungradedStasheffMulMultilinear_apply,
    ungradedStasheffComp_def]
  -- The composite terms.
  rw [Finset.sum_congr rfl fun k _ => Mm.lTensorAct_comp_tmul hB k a b b₀ m,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_val_eq, sum_ite_val_eq,
    dite_eq_left n.lt_succ_self, dite_eq_left n.succ_pos,
    ← TensorProduct.tmul_sum, ungradedStasheffDiff_lTensorAct, ungradedStasheffMul_lTensorAct,
    ungradedStasheffDiff_lTensorMul_tmul hB, ungradedStasheffMul_lTensorMul_tmul]
  have h := Mm.stasheff n a m
  rw [ungradedStasheffComp_def] at h
  have hL := hB.map_mul b₀ (List.ofFn b).prod
  set X := Mm.act n a m
  set c := b₀ * (List.ofFn b).prod
  calc _ = c ⊗ₜ[R] ((∑ k : Fin (n + 1), Mm.act (n - k) (fun l => a ⟨k + l, by omega⟩)
          (Mm.act k (fun l => a ⟨l, by omega⟩) m)) + ungradedStasheffDiff Mm.act d n a m +
          ungradedStasheffMul Mm.act n a m) +
        (dB c ⊗ₜ[R] X + dB c ⊗ₜ[R] X) := by
          rw [hL, TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
          abel
    _ = 0 := by rw [h, TensorProduct.tmul_zero, zero_add, add_self_eq_zero_of_charTwo R]


variable [CharP R 2]

/-- The **`A∞` module `B ⊗ M` over `A ⊗ B`** of an `A∞` module `M` over `A` and a differential
algebra `(B, d_B)`, over a ring of characteristic two: the operations are
`m_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ m_{n+1}(m, a₁, …, aₙ)`, plus `d_B b₀ ⊗ m`
for `n = 0` (`TauCeti.UngradedAInfinityRightModule.lTensor_act_tmul_tmul`). -/
noncomputable def lTensor (hB : IsUngradedDGAlgebra dB) :
    UngradedAInfinityRightModule (ungradedTensorDifferential d dB) (B ⊗[R] M) where
  act := Mm.lTensorAct dB
  stasheff := Mm.lTensorAct_stasheff hB

variable (hB : IsUngradedDGAlgebra dB)

private theorem lTensor_act : (Mm.lTensor hB).act = Mm.lTensorAct dB :=
  (rfl)

/-- **The operations of `B ⊗ M` on pure tensors**:
`m_{n+1}(b₀ ⊗ m, a₁ ⊗ b₁, …, aₙ ⊗ bₙ) = b₀ b₁ ⋯ bₙ ⊗ m_{n+1}(m, a₁, …, aₙ)`, plus `d_B b₀ ⊗ m`
when `n = 0`. -/
@[simp]
theorem lTensor_act_tmul_tmul (n : ℕ) (a : Fin n → A) (b : Fin n → B) (b₀ : B) (m : M) :
    (Mm.lTensor hB).act n (fun i => a i ⊗ₜ[R] b i) (b₀ ⊗ₜ[R] m) =
      (b₀ * (List.ofFn b).prod) ⊗ₜ[R] Mm.act n a m + if n = 0 then dB b₀ ⊗ₜ[R] m else 0 := by
  rw [lTensor_act, lTensorAct_tmul_tmul]

/-- The operations of `B ⊗ M` with at least one algebra input are independent of the
differential on `B`. -/
theorem lTensor_act_succ_eq {dB' : B →ₗ[R] B} (hB' : IsUngradedDGAlgebra dB') (n : ℕ) :
    (Mm.lTensor hB).act (n + 1) = (Mm.lTensor hB').act (n + 1) := by
  rw [lTensor_act, lTensor_act, lTensorAct, lTensorAct]

/-- **The operations of `B ⊗ M` are `B`-linear**, for left multiplication on the factor `B`,
except that `m₁` satisfies the Leibniz rule `m₁(b • y) = b • m₁ y + d_B b • y`. -/
theorem lTensor_act_smul (n : ℕ) (x : Fin n → A ⊗[R] B) (b : B) (y : B ⊗[R] M) :
    (Mm.lTensor hB).act n x (b • y) =
      b • (Mm.lTensor hB).act n x y + if n = 0 then dB b • y else 0 := by
  rw [lTensor_act]
  cases n with
  | zero =>
    simp only [lTensorAct, _root_.add_apply,
      MultilinearMap.constOfIsEmpty_apply, Function.const_apply, LinearMap.add_apply,
      MultilinearMap.lTensorMul_apply_smul, rTensor_smul hB, smul_add, ite_true]
    abel
  | succ n =>
    simp only [lTensorAct, MultilinearMap.lTensorMul_apply_smul,
      Nat.succ_ne_zero, ite_false, add_zero]

/-- **`B ⊗ M` is bounded when `M` is**: its operation `m_{n+1}`, `n ≥ 1`, vanishes when that of
`M` does. -/
theorem lTensor_act_eq_zero {n : ℕ} (hn : n ≠ 0) (h : Mm.act n = 0) :
    (Mm.lTensor hB).act n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [lTensor_act, lTensorAct, h, MultilinearMap.lTensorMul_zero]

/-- The operations of `B ⊗ M` vanish from arity `K + 1` on when those of `M` vanish from arity `K`
on. -/
theorem lTensor_act_eq_zero_of_le {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) :
    ∀ k, K + 1 ≤ k → (Mm.lTensor hB).act k = 0 :=
  fun k hk => Mm.lTensor_act_eq_zero hB (by omega) (hK k (by omega))

/-- The operations of `B ⊗ M` vanish from some arity on when those of `M` do. -/
theorem exists_forall_ge_lTensor_act_eq_zero (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    ∃ K, ∀ k, K ≤ k → (Mm.lTensor hB).act k = 0 :=
  let ⟨K, hK⟩ := hM
  ⟨K + 1, Mm.lTensor_act_eq_zero_of_le hB hK⟩

/-- **`B ⊗ M` is strictly unital when `M` is**: if the operations `m_{n+1}`, `n ≥ 2`, of `M`
vanish on every input `ι s`, those of `B ⊗ M` vanish on every input `ι s ⊗ ι_B t`. -/
theorem IsStrictlyUnital.lTensor {S T : Type*} {ι : S → A} {ιB : T → B}
    (hMm : Mm.IsStrictlyUnital ι) :
    (Mm.lTensor hB).IsStrictlyUnital fun st : S × T => ι st.1 ⊗ₜ[R] ιB st.2 := by
  refine (Mm.lTensor hB).isStrictlyUnital_iff.2 fun n hn a i st hai => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [lTensor_act, lTensorAct,
    MultilinearMap.lTensorMul_apply_eq_zero (fun a' ha' => hMm.act_eq_zero hn ha') hai]

end UngradedAInfinityRightModule

end TauCeti
