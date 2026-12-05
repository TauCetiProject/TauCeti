/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# Twisting the right action of an ungraded `A∞` bimodule

Let `_B M_A` be an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`), with operations
`m_{i,1,j} : B^{⊗ i} ⊗ M ⊗ A^{⊗ j} → M`, and let `β ∈ A` be a Maurer–Cartan element,
`d β + β * β = 0`. Feeding `β` into every right input and summing over the number of right inputs
gives operations with left inputs only,

`m^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ m_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`

(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct`), and these satisfy the `A∞` relations of a
left module over `B`. Summed over the number of right inputs, the relations of `M` with right
inputs `β, …, β` keep their composite terms and their differential and product terms in the left
inputs; their terms in the right inputs combine into insertions of the curvature
`d β + β * β = 0`. The sum is infinite in general, and the construction needs a boundedness
hypothesis: the operations vanish from some number of right inputs on, for each number of left
inputs, on the tuples of elements of a set containing `β` and `d β`.

A left `A∞` module over `B` is a right `A∞` module over the opposite algebra `Bᵐᵒᵖ`, with the order
of the algebra inputs reversed and the differential `op ∘ d ∘ unop`
(`TauCeti.UngradedAInfinityRightModule.ofLeft`). In this form the twisted operations are an
ungraded `A∞` right module over `Bᵐᵒᵖ` (`TauCeti.UngradedAInfinityBimodule.twistedLeftModule`).
This is the form in which a type `AA` bimodule is paired with a type `D` structure in bordered
Floer homology: a type `AA` bimodule over `(A(Z₁), A(Z₂))` is right over both algebras, that is
left over `A(Z₁)ᵐᵒᵖ`, and its box tensor product with a type `D` structure over `A(Z₂)` is a type
`A` module over `A(Z₁)`.

For the box tensor product, the twisting element is the coefficient matrix of a type `D`
structure in the matrix algebra `Matrix X X A`, and the bimodule is the **matrix bimodule** of row
vectors `X → M` (`TauCeti.UngradedAInfinityBimodule.matrix`), whose operations sum the operations of
`M` along the paths `x₀ → ⋯ → xⱼ` in `X`, as for the matrix module of a right module
(`TauCeti.UngradedAInfinityRightModule.matrix`). Its relations are those of `M` along each path.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.matrixAct` and `TauCeti.UngradedAInfinityBimodule.matrix`: the
  bimodule of row vectors over `B` and the matrix algebra `Matrix X X A`.
* `TauCeti.UngradedAInfinityRightModule.ofLeft`: a left `A∞` module over `B` as a right `A∞`
  module over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct`: the operations twisted by `β`.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule`: under the boundedness hypothesis, the
  twisted operations as an `A∞` right module over `Bᵐᵒᵖ`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.matrixAct_apply`: the operations of the matrix bimodule as
  sums over paths.
* `TauCeti.ungradedStasheffComp_op`, `TauCeti.ungradedStasheffDiff_op` and
  `TauCeti.ungradedStasheffMul_op`: the terms of the relations of a right module over `Bᵐᵒᵖ` are
  those of a left module over `B` on the reversed tuple.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum`: the twisted operations as
  finite sums.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`: the twisted operations satisfy the
  `A∞` relations of a left module.
* `TauCeti.UngradedAInfinityBimodule.twistedLeftModule_act`: the operations of the module over
  `Bᵐᵒᵖ` are the twisted operations on the reversed, unopposed inputs.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and their boundedness hypotheses).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

/-! ### Left modules as right modules over the opposite algebra -/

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

namespace UngradedAInfinityBimodule

variable {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} (Mm : UngradedAInfinityBimodule dB dA M)

/-! ### The bimodule of row vectors over the matrix algebra -/

section Matrix

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The operations of the **matrix bimodule**: `m_{i,1,j}(b, φ, F₁, …, Fⱼ)` sends a row vector
`φ : X → M` to the row vector whose `z`-component is the sum, over the paths
`x₀ → x₁ → ⋯ → xⱼ = z` in `X`, of `m_{i,1,j}(b, φ x₀, F₁ x₀ x₁, …, Fⱼ xⱼ₋₁ xⱼ)`
(`TauCeti.UngradedAInfinityBimodule.matrixAct_apply`): for fixed left inputs, the path sums
`TauCeti.ungradedMatrixAct` of the operations of `M`. -/
noncomputable def matrixAct (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M)) :=
  (ungradedMatrixAct X j).compMultilinearMap (Mm.act i j)

/-- For fixed left inputs `b`, the operation `m_{i,1,j}(b, ·, ·)` of the matrix bimodule is the
path sum of the operation `m_{i,1,j}(b, ·, ·)` of `M`. -/
theorem matrixAct_apply_eq (i j : ℕ) (b : Fin i → B) :
    Mm.matrixAct X i j b = ungradedMatrixAct X j (Mm.act i j b) :=
  (rfl)

/-- The `z`-component of `m_{i,1,j}(b, φ, F₁, …, Fⱼ)` in the matrix bimodule is the sum over the
paths `x₀ → ⋯ → xⱼ = z` of `m_{i,1,j}(b, φ x₀, F₁ x₀ x₁, …, Fⱼ xⱼ₋₁ xⱼ)`. -/
theorem matrixAct_apply (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A) (φ : X → M)
    (z : X) :
    Mm.matrixAct X i j b F φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then Mm.act i j b (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  rw [matrixAct_apply_eq, ungradedMatrixAct_apply]

/-- The composite terms of the matrix bimodule are sums over paths. -/
private theorem stasheffComp_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedBimoduleStasheffComp (Mm.matrixAct X) i j b F φ z = ∑ x : Fin (j + 1) → X,
      if x (Fin.last j) = z then
        ungradedBimoduleStasheffComp Mm.act i j b (fun l => F l (x l.castSucc) (x l.succ))
          (φ (x 0))
      else 0 := by
  simp only [ungradedBimoduleStasheffComp_def, Finset.sum_apply, matrixAct_apply_eq]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => ungradedMatrixAct_ungradedMatrixAct_apply X
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp q.isLt)) _ _ _ _ φ z]
  simp only [ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  -- The two sides differ only in writing the vertex `w ⟨q + l, _⟩` of a path as
  -- `w ⟨q + l, _⟩.castSucc`, and `w ⟨q + l + 1, _⟩` as `w ⟨q + l, _⟩.succ`.
  rfl

/-- The differential terms of the relations of the matrix bimodule in its left inputs are sums
over paths. -/
private theorem stasheffDiff_left_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily (Mm.matrixAct X) j F) dB i b φ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act j
          (fun l => F l (x l.castSucc) (x l.succ))) dB i b (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffDiff_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
    matrixAct_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The product terms of the relations of the matrix bimodule in its left inputs are sums over
paths. -/
private theorem stasheffMul_left_matrixAct (i j : ℕ) (b : Fin i → B) (F : Fin j → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily (Mm.matrixAct X) j F) i b φ z =
      ∑ x : Fin (j + 1) → X, if x (Fin.last j) = z then
        ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act j
          (fun l => F l (x l.castSucc) (x l.succ))) i b (φ (x 0))
      else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, ungradedBimoduleLeftFamily_apply,
      matrixAct_apply]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- The **matrix bimodule**: the row vectors `X → M` form an ungraded `A∞` bimodule over `B` and
the matrix algebra `Matrix X X A`, with the entrywise differential and the operations
`TauCeti.UngradedAInfinityBimodule.matrixAct`. Its relations are those of `M` along each path. -/
noncomputable def matrix :
    UngradedAInfinityBimodule dB (dA.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) (X → M) where
  act := Mm.matrixAct X
  stasheff i j b F φ := by
    funext z
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [stasheffComp_matrixAct, stasheffDiff_left_matrixAct, stasheffMul_left_matrixAct,
      funext fun n => Mm.matrixAct_apply_eq X i n b, ungradedStasheffDiff_ungradedMatrixAct,
      ungradedStasheffMul_ungradedMatrixAct, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    split_ifs
    · exact Mm.stasheff i j b _ _
    · simp

@[simp]
theorem matrix_act : (Mm.matrix X).act = Mm.matrixAct X :=
  (rfl)

/-- If the operations `m_{i,1,j}` of `M` vanish, so do those of the matrix bimodule. -/
theorem matrixAct_eq_zero_of_act_eq_zero {i j : ℕ} (h : Mm.act i j = 0) :
    Mm.matrixAct X i j = 0 := by
  refine MultilinearMap.ext fun b => MultilinearMap.ext fun F => LinearMap.ext fun φ =>
    funext fun z => ?_
  simp [matrixAct_apply, h]

/-- With no left inputs, the matrix bimodule has the operations of the matrix module of the
underlying right module. -/
theorem matrixAct_zero_left (j : ℕ) (b : Fin 0 → B) :
    Mm.matrixAct X 0 j b = Mm.toRightModule.matrixAct X j := by
  refine MultilinearMap.ext fun F => LinearMap.ext fun φ => funext fun z => ?_
  rw [matrixAct_apply, UngradedAInfinityRightModule.matrixAct_apply]
  simp only [toRightModule_act, Subsingleton.elim b Fin.elim0]

/-- The right module underlying the matrix bimodule is the matrix module of the underlying right
module. -/
@[simp]
theorem toRightModule_matrix : (Mm.matrix X).toRightModule = Mm.toRightModule.matrix X :=
  UngradedAInfinityRightModule.ext <| funext fun j => MultilinearMap.ext fun F => by
    rw [toRightModule_act, matrix_act, matrixAct_zero_left, UngradedAInfinityRightModule.matrix_act]

end Matrix

/-! ### Twisting the right action by a Maurer–Cartan element -/

section Twisted

variable (β : A)

/-- The operations of `M` **twisted by `β`** on the right,
`m^β_{i+1}(b₁, …, bᵢ, m) = ∑ₙ m_{i,1,n}(b₁, …, bᵢ, m, β, …, β)`, as a multilinear map in the
left inputs. It is a finite sum when `m_{i,1,n}(·, ·, β, …, β)` vanishes for large `n`
(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_eq_sum`); otherwise this `finsum` is `0` by
convention. -/
noncomputable def twistedLeftAct (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M) :=
  ∑ᶠ n, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i

theorem twistedLeftAct_def (i : ℕ) :
    Mm.twistedLeftAct β i = ∑ᶠ n, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i :=
  (rfl)

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`, the twisted operation `m^β_{i+1}` is the
sum of the operations with fewer than `K` right inputs. -/
theorem twistedLeftAct_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) :
    Mm.twistedLeftAct β i = ∑ n ∈ range K, ungradedBimoduleLeftFamily Mm.act n (fun _ => β) i := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  rw [coe_range, Set.mem_Iio]
  by_contra hKn
  exact hn (MultilinearMap.ext fun b => by
    rw [ungradedBimoduleLeftFamily_apply, h n (not_lt.mp hKn) b, _root_.zero_apply])

/-- When `m_{i,1,n}(·, ·, β, …, β)` vanishes for `n ≥ K`,
`m^β_{i+1}(b, m) = ∑_{n < K} m_{i,1,n}(b, m, β, …, β)`. -/
theorem twistedLeftAct_apply_eq_sum {i K : ℕ}
    (h : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    Mm.twistedLeftAct β i b m = ∑ n ∈ range K, Mm.act i n b (fun _ => β) m := by
  rw [Mm.twistedLeftAct_eq_sum β h, _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply]

variable {β}

/-- The composite terms of the relations of `M` with right inputs `β, …, β`, summed over at most
`2 K` right inputs, are the composites of the twisted operations, when the operations with at
least `K` right inputs `β` vanish. -/
private theorem sum_stasheffComp_const {i K : ℕ}
    (hc : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, Mm.act p n b (fun _ => β) = 0)
    (b : Fin i → B) (m : M) :
    ∑ N ∈ range (2 * K + 1), ungradedBimoduleStasheffComp Mm.act i N b (fun _ => β) m =
      ∑ p : Fin (i + 1), Mm.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) := by
  simp only [ungradedBimoduleStasheffComp_def]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hp := p.isLt
  set f : ℕ → ℕ → M := fun q r => Mm.act p r (fun l => b ⟨l, by omega⟩) (fun _ => β)
    (Mm.act (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) with hf
  have hN (N : ℕ) : ∑ q : Fin (N + 1), Mm.act p (N - q) (fun l => b ⟨l, by omega⟩)
      (fun _ => β) (Mm.act (i - p) q (fun l => b ⟨p + l, by omega⟩) (fun _ => β) m) =
        ∑ q ∈ range (N + 1), f q (N - q) :=
    Fin.sum_univ_eq_sum_range (fun q => f q (N - q)) (N + 1)
  have hfi (q r : ℕ) (hq : K ≤ q) : f q r = 0 := by
    simp [hf, hc (i - p) (by omega) q hq]
  have hfj (q r : ℕ) (hr : K ≤ r) : f q r = 0 := by
    simp [hf, hc p (by omega) r hr]
  rw [sum_congr rfl fun N _ => hN N, sum_range_triangle_two_mul_add_one K f hfi hfj,
    Mm.twistedLeftAct_apply_eq_sum β (hc (i - p) (by omega)),
    Mm.twistedLeftAct_eq_sum β (hc p (by omega)), _root_.sum_apply, LinearMap.sum_apply]
  simp only [ungradedBimoduleLeftFamily_apply, map_sum]
  rw [sum_comm]

/-- The differential terms in the left inputs of the relations of `M` with right inputs
`β, …, β`, summed over at least `K` right inputs, are those of the twisted operations, when the
operations with at least `K` right inputs `β` vanish. -/
private theorem sum_stasheffDiff_left_const {i K N₀ : ℕ} (hK : K ≤ N₀)
    (hc : ∀ n, K ≤ n → ∀ b : Fin i → B, Mm.act i n b (fun _ => β) = 0) (b : Fin i → B) (m : M) :
    ∑ N ∈ range N₀, ungradedStasheffDiff (ungradedBimoduleLeftFamily Mm.act N (fun _ => β)) dB
        i b m = ungradedStasheffDiff (Mm.twistedLeftAct β) dB i b m := by
  simp only [ungradedStasheffDiff_apply, ungradedBimoduleLeftFamily_apply]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Mm.twistedLeftAct_apply_eq_sum β fun n hn => hc n (hK.trans hn)]

/-- The product terms in the left inputs of the relations of `M` with right inputs `β, …, β`,
summed over at least `K` right inputs, are those of the twisted operations, when the operations
with at least `K` right inputs `β` vanish. -/
private theorem sum_stasheffMul_left_const {i K N₀ : ℕ} (hK : K ≤ N₀)
    (hc : ∀ p ≤ i, ∀ n, K ≤ n → ∀ b : Fin p → B, Mm.act p n b (fun _ => β) = 0)
    (b : Fin i → B) (m : M) :
    ∑ N ∈ range N₀, ungradedStasheffMul (ungradedBimoduleLeftFamily Mm.act N (fun _ => β)) i b m =
      ungradedStasheffMul (Mm.twistedLeftAct β) i b m := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [ungradedStasheffMul_succ_apply, ungradedBimoduleLeftFamily_apply]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Mm.twistedLeftAct_apply_eq_sum β fun n hn => hc i (by omega) n (hK.trans hn)]

/-- The terms in the right inputs of the relations of `M` with right inputs `β, …, β`, summed over
at most `N₀` right inputs, vanish when `β` is a Maurer–Cartan element and the differential terms
with `N₀` right inputs vanish: the differential terms with `n` right inputs and the product terms
with `n + 1` right inputs combine into insertions of `d β + β * β = 0`. -/
private theorem sum_stasheff_right_const (hβ : dA β + β * β = 0) {i N₀ : ℕ} (b : Fin i → B)
    (hlast : ∀ l : Fin N₀, Mm.act i N₀ b (Function.update (fun _ => β) l (dA β)) = 0) (m : M) :
    ∑ N ∈ range (N₀ + 1), (ungradedStasheffDiff (fun n => Mm.act i n b) dA N (fun _ => β) m +
      ungradedStasheffMul (fun n => Mm.act i n b) N (fun _ => β) m) = 0 := by
  rw [sum_add_distrib, sum_range_succ, sum_range_succ' (fun N =>
    ungradedStasheffMul (fun n => Mm.act i n b) N (fun _ => β) m), ungradedStasheffMul_zero_apply,
    add_zero, ungradedStasheffDiff_apply]
  simp only [hlast, LinearMap.zero_apply, sum_const_zero, add_zero, ungradedStasheffDiff_apply,
    ungradedStasheffMul_succ_apply, Fin.contractNth_castSucc_const, ← sum_add_distrib]
  refine sum_eq_zero fun N _ => sum_eq_zero fun l _ => ?_
  rw [← LinearMap.add_apply, ← MultilinearMap.map_update_add, hβ,
    (Mm.act i N b).map_coord_zero l (Function.update_self _ _ _), LinearMap.zero_apply]

variable (β) in
/-- **The twisted operations satisfy the `A∞` relations of a left module.** Let `β` be a
Maurer–Cartan element, `d β + β * β = 0`, and suppose that for each number `i` of left inputs the
operations `m_{i,1,n}` vanish for all large `n` on every tuple of elements of a set `U` containing
`β` and `d β`. Then the twisted operations `m^β` satisfy the relations of a left `A∞` module over
`B`: the composites `m^β_{p+1}(b₁, …, b_p, m^β_{i-p+1}(b_{p+1}, …, bᵢ, m))`, the differential
terms and the product terms in the left inputs sum to zero. -/
theorem twistedLeftAct_stasheff (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0)
    (i : ℕ) (b : Fin i → B) (m : M) :
    ∑ p : Fin (i + 1), Mm.twistedLeftAct β p (fun l => b ⟨l, by omega⟩)
        (Mm.twistedLeftAct β (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff (Mm.twistedLeftAct β) dB i b m +
      ungradedStasheffMul (Mm.twistedLeftAct β) i b m = 0 := by
  choose K hK using hU
  -- One bound `K'` serves for all numbers of left inputs up to `i`.
  set K' := (range (i + 1)).sup K
  have hv (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K' ≤ n) :=
    hK p n ((le_sup (mem_range.mpr (Nat.lt_succ_of_le hp))).trans hn)
  have hc (p : ℕ) (hp : p ≤ i) (n : ℕ) (hn : K' ≤ n) (b' : Fin p → B) :
      Mm.act p n b' (fun _ => β) = 0 :=
    hv p hp n hn b' _ fun _ => hβU
  -- The relations with at most `2 K'` right inputs `β`, summed.
  have h := sum_eq_zero (s := range (2 * K' + 1)) fun N _ => Mm.stasheff i N b (fun _ => β) m
  simp only [sum_add_distrib] at h
  rw [Mm.sum_stasheffComp_const hc, Mm.sum_stasheffDiff_left_const (by omega) (hc i le_rfl),
    Mm.sum_stasheffMul_left_const (by omega) hc, add_assoc, ← sum_add_distrib,
    Mm.sum_stasheff_right_const hβ b (fun l => hv i le_rfl _ (by omega) b _ fun t => by
      rcases eq_or_ne t l with rfl | ht
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne ht]), add_zero] at h
  exact h

variable (β) in
/-- **The bimodule twisted by a Maurer–Cartan element, as a module over the opposite algebra.**
Let `β` be a Maurer–Cartan element, `d β + β * β = 0`, and suppose that for each number `i` of
left inputs the operations `m_{i,1,n}` vanish for all large `n` on every tuple of elements of a set
`U` containing `β` and `d β`. Then the twisted operations `m^β`, which are the operations of a left
`A∞` module over `B` (`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff`), make `M` an
`A∞` right module over `Bᵐᵒᵖ`: `m_{n+1}(m, c₁, …, cₙ) = m^β_{n+1}(unop cₙ, …, unop c₁, m)`, over
the differential `op ∘ d ∘ unop` of `Bᵐᵒᵖ`. -/
noncomputable def twistedLeftModule (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0) :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) M :=
  UngradedAInfinityRightModule.ofLeft (Mm.twistedLeftAct β)
    (Mm.twistedLeftAct_stasheff β hβ hβU hdβU hU)

/-- The operation `m_{n+1}(·, c₁, …, cₙ)` of the twisted module over `Bᵐᵒᵖ` is the twisted
operation `m^β_{n+1}(unop cₙ, …, unop c₁, ·)`. -/
@[simp]
theorem twistedLeftModule_act (hβ : dA β + β * β = 0) {U : Set A} (hβU : β ∈ U)
    (hdβU : dA β ∈ U)
    (hU : ∀ i, ∃ K, ∀ n, K ≤ n → ∀ (b : Fin i → B) (u : Fin n → A), (∀ l, u l ∈ U) →
      Mm.act i n b u = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (Mm.twistedLeftModule β hβ hβU hdβU hU).act n c =
      Mm.twistedLeftAct β n fun l => unop (c (Fin.rev l)) :=
  (rfl)

end Twisted

end UngradedAInfinityBimodule

end TauCeti
