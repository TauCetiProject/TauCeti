/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.BigOperators.GroupWithZero.List

/-!
# Entries of products of matrices as sums over paths

Over a commutative semiring, the entries of a product `F₀ * ⋯ * Fₙ₋₁` of square matrices indexed
by `X` are sums over the paths `x₀ → x₁ → ⋯ → xₙ` of indices of the products
`F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ` of entries along the path. This file states it for a row vector `φ`
multiplied by the ordered product `(List.ofFn F).prod`. It is the form in which operations
evaluated along the paths of generators of a type `D` structure, as in
`TauCeti.UngradedAInfinityRightModule.matrixAct`, become matrix products.

A product of matrices with a single nonzero entry sees only one path. Over a semiring, not
necessarily commutative, it vanishes unless the column of each factor is the row of the next one,
and along a path `p₀ → ⋯ → p_d` with `d > 0` it is the matrix whose single entry, at `(p₀, p_d)`,
is the product of the given entries. If only the points `p_{2k}` and `p_{2k+1}` of the path may
coincide, as for the staircase `0, 0, 1, 1, 2, 2, …`, then the product of the same matrices in any
other order vanishes.

## Main results

* `Matrix.vecMul_prod_ofFn_apply_eq_sum`: the `z`-entry of `φ ᵥ* (F₀ * ⋯ * Fₙ₋₁)` is the sum, over
  the paths `x₀ → ⋯ → xₙ = z`, of `φ x₀ * F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ`.
* `Matrix.prod_ofFn_single_path`: a nonempty product of single-entry matrices along a path has a
  single entry, the product of the given entries.
* `Matrix.prod_ofFn_single_path_apply`: the `(p₀, p_d)` entry of a product of single-entry
  matrices along the path `p₀ → ⋯ → p_d`, which may be empty.
* `Matrix.col_eq_row_of_prod_ofFn_single_ne_zero`: consecutive factors of a nonzero product of
  single-entry matrices have matching column and row.
* `Matrix.prod_ofFn_single_perm_ne_zero_iff`: along a staircase, only the increasing order of the
  factors can give a nonzero product.
-/

public section

open scoped Matrix

namespace Matrix

section Path

variable {R X : Type*} [CommSemiring R] [Fintype X] [DecidableEq X]

/-- **A row vector times a product of matrices as a sum over paths.** The `z`-entry of
`φ ᵥ* (F₀ * ⋯ * Fₙ₋₁)` is the sum, over the paths `x₀ → ⋯ → xₙ = z` of indices, of
`φ x₀ * F₀ x₀ x₁ * ⋯ * Fₙ₋₁ xₙ₋₁ xₙ`. -/
theorem vecMul_prod_ofFn_apply_eq_sum {n : ℕ} (F : Fin n → Matrix X X R) (φ : X → R) (z : X) :
    (φ ᵥ* (List.ofFn F).prod) z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then φ (x 0) * ∏ l : Fin n, F l (x l.castSucc) (x l.succ) else 0 := by
  induction n generalizing z with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    simp
  | succ n ih =>
    -- Split off the last index `z` of a path, and sum its penultimate index against `F (last n)`.
    conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ X).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy]) (by simp), List.ofFn_succ',
      List.prod_concat, ← vecMul_vecMul, vecMul, dotProduct]
    simp only [ih, Finset.sum_mul, ite_mul, zero_mul, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.prod_univ_castSucc,
      Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [← Fin.castSucc_zero (n := n + 1), Fin.snoc_castSucc, mul_assoc]

end Path

section Single

variable {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] {d : ℕ}

/-- **A product of single-entry matrices along a path.** For a path `p` with at least one step, the
product of the matrices with single entry `c i` at `(p i, p (i + 1))` is the matrix whose single
entry, at the end points of the path, is the product of the `c i`. -/
theorem prod_ofFn_single_path (p : Fin (d + 2) → n) (c : Fin (d + 1) → A) :
    (List.ofFn fun i ↦ single (p i.castSucc) (p i.succ) (c i)).prod =
      single (p 0) (p (Fin.last (d + 1))) (List.ofFn c).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := c), List.prod_cons]
    simpa using congrArg (single (p 0) (p 1) (c 0) * ·) (ih (fun i ↦ p i.succ) fun i ↦ c i.succ)

/-- The `(p₀, p_d)` entry of the product of the matrices with single entry `c i` at
`(p i, p (i + 1))` is the product of the `c i`. For `d = 0` the matrix product is the identity
matrix, and both sides are `1`. -/
theorem prod_ofFn_single_path_apply (p : Fin (d + 1) → n) (c : Fin d → A) :
    (List.ofFn fun i ↦ single (p i.castSucc) (p i.succ) (c i)).prod (p 0) (p (Fin.last d)) =
      (List.ofFn c).prod := by
  cases d with
  | zero => simp
  | succ d => rw [prod_ofFn_single_path, single_apply_same]

/-- If a product of single-entry matrices is nonzero, then the column of the entry of each factor
is the row of the entry of the next factor. -/
theorem col_eq_row_of_prod_ofFn_single_ne_zero {r s : Fin d → n} {c : Fin d → A}
    (h : (List.ofFn fun i ↦ single (r i) (s i) (c i)).prod ≠ 0) {i : ℕ} (hi : i + 1 < d) :
    s ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ :=
  of_not_not fun hne ↦ List.isChain_ofFn.1 (List.isChain_mul_ne_zero_of_prod_ne_zero h) i hi
    (single_mul_single_of_ne _ _ _ _ hne _)

/-- The staircase units `u_k = e_{⌊k/2⌋,⌊(k+1)/2⌋}` compose in one order only: if the column of
`u_{σ i}` is the row of `u_{σ (i+1)}` for every `i`, then `σ` is the identity. -/
private theorem perm_eq_one_of_forall_succ_div_two_eq (σ : Equiv.Perm (Fin d))
    (h : ∀ (i : ℕ) (hi : i + 1 < d),
      ((σ ⟨i, by omega⟩ : ℕ) + 1) / 2 = (σ ⟨i + 1, hi⟩ : ℕ) / 2) : σ = 1 := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    refine DFunLike.coe_injective (StrictMono.eq_id (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_))
    have hne : (σ i.castSucc : ℕ) ≠ σ i.succ :=
      Fin.val_injective.ne (σ.injective.ne i.castSucc_lt_succ.ne)
    have hdiv : ((σ i.castSucc : ℕ) + 1) / 2 = (σ i.succ : ℕ) / 2 := h i (by omega)
    rw [Fin.lt_def]
    omega

/-- **Staircase matrices have a nonzero product in one order only.** Let `p` be a path of indices
in which only the points at `2k` and `2k + 1` may coincide, for instance `0, 0, 1, 1, 2, 2, …`. The
product, in the order given by a permutation `σ`, of the matrices with single entry `c i` at
`(p i, p (i + 1))` is nonzero if and only if `σ` is the identity and the product of the `c i` is
nonzero. -/
theorem prod_ofFn_single_perm_ne_zero_iff {p : Fin (d + 1) → n}
    (hp : ∀ k l, p k = p l → (k : ℕ) / 2 = l / 2) (c : Fin d → A) (σ : Equiv.Perm (Fin d)) :
    (List.ofFn fun i ↦ single (p (σ i).castSucc) (p (σ i).succ) (c (σ i))).prod ≠ 0 ↔
      σ = 1 ∧ (List.ofFn c).prod ≠ 0 := by
  constructor
  · intro h
    obtain rfl := perm_eq_one_of_forall_succ_div_two_eq σ fun i hi ↦
      hp _ _ (col_eq_row_of_prod_ofFn_single_ne_zero h hi)
    refine ⟨rfl, fun hc ↦ h ?_⟩
    cases d with
    | zero =>
      have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hc.symm)
      exact Subsingleton.elim _ _
    | succ d => exact (prod_ofFn_single_path p c).trans (by rw [hc, single_zero])
  · rintro ⟨rfl, hc⟩ h
    exact hc ((prod_ofFn_single_path_apply p c).symm.trans (congrFun₂ h _ _))

end Single

end Matrix
