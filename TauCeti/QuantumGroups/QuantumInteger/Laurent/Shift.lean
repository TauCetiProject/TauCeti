/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic
import TauCeti.Algebra.LinearRecurrence.NatShift

/-!
# Independence of Gaussian binomials as functions of the upper argument

This file shows that the Gaussian binomials `[n choose k]_v`, as functions of large `n`, stay
independent after any specialization `v ↦ q`, including roots of unity.

## Main results

* `TauCeti.eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero`: for elements `uₖ` of a
  commutative `ℤ[v, v⁻¹]`-algebra that are not zero divisors, a linear relation between the
  functions `n ↦ uₖⁿ [n choose k]_v`, `k < M`, that holds for all large `n` is trivial.
* `TauCeti.eq_zero_of_sum_algebraMap_laurentQuantumBinomial_smul_eq_zero`: the same for relations
  with coefficients in a module in which no `uₖ` kills a nonzero element.
* `TauCeti.eq_zero_of_algebraMap_laurentQuantumBinomial_smul_eq_zero`: the case of one term, that
  `y = 0` if `[n choose a]_v • y = 0` for all large `n`.
* `TauCeti.span_laurentQuantumBinomial_row_eq_top`: for units `uₖ`, the rows
  `(uₖⁿ [n choose k]_v)`, `k < M`, for large `n` span `R^M`.
* `TauCeti.exists_finsupp_sum_laurentQuantumBinomial_smul_eq`: for units `uₖ`, the values
  `∑ₙ uₖⁿ [n choose k]_v • lₙ`, `k < M`, of a family `l` with finite support in `n ≥ n₀` can be
  prescribed in every module.
* `TauCeti.exists_algebraMap_laurentQuantumBinomial_ne_zero`: in a nontrivial `ℤ[v, v⁻¹]`-algebra,
  `[n choose a]` is nonzero for arbitrarily large `n`.

The proof uses the shift `E` of sequences. By Pascal's rule, a product of factors `E - a` kills
`n ↦ uₖⁿ [n choose k]_v`, where each `a` is `uₖ` times a power of `v`, so
it kills no nonzero element of the module that contains the coefficients. A sequence that such a
product kills is determined by its values at large `n`, so the relation holds for all `n`, and
`n = 0, 1, …, M - 1` give that the coefficients are zero.
-/

public section

namespace TauCeti

open Finset LaurentPolynomial
open Polynomial (X aeval)
open scoped Polynomial nonZeroDivisors

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

section Module

variable {Q : Type*} [AddCommGroup Q] [Module R Q]

variable (Q) in
/-- If `u` kills no nonzero element of the `R`-module `Q`, then the sequences
`n ↦ uⁿ [n choose k] • x` in `Q` are killed by a polynomial in the shift whose constant coefficient
kills no nonzero element of `Q`. -/
private theorem exists_aeval_funLeft_succ_eq_zero (k : ℕ) {u : R} (hu : IsSMulRegular Q u) :
    ∃ p : R[X], IsSMulRegular Q (p.coeff 0) ∧ ∀ x : Q, aeval (LinearMap.funLeft R Q Nat.succ) p
      (fun n => (u ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • x) = 0 := by
  let w (j : ℤ) : R := algebraMap ℤ[T;T⁻¹] R (T j)
  have hw (j : ℤ) : IsSMulRegular Q (w j) :=
    ((isUnit_T j).map (algebraMap ℤ[T;T⁻¹] R)).isSMulRegular Q
  have hX {a : R} (ha : IsSMulRegular Q a) : IsSMulRegular Q ((X - Polynomial.C a).coeff 0) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      ← neg_one_mul]
    exact (isUnit_one.neg.isSMulRegular Q).mul ha
  induction k generalizing u with
  | zero =>
    refine ⟨X - Polynomial.C u, hX hu, fun x => funext fun n => ?_⟩
    rw [aeval_funLeft_succ_X_sub_C_apply]
    simp only [laurentQuantumBinomial_zero_right, map_one, mul_one, Pi.zero_apply, smul_smul]
    rw [pow_succ', sub_self]
  | succ k ih =>
    obtain ⟨p, hp, h⟩ := ih (hu.mul (hw (-1)))
    refine ⟨p * (X - Polynomial.C (u * w (k + 1))), ?_, fun x => ?_⟩
    · rw [Polynomial.mul_coeff_zero]
      exact hp.mul (hX (hu.mul (hw _)))
    -- Pascal's rule: the last factor lowers `k` and replaces `u` by `u v⁻¹`.
    have hE : aeval (LinearMap.funLeft R Q Nat.succ)
        (X - Polynomial.C (u * w (k + 1)))
        (fun n => (u ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n (k + 1))) • x) =
        (u * w k) • fun n => ((u * w (-1)) ^ n *
          algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • x := by
      funext n
      have ht : (T (-((n : ℤ) - k)) : ℤ[T;T⁻¹]) = T k * T (-1) ^ n := by
        rw [T_pow, ← T_add]
        congr 1
        ring
      rw [aeval_funLeft_succ_X_sub_C_apply, laurentQuantumBinomial_succ_succ', Pi.smul_apply,
        smul_smul, smul_smul, ← sub_smul]
      congr 1
      simp only [ht, map_add, map_mul, map_pow, w]
      ring
    rw [map_mul, mul_apply_eq_comp, hE, map_smul, h, smul_zero]

/-- The functions `n ↦ uₖⁿ [n choose k]`, for elements `uₖ` of a commutative `ℤ[v, v⁻¹]`-algebra
`R`, are independent for large `n`, also with coefficients `φₖ` in an `R`-module `Q` in which no
`uₖ` kills a nonzero element: if `∑ₖ uₖⁿ [n choose k] • φₖ = 0`, the sum over `k < M`, for all large
`n`, then every `φₖ` is `0`. For instance the `uₖ` may be units. The condition is needed: if
`uₖ • x = 0`, then `uₖⁿ [n choose k] • x = 0` for all `n ≥ 1`. -/
theorem eq_zero_of_sum_algebraMap_laurentQuantumBinomial_smul_eq_zero {M n₀ : ℕ} {φ : ℕ → Q}
    {u : ℕ → R} (hu : ∀ k < M, IsSMulRegular Q (u k)) (h : ∀ n, n₀ ≤ n → ∑ k ∈ range M,
      (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • φ k = 0)
    {k : ℕ} (hk : k < M) : φ k = 0 := by
  let b (k n : ℕ) : Q := (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • φ k
  choose! p hp hpb using fun k hk => exists_aeval_funLeft_succ_eq_zero Q k (hu k hk)
  -- The product of the operators for `k < M` kills the relation, which therefore holds for all `n`.
  have hall : ∑ k ∈ range M, b k = 0 := by
    refine eq_zero_of_aeval_funLeft_succ_eq_zero (R := R) (p := ∏ k ∈ range M, p k) (n₀ := n₀) ?_
      (fun n hn => by simpa [b] using h n hn) ?_
    · have hprod : IsSMulRegular Q (∏ k ∈ range M, (p k).coeff 0) :=
        prod_induction _ _ (fun _ _ => .mul) (.one Q) fun k hk => hp k (mem_range.1 hk)
      intro x hx
      rw [Polynomial.coeff_zero_prod] at hx
      exact hprod.right_eq_zero_of_smul hx
    rw [map_sum]
    refine sum_eq_zero fun k hk => ?_
    rw [← prod_erase_mul _ _ hk, map_mul, mul_apply_eq_comp,
      show aeval (LinearMap.funLeft R Q Nat.succ) (p k) (b k) = 0 from
        hpb k (mem_range.1 hk) (φ k), map_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk0 : ∑ j ∈ range M, b j k = 0 := by simpa using congrFun hall k
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun j _ hj => ?_] at hk0
    · simp only [b, laurentQuantumBinomial_self, map_one, mul_one] at hk0
      exact ((hu k hk).pow k).right_eq_zero_of_smul hk0
    · rcases lt_or_gt_of_ne hj with hj | hj
      · simp only [b, ih j hj (hj.trans hk), smul_zero]
      · simp [b, laurentQuantumBinomial_eq_zero_of_lt hj]

end Module

/-- The functions `n ↦ uₖⁿ [n choose k]`, for elements `uₖ` of a commutative `ℤ[v, v⁻¹]`-algebra
that are not zero divisors, are independent for large `n`: a linear relation between those with
`k < M` that holds for all large `n` is trivial. For instance the `uₖ` may be `1`, or units. The
condition is needed: if `a uₖ = 0`, then `a uₖⁿ [n choose k] = 0` for all `n ≥ 1`. -/
theorem eq_zero_of_sum_mul_algebraMap_laurentQuantumBinomial_eq_zero {M n₀ : ℕ} {φ u : ℕ → R}
    (hu : ∀ k < M, u k ∈ R⁰) (h : ∀ n, n₀ ≤ n → ∑ k ∈ range M, φ k * (u k ^ n *
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) = 0)
    {k : ℕ} (hk : k < M) : φ k = 0 :=
  eq_zero_of_sum_algebraMap_laurentQuantumBinomial_smul_eq_zero
    (fun k hk => (isRegular_iff_mem_nonZeroDivisors.2 (hu k hk)).left.isSMulRegular)
    (fun n hn => by simpa only [smul_eq_mul, mul_comm (φ _)] using h n hn) hk

/-- For units `uₖ` of `R`, the rows `(uₖⁿ [n choose k])ₖ`, `k < M`, with `n ≥ n₀` span `R^M`. This
is dual to the independence of the functions `n ↦ uₖⁿ [n choose k]`. For elements that are not units
it can fail: if all `uₖ` lie in a proper ideal, so do the entries of the rows with `n ≥ 1`. -/
theorem span_laurentQuantumBinomial_row_eq_top {M : ℕ} (n₀ : ℕ) {u : ℕ → R}
    (hu : ∀ k < M, IsUnit (u k)) :
    Submodule.span R ((fun (n : ℕ) (k : Fin M) =>
      u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) '' Set.Ici n₀) = ⊤ := by
  set P := Submodule.span R ((fun (n : ℕ) (k : Fin M) =>
      u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) '' Set.Ici n₀)
  -- The images `φₖ` of the unit vectors in the quotient by the span satisfy the relations.
  let φ (k : ℕ) : (Fin M → R) ⧸ P :=
    if hk : k < M then P.mkQ (Pi.single ⟨k, hk⟩ 1) else 0
  have hφ (n : ℕ) (hn : n₀ ≤ n) : ∑ k ∈ range M,
      (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • φ k = 0 := by
    have hmem : (fun k : Fin M => u k ^ n *
        algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) ∈ P :=
      Submodule.subset_span ⟨n, hn, rfl⟩
    rw [← (Submodule.Quotient.mk_eq_zero P).2 hmem, ← P.mkQ_apply,
      pi_eq_sum_univ' (fun k : Fin M => u k ^ n *
        algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)), map_sum, ← Fin.sum_univ_eq_sum_range
        (fun k => (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • φ k)]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul]
    simp only [φ, k.isLt, dite_eq_left]
  rw [eq_top_iff, ← (LinearMap.iSup_range_single R fun _ : Fin M => R), iSup_le_iff]
  rintro k _ ⟨a, rfl⟩
  have h0 := eq_zero_of_sum_algebraMap_laurentQuantumBinomial_smul_eq_zero
    (fun k hk => (hu k hk).isSMulRegular _) hφ k.isLt
  simp only [φ, k.isLt, dite_eq_left, P.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have h1 := P.smul_mem a h0
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h1

/-- **Interpolation.** For units `uₖ` of `R` and elements `aₖ` of an `R`-module, `k < M`, there is a
family `l` with finite support in `n ≥ n₀` such that `∑ₙ uₖⁿ [n choose k] • lₙ = aₖ` for all
`k < M`. For elements that are not units it can fail: if `u₀ = 0` and `n₀ ≥ 1`, the sum for `k = 0`
is `0`. -/
theorem exists_finsupp_sum_laurentQuantumBinomial_smul_eq {Q : Type*} [AddCommGroup Q] [Module R Q]
    {M : ℕ} (n₀ : ℕ) {u : ℕ → R} (hu : ∀ k < M, IsUnit (u k)) (a : ℕ → Q) :
    ∃ l : ℕ →₀ Q, (∀ n < n₀, l n = 0) ∧ ∀ k < M, (l.sum fun n y =>
      (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • y) = a k := by
  -- Combine the solutions `c j` for the unit vectors, which exist since the rows span `R^M`.
  have hsingle (j : Fin M) : ∃ c : ℕ →₀ R, (∀ n < n₀, c n = 0) ∧ ∀ k : Fin M,
      (c.sum fun n r => u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k) * r) =
        if k = j then 1 else 0 := by
    obtain ⟨c, hc, hcv⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1
      ((span_laurentQuantumBinomial_row_eq_top n₀ hu).symm ▸ Submodule.mem_top :
        (Pi.single j 1 : Fin M → R) ∈ _)
    refine ⟨c, fun n hn => (Finsupp.mem_supported' R c).1 hc n (by simpa using hn), fun k => ?_⟩
    rw [← Pi.single_apply, ← hcv, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Finset.sum_apply]
    exact sum_congr rfl fun n _ => mul_comm _ _
  choose c hcm hc using hsingle
  refine ⟨∑ j, (c j).mapRange (· • a j) (zero_smul R _), fun n hn => ?_, fun k hk => ?_⟩
  · rw [_root_.sum_apply]
    exact sum_eq_zero fun j _ => by rw [Finsupp.mapRange_apply, hcm j n hn, zero_smul]
  · have h (j : Fin M) : (((c j).mapRange (· • a j) (zero_smul R _)).sum fun n y =>
        (u k ^ n * algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomial n k)) • y) =
          if (⟨k, hk⟩ : Fin M) = j then a j else 0 := by
      rw [Finsupp.sum_mapRange_index fun _ => smul_zero _]
      simp only [smul_smul]
      rw [Finsupp.sum, ← sum_smul]
      exact (congrArg (· • a j) (hc j ⟨k, hk⟩)).trans (by rw [ite_smul, one_smul, zero_smul])
    rw [← Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _,
      sum_congr rfl fun j _ => h j, sum_ite_eq, ite_eq_left (mem_univ _)]

section OneTerm

variable {S : Type*} [Ring S] [Algebra ℤ[T;T⁻¹] S]

/-- If `[n choose a] • y = 0` for all large `n`, then `y = 0`, for an element `y` of a module over a
`ℤ[v, v⁻¹]`-algebra, which need not be commutative. -/
theorem eq_zero_of_algebraMap_laurentQuantumBinomial_smul_eq_zero {Q : Type*} [AddCommGroup Q]
    [Module S Q] (a : ℕ) {n₀ : ℕ} {y : Q}
    (h : ∀ n, n₀ ≤ n → algebraMap ℤ[T;T⁻¹] S (laurentQuantumBinomial n a) • y = 0) : y = 0 := by
  let _ : Module ℤ[T;T⁻¹] Q := Module.compHom Q (algebraMap ℤ[T;T⁻¹] S)
  have h' (n : ℕ) (hn : n₀ ≤ n) : laurentQuantumBinomial n a • y = 0 := h n hn
  simpa using eq_zero_of_sum_algebraMap_laurentQuantumBinomial_smul_eq_zero (R := ℤ[T;T⁻¹])
    (M := a + 1) (n₀ := n₀) (φ := fun k => if k = a then y else 0) (u := 1) (fun _ _ => .one Q)
    (fun n hn => by simp [h' n hn]) (Nat.lt_succ_self a)

/-- In a nontrivial `ℤ[v, v⁻¹]`-algebra, for instance at a root of unity, `[n choose a]` is nonzero
for arbitrarily large `n`. -/
theorem exists_algebraMap_laurentQuantumBinomial_ne_zero [Nontrivial S] (a n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ algebraMap ℤ[T;T⁻¹] S (laurentQuantumBinomial n a) ≠ 0 := by
  by_contra! h
  exact one_ne_zero (eq_zero_of_algebraMap_laurentQuantumBinomial_smul_eq_zero (S := S) a
    (y := (1 : S)) fun n hn => by rw [h n hn, zero_smul])

end OneTerm

end TauCeti
