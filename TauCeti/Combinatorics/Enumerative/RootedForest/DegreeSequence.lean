/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Enumerative.RootedForest.Polynomial
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Rooted forests with given numbers of children

Let `V` be a vertex type with `n` elements. A rooted forest `p : V → Option V` has the sequence of
numbers of children `numChildren p : V → ℕ`, its ordered degree sequence. The forest polynomial
`∑_p ∏ v, x v ^ numChildren p v` is the generating polynomial of these sequences, so the number of
rooted forests with a prescribed sequence `δ` is a coefficient of it, which the multinomial theorem
evaluates:

* for a root set `R ≠ V` with `∑ v, δ v + #R = n`, the number `N` of rooted forests with root set
  `R` and numbers of children `δ` satisfies `N * ∏ v, (δ v)! = (∑ v ∈ R, δ v) * (n - #R - 1)!`;
* for `k ≥ 1` roots with `∑ v, δ v + k = n`, the rooted forests with `k` roots and numbers of
  children `δ` number `(n - 1).choose (k - 1)` times the multinomial coefficient of `δ`;
* for `k ≥ 1` and a multiset `m` of `n` numbers with `m.sum + k = n`, the number `N` of rooted
  forests whose multiset of numbers of children (their type) is `m` satisfies
  `N * ∏_{i ∈ m} i! * ∏_i (multiplicity of i in m)! = (n - 1).choose (k - 1) * (n - k)! * n!`.

For any parent function, the numbers of children and the number of roots sum to `n`. Thus the
first two counts vanish unless the stated sum condition holds. In the third count, the type
determines the number of roots via `m.sum + k = n`.

## Main results

* `TauCeti.card_rootSet_numChildren_eq_mul`: rooted forests with given root set and numbers of
  children.
* `TauCeti.card_numChildren_eq`: rooted forests with given number of roots and numbers of children,
  the ordered degree sequences.
* `TauCeti.card_numChildren_multiset_eq_mul`: rooted forests of a given type.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  Theorem 5.3.4, equations (5.46) and (5.47), and Corollary 5.3.5, pp. 29–30.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  https://github.com/AxiomMath/EnumerativeCombinatorics, file
  `EnumerativeCombinatorics/Tree/DegreeSequence.lean`, for the same statements; the proofs here
  extract coefficients from the forest polynomial of
  `TauCeti.Combinatorics.Enumerative.RootedForest.Polynomial`.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Rooted forests with given roots and numbers of children.** If `R ≠ V` and
`∑ v, δ v + #R = n`, the number `N` of rooted forests on `n` vertices with root set `R` and `δ v`
children at every vertex `v` satisfies `N * ∏ v, (δ v)! = (∑ v ∈ R, δ v) * (n - #R - 1)!`. -/
theorem card_rootSet_numChildren_eq_mul {R : Finset V} (hR : R ≠ univ) (δ : V → ℕ)
    (hδ : ∑ v, δ v + #R = Fintype.card V) :
    #{p : V → Option V | IsRootedForest p ∧ rootSet p = R ∧ numChildren p = δ} *
        ∏ v, (δ v).factorial =
      (∑ v ∈ R, δ v) * (Fintype.card V - #R - 1).factorial := by
  have hlt := (Finset.card_lt_iff_ne_univ R).mpr hR
  have h := congrArg (fun q : MvPolynomial V ℕ ↦ q.coeff (Finsupp.equivFunOnFinite.symm δ))
    (sum_prod_pow_numChildren_of_rootSet_eq (X : V → MvPolynomial V ℕ) hR)
  rw [coeff_sum_prod_X_pow_eq_card_filter _ numChildren, filter_filter, sum_mul, coeff_sum] at h
  simp only [Finsupp.coe_equivFunOnFinite_symm, and_assoc, Nat.cast_id] at h
  rw [h, sum_mul, sum_mul]
  refine sum_congr rfl fun v _ ↦ ?_
  have key := coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial (R := ℕ)
    (Finsupp.equivFunOnFinite.symm δ) (Finsupp.single v 1)
    (m := Fintype.card V - #R - 1)
    (by simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_apply, Fintype.sum_ite_eq']
        omega)
  -- The single-coordinate monomial is X v.
  rw [prod_univ_X_pow_eq_monomial, Finsupp.equivFunOnFinite_symm_coe,
    ← X_pow_eq_monomial, pow_one] at key
  rw [mul_comm (X v : MvPolynomial V ℕ), mul_comm (δ v)]
  simpa only [Nat.cast_id, Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_apply, apply_ite,
    Nat.descFactorial_one, Nat.descFactorial_zero, Fintype.prod_ite_eq'] using key

/-- **Ordered degree sequences.** If `k ≥ 1` and `∑ v, δ v + k = n`, the rooted forests on `n`
vertices with `k` roots and `δ v` children at every vertex `v` number `(n - 1).choose (k - 1)`
times the multinomial coefficient `(n - k)! / ∏ v, (δ v)!`. -/
theorem card_numChildren_eq {k : ℕ} (hk : 1 ≤ k) (δ : V → ℕ)
    (hδ : ∑ v, δ v + k = Fintype.card V) :
    #{p : V → Option V | IsRootedForest p ∧ #(rootSet p) = k ∧ numChildren p = δ} =
      (Fintype.card V - 1).choose (k - 1) * Nat.multinomial univ δ := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h := congrArg (fun q : MvPolynomial V ℕ ↦ q.coeff (Finsupp.equivFunOnFinite.symm δ))
    (sum_prod_pow_numChildren_of_card_rootSet_eq (X : V → MvPolynomial V ℕ) (by omega : k ≠ 0))
  rw [coeff_sum_prod_X_pow_eq_card_filter _ numChildren, filter_filter, ← map_natCast C,
    coeff_C_mul, coeff_sum_X_pow_eq_ite] at h
  simpa [and_assoc, show ∑ v, δ v = Fintype.card V - k by omega] using h

/-- **Types of rooted forests.** If `k ≥ 1` and `m` is a multiset of `n` natural numbers with
`m.sum + k = n`, the number `N` of rooted forests on `n` vertices whose multiset of numbers of
children is `m` satisfies `N * ∏_{i ∈ m} i! * ∏_i (multiplicity of i in m)! =
(n - 1).choose (k - 1) * (n - k)! * n!`. -/
theorem card_numChildren_multiset_eq_mul {k : ℕ} (hk : 1 ≤ k) (m : Multiset ℕ)
    (hcard : Multiset.card m = Fintype.card V) (hsum : m.sum + k = Fintype.card V) :
    #{p : V → Option V | IsRootedForest p ∧ univ.val.map (numChildren p) = m} *
        ((m.map Nat.factorial).prod * ∏ i ∈ m.toFinset, (m.count i).factorial) =
      (Fintype.card V - 1).choose (k - 1) * (Fintype.card V - k).factorial *
        (Fintype.card V).factorial := by
  -- The rooted forests of type `m`, and the functions `δ` with multiset of values `m`.
  let F : Finset (V → Option V) := {p | IsRootedForest p ∧ univ.val.map (numChildren p) = m}
  have hfin : {δ : V → ℕ | univ.val.map δ = m}.Finite := by
    rw [← Set.finite_coe_iff, Set.coe_ofPred]
    exact Multiset.finite_subtype_map_univ_eq m
  let D := hfin.toFinset
  have hmemD {δ : V → ℕ} : δ ∈ D ↔ univ.val.map δ = m := by simp [D]
  have hD : #D * ∏ i ∈ m.toFinset, (m.count i).factorial = (Fintype.card V).factorial := by
    rw [← Nat.card_eq_card_finite_toFinset hfin, Set.coe_ofPred]
    exact Nat.card_subtype_map_univ_eq_mul_prod_factorial hcard
  -- Each function `δ` of type `m` is the sequence of numbers of children of
  -- `(n - 1).choose (k - 1) * (n - k)! / ∏_{i ∈ m} i!` rooted forests.
  have hfiber : ∀ δ ∈ D, #(F.filter fun p ↦ numChildren p = δ) * (m.map Nat.factorial).prod =
      (Fintype.card V - 1).choose (k - 1) * (Fintype.card V - k).factorial := by
    intro δ hδ
    have hδm := hmemD.1 hδ
    have hδsum : ∑ v, δ v = m.sum := by rw [sum_eq_multiset_sum, hδm]
    have hprod : ∏ v, (δ v).factorial = (m.map Nat.factorial).prod := by
      rw [prod_eq_multiset_prod, ← hδm, Multiset.map_map, Function.comp_def]
    have hset : (F.filter fun p ↦ numChildren p = δ) =
        ({p | IsRootedForest p ∧ #(rootSet p) = k ∧ numChildren p = δ} : Finset _) := by
      ext p
      simp only [F, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hp, -⟩, rfl⟩
        have := sum_numChildren_add_card_rootSet p
        exact ⟨hp, by omega, rfl⟩
      · rintro ⟨hp, -, rfl⟩
        exact ⟨⟨hp, hδm⟩, rfl⟩
    rw [hset, card_numChildren_eq hk δ (by omega), ← hprod, mul_assoc,
      mul_comm (Nat.multinomial _ _), Nat.multinomial_spec, hδsum,
      show m.sum = Fintype.card V - k by omega]
  have hmaps : ∀ p ∈ F, numChildren p ∈ D := fun p hp ↦ hmemD.2 (mem_filter.1 hp).2.2
  rw [card_eq_sum_card_fiberwise hmaps, ← mul_assoc, sum_mul, sum_congr rfl hfiber, sum_const,
    smul_eq_mul, mul_right_comm, hD]
  ring

end TauCeti
