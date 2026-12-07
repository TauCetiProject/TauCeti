/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import TauCeti.Algebra.BigOperators.Ring.SquareZero
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.NoncommRing

/-!
# Divided powers of quadratic elements in anticommuting generators

Let `ν i` be elements of an `R`-algebra `A` which anticommute, `ν i * ν j + ν j * ν i = 0`, and
square to zero, `ν i * ν i = 0`. Examples are the generators `ExteriorAlgebra.ι R (e i)` of an
exterior algebra and the degree-one classes in the integral cohomology ring of a torus. For
coefficients `a : ι × ι → R` and a finite set `P` of index pairs consider the quadratic element

  `u = ∑_{p ∈ P} a p • (ν p.1 * ν p.2)`,

for instance a two-form `∑_{i < j} a_{ij} ν_i ν_j`. Each product `ν i * ν j` commutes with every
`ν k`, so the summands of `u` commute pairwise and square to zero. By the multinomial theorem for
square-zero elements, `u ^ k = k ! • u^[k]`, where the `k`-th divided power

  `u^[k] = ∑_{t ⊆ P, #t = k} ∏_{p ∈ t} a p • (ν p.1 * ν p.2)`

involves no denominators. A product over `t` vanishes unless the `2 k` endpoints `p.1, p.2` of
the pairs `p ∈ t` are distinct, so `u^[k]` is the sum over the unordered sets of `k` pairwise
disjoint pairs, each contributing the product of its coefficients times its ordered monomial
`ν_{i₁} ν_{j₁} ⋯ ν_{i_k} ν_{j_k}`. Over `ℤ`, in a torsion-free ring, `u^[k]` is therefore the
integral class `u ^ k / k !`, obtained without dividing by `k !`.

Such divided powers of the two-form `u` on the integral cohomology of the Picard torus appear in
the wall-crossing formula for Seiberg–Witten invariants of four-manifolds with `b₂⁺ = 1`.

## Main definitions

* `TauCeti.pairDividedPower hν a P k`: the divided power `u^[k]`.

## Main results

* `TauCeti.commute_mul_of_anticommute`: `ν i * ν j` commutes with `ν k`.
* `TauCeti.smul_mul_mul_self_eq_zero`: each summand `a p • (ν p.1 * ν p.2)` squares to zero.
* `TauCeti.pairDividedPower_insert_succ`: the recursion for `u^[k + 1]` when a pair is added to
  `P`.
* `TauCeti.pairDividedPower_smul`, `TauCeti.pairDividedPower_neg`: `(c • u)^[k] = c ^ k • u^[k]`,
  in particular `(-u)^[k] = (-1) ^ k • u^[k]`.
* `TauCeti.factorial_smul_pairDividedPower`: `k ! • u^[k] = u ^ k`.
* `TauCeti.pairDividedPower_mul`: `u^[m] * u^[n] = (m + n).choose m • u^[m + n]`.
* `TauCeti.succ_nsmul_pairDividedPower_succ`: the recursion `(k + 1) • u^[k + 1] = u * u^[k]`.
* `TauCeti.noncommProd_smul_mul_eq_zero_of_not_nodup`: the product over `t` vanishes when the
  endpoints of the pairs in `t` are not distinct.
* `TauCeti.pairDividedPower_eq_sum_filter_nodup`: `u^[k]` is the sum over the `k`-element sets of
  pairwise disjoint pairs.
* `TauCeti.pairDividedPower_map`: reindexing along an embedding of the index type.
* `TauCeti.mul_pairDividedPower_union_of_mul_eq_zero`: summands killed by `y` do not change
  `y * u^[k]`.
* `TauCeti.pairDividedPower_union_succ_of_forall_mem`: adding pairs with a common endpoint.
* `TauCeti.pairDividedPower_eq_zero_of_card_lt_two_mul`: `u^[k] = 0` when the pairs involve fewer
  than `2 k` generators.
* `TauCeti.mul_prod_ofFn_succAbove_of_anticommute`: moving an anticommuting factor into place in
  a product costs a sign.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
-/

public section

open scoped Function Nat

namespace TauCeti

variable {ι R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {ν : ι → A}

section Anticommute

variable (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
include hν

/-- A product of two anticommuting elements commutes with a third one. -/
theorem commute_mul_of_anticommute (i j k : ι) : Commute (ν i * ν j) (ν k) := by
  have hjk : ν j * ν k = -(ν k * ν j) := eq_neg_of_add_eq_zero_left (hν j k)
  have hik : ν i * ν k = -(ν k * ν i) := eq_neg_of_add_eq_zero_left (hν i k)
  rw [commute_iff_eq]
  calc ν i * ν j * ν k = -(ν i * ν k * ν j) := by simp [mul_assoc, hjk]
    _ = ν k * (ν i * ν j) := by simp [hik, mul_assoc]

/-- The summands `a p • (ν p.1 * ν p.2)` of a quadratic element commute pairwise. -/
theorem pairwise_commute_smul_mul (a : ι × ι → R) :
    Pairwise (Commute on fun p : ι × ι ↦ a p • (ν p.1 * ν p.2)) := fun p q _ ↦
  (((commute_mul_of_anticommute hν p.1 p.2 q.1).mul_right
    (commute_mul_of_anticommute hν p.1 p.2 q.2)).smul_left (a p)).smul_right (a q)

/-- The `k`-th divided power `u^[k]` of `u = ∑_{p ∈ P} a p • (ν p.1 * ν p.2)`: the sum, over the
`k`-element subsets `t` of `P`, of the products of the pairwise commuting summands indexed by
`t`. -/
def pairDividedPower (a : ι × ι → R) (P : Finset (ι × ι)) (k : ℕ) : A :=
  ∑ t ∈ P.powersetCard k,
    t.noncommProd (fun p ↦ a p • (ν p.1 * ν p.2)) ((pairwise_commute_smul_mul hν a).set_pairwise _)

theorem pairDividedPower_def (a : ι × ι → R) (P : Finset (ι × ι)) (k : ℕ) :
    pairDividedPower hν a P k =
      ∑ t ∈ P.powersetCard k, t.noncommProd (fun p ↦ a p • (ν p.1 * ν p.2))
        ((pairwise_commute_smul_mul hν a).set_pairwise _) :=
  (rfl)

/-- The zeroth divided power is `1`. -/
@[simp]
theorem pairDividedPower_zero (a : ι × ι → R) (P : Finset (ι × ι)) :
    pairDividedPower hν a P 0 = 1 := by
  simp [pairDividedPower_def]

/-- The first divided power of `u` is `u` itself. -/
@[simp]
theorem pairDividedPower_one (a : ι × ι → R) (P : Finset (ι × ι)) :
    pairDividedPower hν a P 1 = ∑ p ∈ P, a p • (ν p.1 * ν p.2) := by
  rw [pairDividedPower_def, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- The divided power `u^[k]` vanishes when `k` exceeds the number of pairs in `P`. -/
@[simp]
theorem pairDividedPower_eq_zero_of_card_lt (a : ι × ι → R) {P : Finset (ι × ι)} {k : ℕ}
    (hk : P.card < k) : pairDividedPower hν a P k = 0 := by
  rw [pairDividedPower_def, Finset.powersetCard_eq_empty.2 hk, Finset.sum_empty]

/-- Adding a pair `p ∉ P` to `P` adds `a p • (ν p.1 * ν p.2) * u^[k]` to the divided power
`u^[k + 1]`. -/
theorem pairDividedPower_insert_succ [DecidableEq ι] (a : ι × ι → R) {P : Finset (ι × ι)}
    {p : ι × ι} (hp : p ∉ P) (k : ℕ) :
    pairDividedPower hν a (insert p P) (k + 1) =
      pairDividedPower hν a P (k + 1) + a p • (ν p.1 * ν p.2) * pairDividedPower hν a P k := by
  simp only [pairDividedPower_def]
  exact Finset.sum_noncommProd_powersetCard_succ_insert_of_pairwise_commute hp _
    (pairwise_commute_smul_mul hν a) k

/-- **Reindexing along an embedding.** The divided powers over the image of `P` under `f × f`
are those, over `P`, of the pulled back quadratic element in the generators `ν ∘ f`. -/
theorem pairDividedPower_map {κ : Type*} (f : κ ↪ ι) (a : ι × ι → R) (P : Finset (κ × κ))
    (k : ℕ) :
    pairDividedPower hν a (P.map (f.prodMap f)) k =
      pairDividedPower (ν := fun i ↦ ν (f i)) (fun i j ↦ hν (f i) (f j))
        (fun p ↦ a (f p.1, f p.2)) P k := by
  classical
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pairDividedPower_eq_zero_of_card_lt _ _ (by simp),
        pairDividedPower_eq_zero_of_card_lt _ _ (by simp)]
  | insert p P hp ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.map_insert, pairDividedPower_insert_succ _ _ ((Finset.mem_map' _).not.2 hp),
        pairDividedPower_insert_succ _ _ hp, ih, ih, Function.Embedding.coe_prodMap, Prod.map]

/-- **Multiplication by an element killing some summands.** If `y` annihilates on the left the
summand of every pair of `S`, then `y * u^[k]` is the same over `P ∪ S` as over `P`. -/
theorem mul_pairDividedPower_union_of_mul_eq_zero [DecidableEq ι] {y : A} (a : ι × ι → R)
    (P : Finset (ι × ι)) {S : Finset (ι × ι)} (hS : ∀ p ∈ S, y * (a p • (ν p.1 * ν p.2)) = 0)
    (k : ℕ) :
    y * pairDividedPower hν a (P ∪ S) k = y * pairDividedPower hν a P k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | insert p S _ ih =>
    have ih' := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.union_insert]
    by_cases hpPS : p ∈ P ∪ S
    · rw [Finset.insert_eq_of_mem hpPS, ih']
    · cases k with
      | zero => simp
      | succ k =>
        rw [pairDividedPower_insert_succ _ _ hpPS, mul_add, ← mul_assoc,
          hS p (Finset.mem_insert_self p S), zero_mul, add_zero, ih']

/-- Scaling the coefficients by `c` scales the `k`-th divided power by `c ^ k`. -/
theorem pairDividedPower_smul (c : R) (a : ι × ι → R) (P : Finset (ι × ι)) (k : ℕ) :
    pairDividedPower hν (c • a) P k = c ^ k • pairDividedPower hν a P k := by
  rw [pairDividedPower_def, pairDividedPower_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← (Finset.mem_powersetCard.1 ht).2, Finset.smul_noncommProd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Negating the coefficients multiplies the `k`-th divided power by `(-1) ^ k`. -/
theorem pairDividedPower_neg {S : Type*} [CommRing S] [Algebra S A] (a : ι × ι → S)
    (P : Finset (ι × ι)) (k : ℕ) :
    pairDividedPower hν (-a) P k = (-1 : S) ^ k • pairDividedPower hν a P k := by
  rw [← pairDividedPower_smul, neg_one_smul]

variable (hν₀ : ∀ i, ν i * ν i = 0)
include hν₀

/-- Left multiplication by `ν i` kills `ν j * ν k` when `i` is `j` or `k`. -/
theorem mul_mul_eq_zero_of_anticommute {i j k : ι} (h : i = j ∨ i = k) :
    ν i * (ν j * ν k) = 0 := by
  rcases h with rfl | rfl
  · rw [← mul_assoc, hν₀, zero_mul]
  · rw [← (commute_mul_of_anticommute hν j i i).eq, mul_assoc, hν₀, mul_zero]

/-- The products `ν p.1 * ν p.2` and `ν q.1 * ν q.2` of two pairs with a common endpoint `i`
multiply to zero. -/
theorem mul_mul_mul_eq_zero_of_anticommute {p q : ι × ι} {i : ι} (hp : i = p.1 ∨ i = p.2)
    (hq : i = q.1 ∨ i = q.2) : ν p.1 * ν p.2 * (ν q.1 * ν q.2) = 0 := by
  rcases hp with hp | hp
  · rw [← hp, mul_assoc, ← (commute_mul_of_anticommute hν q.1 q.2 p.2).eq, ← mul_assoc,
      mul_mul_eq_zero_of_anticommute hν hν₀ hq, zero_mul]
  · rw [← hp, mul_assoc, mul_mul_eq_zero_of_anticommute hν hν₀ hq, mul_zero]

/-- **Adding pairs with a common endpoint.** If all pairs of `S` share the endpoint `i`, their
summands multiply pairwise to zero, so for `S` disjoint from `P` the divided power over `P ∪ S`
is `u_P^[k + 1] + (∑_{p ∈ S} a p • (ν p.1 * ν p.2)) * u_P^[k]`. -/
theorem pairDividedPower_union_succ_of_forall_mem [DecidableEq ι] (a : ι × ι → R)
    {P S : Finset (ι × ι)} (hPS : Disjoint P S) {i : ι} (hS : ∀ p ∈ S, i = p.1 ∨ i = p.2)
    (k : ℕ) :
    pairDividedPower hν a (P ∪ S) (k + 1) =
      pairDividedPower hν a P (k + 1) +
        (∑ p ∈ S, a p • (ν p.1 * ν p.2)) * pairDividedPower hν a P k := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpS : ∀ q ∈ S, i = q.1 ∨ i = q.2 := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hpPS : p ∉ P ∪ S := by
      simpa [hp] using Finset.disjoint_right.1 hPS (Finset.mem_insert_self p S)
    rw [Finset.union_insert, pairDividedPower_insert_succ _ _ hpPS,
      ih (Finset.disjoint_of_subset_right (Finset.subset_insert p S) hPS) hpS,
      mul_pairDividedPower_union_of_mul_eq_zero _ _ _ fun q hq ↦ by
        rw [smul_mul_smul_comm, mul_mul_mul_eq_zero_of_anticommute hν hν₀
          (hS p (Finset.mem_insert_self p S)) (hpS q hq), smul_zero],
      Finset.sum_insert hp, add_mul]
    abel

/-- A summand `c • (ν i * ν j)` of a quadratic element squares to zero. -/
theorem smul_mul_mul_self_eq_zero (c : R) (i j : ι) : c • (ν i * ν j) * (c • (ν i * ν j)) = 0 := by
  rw [smul_mul_smul_comm, ← mul_assoc, (commute_mul_of_anticommute hν i j i).eq]
  simp [← mul_assoc, hν₀]

/-- **Divided powers without denominators.** The `k`-th power of the quadratic element
`u = ∑_{p ∈ P} a p • (ν p.1 * ν p.2)` is `k !` times its divided power `u^[k]`. -/
theorem factorial_smul_pairDividedPower (a : ι × ι → R) (P : Finset (ι × ι)) (k : ℕ) :
    k ! • pairDividedPower hν a P k = (∑ p ∈ P, a p • (ν p.1 * ν p.2)) ^ k :=
  (Finset.sum_pow_of_pairwise_commute_of_mul_self_eq_zero P _ (pairwise_commute_smul_mul hν a)
    (fun p _ ↦ smul_mul_mul_self_eq_zero hν hν₀ (a p) p.1 p.2) k).symm

/-- **Multiplication of divided powers.** `u^[m] * u^[n] = (m + n).choose m • u^[m + n]`, with no
division by factorials. -/
theorem pairDividedPower_mul (a : ι × ι → R) (P : Finset (ι × ι)) (m n : ℕ) :
    pairDividedPower hν a P m * pairDividedPower hν a P n =
      (m + n).choose m • pairDividedPower hν a P (m + n) :=
  Finset.sum_noncommProd_powersetCard_mul_of_pairwise_commute_of_mul_self_eq_zero P _
    (pairwise_commute_smul_mul hν a)
    (fun p _ ↦ smul_mul_mul_self_eq_zero hν hν₀ (a p) p.1 p.2) m n

/-- **The recursion of the divided powers.** `(k + 1) • u^[k + 1] = u * u^[k]` for the quadratic
element `u = ∑_{p ∈ P} a p • (ν p.1 * ν p.2)`; with `u^[0] = 1` it determines the divided powers
in a torsion-free ring. -/
theorem succ_nsmul_pairDividedPower_succ (a : ι × ι → R) (P : Finset (ι × ι)) (k : ℕ) :
    (k + 1) • pairDividedPower hν a P (k + 1) =
      (∑ p ∈ P, a p • (ν p.1 * ν p.2)) * pairDividedPower hν a P k := by
  rw [← pairDividedPower_one hν, pairDividedPower_mul hν hν₀, Nat.choose_one_right, add_comm 1 k]

/-- Left multiplication by `ν i` kills the product over a set `t` of pairs as soon as `i` is an
endpoint of a pair in `t`. -/
theorem mul_noncommProd_smul_mul_eq_zero (a : ι × ι → R) {t : Finset (ι × ι)} {i : ι}
    (hi : i ∈ t.val.bind fun p ↦ {p.1, p.2}) :
    ν i * t.noncommProd (fun p ↦ a p • (ν p.1 * ν p.2))
      ((pairwise_commute_smul_mul hν a).set_pairwise _) = 0 := by
  classical
  obtain ⟨p, hp, hip⟩ := Multiset.mem_bind.1 hi
  rw [← Finset.mul_noncommProd_erase t hp, ← mul_assoc, mul_smul_comm]
  simp [mul_mul_eq_zero_of_anticommute hν hν₀ (by simpa using hip : i = p.1 ∨ i = p.2)]

/-- The product over a set `t` of pairs vanishes unless the endpoints of the pairs in `t` are
distinct, that is, unless `t` consists of pairwise disjoint pairs with distinct endpoints. -/
theorem noncommProd_smul_mul_eq_zero_of_not_nodup (a : ι × ι → R) {t : Finset (ι × ι)}
    (ht : ¬ (t.val.bind fun p ↦ {p.1, p.2}).Nodup) :
    t.noncommProd (fun p ↦ a p • (ν p.1 * ν p.2))
      ((pairwise_commute_smul_mul hν a).set_pairwise _) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at ht
  | insert p t hp ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp]
    rw [Finset.insert_val_of_notMem hp, Multiset.cons_bind, Multiset.nodup_add] at ht
    simp only [not_and_or] at ht
    rcases ht with hpp | ht | ht
    · -- The pair `p` has equal endpoints, so its summand vanishes.
      have hpp : p.1 = p.2 := by simpa using hpp
      rw [hpp, hν₀, smul_zero, zero_mul]
    · rw [ih ht, mul_zero]
    · -- An endpoint `i` of `p` is an endpoint of a pair in `t`, so `ν i` kills the product.
      obtain ⟨i, hi, hit⟩ : ∃ i ∈ ({p.1, p.2} : Multiset ι),
          i ∈ t.val.bind fun p ↦ {p.1, p.2} := by
        by_contra! h
        exact ht (Multiset.disjoint_left.2 fun hi hit ↦ h _ hi hit)
      have hi : i = p.1 ∨ i = p.2 := by simpa using hi
      rw [smul_mul_assoc]
      rcases hi with rfl | rfl
      · rw [eq_neg_of_add_eq_zero_left (hν _ _)]
        simp [mul_assoc, mul_noncommProd_smul_mul_eq_zero hν hν₀ a hit]
      · simp [mul_assoc, mul_noncommProd_smul_mul_eq_zero hν hν₀ a hit]

/-- **The divided power as a sum over disjoint pairings.** The `k`-th divided power of
`u = ∑_{p ∈ P} a p • (ν p.1 * ν p.2)` is the sum, over the `k`-element sets `t ⊆ P` whose `2 k`
endpoints are distinct, of the products of the summands indexed by `t`. -/
theorem pairDividedPower_eq_sum_filter_nodup [DecidableEq ι] (a : ι × ι → R)
    (P : Finset (ι × ι)) (k : ℕ) :
    pairDividedPower hν a P k =
      ∑ t ∈ P.powersetCard k with (t.val.bind fun p ↦ {p.1, p.2}).Nodup,
        t.noncommProd (fun p ↦ a p • (ν p.1 * ν p.2))
          ((pairwise_commute_smul_mul hν a).set_pairwise _) := by
  rw [Finset.sum_filter_of_ne fun t _ h ↦ ?_, pairDividedPower_def]
  by_contra ht
  exact h (noncommProd_smul_mul_eq_zero_of_not_nodup hν hν₀ a ht)

/-- **Divided powers above half the number of generators vanish.** If the endpoints of all pairs
of `P` lie in a set `s` with fewer than `2 k` elements, then `u^[k] = 0`: a product of `k`
summands with distinct endpoints would involve `2 k` distinct generators. -/
theorem pairDividedPower_eq_zero_of_card_lt_two_mul (a : ι × ι → R) {P : Finset (ι × ι)}
    {s : Finset ι} (hP : ∀ p ∈ P, p.1 ∈ s ∧ p.2 ∈ s) {k : ℕ} (hk : s.card < 2 * k) :
    pairDividedPower hν a P k = 0 := by
  classical
  rw [pairDividedPower_eq_sum_filter_nodup hν hν₀]
  refine Finset.sum_eq_zero fun t ht ↦ absurd hk (not_lt.2 ?_)
  obtain ⟨ht, hnodup⟩ := Finset.mem_filter.1 ht
  obtain ⟨htP, htk⟩ := Finset.mem_powersetCard.1 ht
  have hcard : Multiset.card (t.val.bind fun p ↦ {p.1, p.2}) = 2 * k := by
    simp [htk, two_mul]
  have hsub : (t.val.bind fun p ↦ {p.1, p.2}).toFinset ⊆ s := fun x hx ↦ by
    obtain ⟨p, hp, hx⟩ := Multiset.mem_bind.1 (Multiset.mem_toFinset.1 hx)
    rcases (by simpa using hx : x = p.1 ∨ x = p.2) with rfl | rfl
    exacts [(hP p (htP hp)).1, (hP p (htP hp)).2]
  rw [← hcard, ← Multiset.toFinset_card_of_nodup hnodup]
  exact Finset.card_le_card hsub

end Anticommute

/-- **Moving a generator into place.** For pairwise anticommuting `w 0, …, w m`, moving `w j` from
the front of the product of the others to its position `j` gives the sign `(-1) ^ j`. -/
theorem mul_prod_ofFn_succAbove_of_anticommute {m : ℕ} {w : Fin (m + 1) → A}
    (hw : ∀ i j, w i * w j + w j * w i = 0) (j : Fin (m + 1)) :
    w j * (List.ofFn fun i ↦ w (j.succAbove i)).prod = (-1) ^ (j : ℕ) * (List.ofFn w).prod := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp
  | succ m ih =>
    cases j using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ j =>
      have h := ih (w := fun i ↦ w i.succ) (fun i j ↦ hw _ _) j
      rw [List.ofFn_succ, Fin.succ_succAbove_zero, List.prod_cons]
      simp only [Fin.succ_succAbove_succ]
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (hw _ _), neg_mul, mul_assoc, h,
        List.ofFn_succ (f := w), List.prod_cons, Fin.val_succ, pow_succ,
        ← mul_assoc (w 0), ← ((Commute.neg_one_left (w 0)).pow_left _).eq]
      noncomm_ring

end TauCeti
