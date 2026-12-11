/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Image
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharP.Quotient
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

/-!
# Restrictions between integral cyclotomic completions are not surjective

Over `ℤ`, the polynomial `3 - 2q = 1 - 2 Φ₁` is a unit of the order-one completion `ℤ[q]^{1}`,
but not of `ℤ[q]^{1, 2}`: its value at `q = -1` is `5`. Since the restriction from `{1, 2}` to
`{1}` is injective, the inverse of `3 - 2q` in `ℤ[q]^{1}` is not a restriction.

The examples then check Habiro's three cases over `ℤ` (Habiro, Proposition 7.4): restriction from
two distinct adjacent orders to one of them, from the positive divisors of `n` to those of a
proper divisor of `n`, and from all positive orders to a nonempty finite set of positive orders is
not surjective. Only positive orders occur. Distinct adjacent orders are positive, and the divisor
case takes positive divisors: for `n = 0` its source is the set of all positive orders, and it is
the third case. Over `ℤ`, which is separated at every prime, a natural number other than `1` is
not a unit; the examples use the adjacency index plus one, `n + 1`, and `3`. Specific orders, and
the criterion with the ideal `(3)` of `ℤ`, follow.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- The orders `{1}` lie in `{1, 2}`. -/
theorem one_subset_one_two : ({1} : Set ℕ) ⊆ {1, 2} :=
  Set.singleton_subset_iff.2 (Set.mem_insert 1 {2})

/-- The orders `1` and `2 = 1 * 2 ^ 1` are adjacent over `ℤ`, which is separated at `2`. -/
theorem cycloAdjacent_int_one_two : CycloAdjacent ℤ 1 2 := by
  simpa using (cycloAdjacent_self_mul_prime_pow_iff one_ne_zero Nat.prime_two one_ne_zero).2
    Nat.prime_two.isHausdorff_int_span_singleton

/-- The restriction from `ℤ[q]^{1, 2}` to `ℤ[q]^{1}` is injective. -/
theorem restrict_int_one_two_injective : Function.Injective (restrict ℤ one_subset_one_two) :=
  restrict_injective_of_isCycloAdjConnected
    (Relation.isChainConnectedOn_pair_iff.2 cycloAdjacent_int_one_two)
    (Set.singleton_nonempty 1) _

/-! ### The inverse of `3 - 2q` -/

/-- `3 - 2q` is a unit of `ℤ[q]^{1}`: `2 Φ₁ + (3 - 2q) = 1`, so it is coprime to `Φ₁ = q - 1`. -/
example : IsUnit (fromPoly ℤ {1} (3 - 2 * X)) := by
  refine isUnit_fromPoly_iff_forall_isCoprime.2 ?_
  rintro n rfl
  exact ⟨2, 1, by rw [cyclotomic_one]; ring⟩

/-- No element of `ℤ[q]^{1, 2}` restricts to an inverse of `3 - 2q` in `ℤ[q]^{1}`: as the
restriction is injective, `3 - 2q` would be a unit of `ℤ[q]^{1, 2}`, but its value at the root
`-1` of `Φ₂` is `5`. -/
example (x : CycloCompletion ℤ {1, 2}) :
    fromPoly ℤ {1} (3 - 2 * X) * restrict ℤ one_subset_one_two x ≠ 1 := by
  intro hx
  have h1 : fromPoly ℤ {1, 2} (3 - 2 * X) * x = 1 := by
    refine restrict_int_one_two_injective ?_
    rw [map_mul, map_one, ← hx, restrict_fromPoly]
  have h := (IsUnit.of_mul_eq_one _ h1).map
    (evalRoot (Set.mem_insert_of_mem 1 rfl : 2 ∈ ({1, 2} : Set ℕ)) (-1 : ℤ)
      (by simp [cyclotomic_two]))
  rw [evalRoot_fromPoly] at h
  norm_num [Int.isUnit_iff] at h

/-! ### Habiro's three cases over `ℤ` -/

/-- Restriction from two distinct adjacent orders `m` and `n` to `m` is not surjective. -/
example {m n : ℕ} (hmn : m ≠ n) (h : CycloAdjacent ℤ m n) :
    ¬Function.Surjective (restrict ℤ (S := {m, n}) (T := {m})
      (Set.singleton_subset_iff.2 (Set.mem_insert m {n}))) := by
  -- The index is positive, as the orders are distinct, so the index plus one is not a unit.
  have hpos : 0 < cycloAdjIndex m n := Nat.pos_of_ne_zero (mt cycloAdjIndex_eq_zero_iff.1 hmn)
  refine restrict_pair_not_surjective h (N := cycloAdjIndex m n + 1) ?_
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
  rw [Int.isUnit_iff]
  omega

/-- For `m ∣ n` with `m ≠ n`, restriction from the positive divisors of `n` to the positive
divisors of `m` is not surjective. For `n = 0`, whose positive divisors are all positive orders,
this is the third case. -/
example {m n : ℕ} (hmn : m ∣ n) (hne : m ≠ n) :
    ¬Function.Surjective (restrict ℤ (S := {d | 0 < d ∧ d ∣ n}) (T := {d | 0 < d ∧ d ∣ m})
      fun _ hd ↦ ⟨hd.1, hd.2.trans hmn⟩) := by
  -- For `k ≠ 0` the positive divisors of `k` form `Nat.divisors k`.
  have hdiv {k : ℕ} (hk : k ≠ 0) : {d | 0 < d ∧ d ∣ k} = (k.divisors : Set ℕ) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_divisors, and_iff_left hk]
    exact ⟨And.right, fun hd ↦ ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk), hd⟩⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hne (zero_dvd_iff.1 hmn).symm
  rcases eq_or_ne n 0 with rfl | hn
  · have key : ∀ (A B : Set ℕ) (hBA : B ⊆ A), A = {d | 0 < d} → B = m.divisors →
        ¬Function.Surjective (restrict ℤ hBA) := by
      rintro A B hBA rfl rfl
      exact restrict_pos_not_surjective Nat.prime_two Nat.prime_two.isHausdorff_int_span_singleton
        (N := 3) (by norm_num [Int.isUnit_iff]) (by decide) (Finset.finite_toSet _)
        ⟨1, by simpa using hm⟩ hBA
    exact key _ _ _ (by simp) (hdiv hm)
  · have key : ∀ (A B : Set ℕ) (hBA : B ⊆ A), A = n.divisors → B = m.divisors →
        ¬Function.Surjective (restrict ℤ hBA) := by
      rintro A B hBA rfl rfl
      refine restrict_divisors_not_surjective hn hmn hne
        (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton)
        (N := n + 1) ?_ (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n))
      rw [Int.isUnit_iff]
      omega
    exact key _ _ _ (hdiv hn) (hdiv hm)

/-- Restriction from all positive orders to a nonempty finite set of positive orders is not
surjective. -/
example {T : Set ℕ} (hT : T.Finite) (hne : T.Nonempty) (hpos : T ⊆ {n | 0 < n}) :
    ¬Function.Surjective (restrict ℤ hpos) :=
  restrict_pos_not_surjective Nat.prime_two Nat.prime_two.isHausdorff_int_span_singleton (N := 3)
    (by norm_num [Int.isUnit_iff]) (by decide) hT hne hpos

/-! ### Specific orders -/

/-- Restriction from the orders `{1, 2}` to `{1}` is not surjective: the adjacency index of `1`
and `2` is `2`, coprime to `3`. -/
example : ¬Function.Surjective (restrict ℤ one_subset_one_two) :=
  restrict_pair_not_surjective cycloAdjacent_int_one_two (N := 3) (by norm_num [Int.isUnit_iff])
    (Nat.Coprime.coprime_dvd_left (cycloAdjIndex_dvd_mul (by decide)) (by decide))

/-- Restriction from the divisors of twelve to the divisors of four is not surjective. -/
example : ¬Function.Surjective (restrict ℤ (Finset.coe_subset.2
    (Nat.divisors_subset_of_dvd (by decide : (12 : ℕ) ≠ 0) (by decide : 4 ∣ 12)))) :=
  restrict_divisors_not_surjective (by decide) (by decide) (by decide)
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).isHausdorff_int_span_singleton) (N := 5)
    (by norm_num [Int.isUnit_iff]) (by decide)

/-- The order `1` is positive. -/
private theorem one_subset_pos : ({1} : Set ℕ) ⊆ {n | 0 < n} :=
  Set.singleton_subset_iff.2 Nat.one_pos

/-- Restriction from the full integral cyclotomic completion to the order-one completion is
injective but not surjective: the full completion is a proper subring of `ℤ[q]^{1}`. -/
example : Function.Injective (restrict ℤ one_subset_pos) ∧
    ¬Function.Surjective (restrict ℤ one_subset_pos) :=
  ⟨restrict_int_injective (Set.singleton_nonempty 1) _,
    restrict_pos_not_surjective Nat.prime_two Nat.prime_two.isHausdorff_int_span_singleton
      (N := 3) (by norm_num [Int.isUnit_iff]) (by decide) (Set.finite_singleton 1)
      (Set.singleton_nonempty 1) _⟩

/-- The criterion with the ideal `(3)` of `ℤ`: modulo `3`, `2` is a unit, so `Φ₂ = Φ_{1 * 2 ^ 1}`
is coprime to `Φ₁`, and restriction from `{1, 2}` to `{1}` is not surjective. -/
example : ¬Function.Surjective (restrict ℤ one_subset_one_two) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hI : Ideal.span {((3 : ℕ) : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    norm_num [Int.isUnit_iff]
  have : CharP (ℤ ⧸ Ideal.span {((3 : ℕ) : ℤ)}) 3 :=
    CharP.quotient ℤ 3 (mt Ideal.span_singleton_eq_top.2 hI)
  refine restrict_not_surjective one_subset_one_two restrict_int_one_two_injective
    (Set.finite_singleton 1) (Set.mem_insert_of_mem 1 rfl) two_pos hI ?_
  rintro t rfl
  simpa using ((isCoprime_cyclotomic_mul_prime_pow_iff one_ne_zero Nat.prime_two one_ne_zero).2
    ((CharP.isUnit_natCast_iff Nat.prime_three).2 (by decide))).symm

end TauCeti.Examples
