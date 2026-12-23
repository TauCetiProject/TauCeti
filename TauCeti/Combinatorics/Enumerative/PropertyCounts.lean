/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Weighted property counts and the sieve formulas

Each object `x` has weight `w x` and carries a finite set `P x` of properties. The weight
of the objects with exactly the properties in `T` can be recovered in two ways: from the
values of `atLeastWeight` on supersets of `T` by `exactWeight_eq_sum_superset`, or from the
values of `atMostWeight` on subsets by `exactWeight_eq_sum_subset`. Only the first needs a
finite type of properties. Both are applications of Boolean lattice inversion
(`Finset.sum_superset_eq_iff` and `Finset.sum_subset_eq_iff`).

For a family of sets, `atLeastWeight_setFamily` and `exactWeight_empty_setFamily` turn
`exactWeight_empty_eq_sum_powersetCard` into the alternating sum over intersections, grouped
by the number of sets, for the weight of objects in none of the sets.

The polynomial form keeps track of all multiplicities at once: marking an arbitrary subset
of the properties replaces `X` by `X + 1` in the generating polynomial for exact counts.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §§2.1 and 2.3, equations (2.1)–(2.8) and (2.24)–(2.25).
-/

public section

open Finset

namespace TauCeti

variable {A S G : Type*} [Fintype A] [DecidableEq S]

section Counts

variable [AddCommMonoid G] (P : A → Finset S) (w : A → G)

/-- The total weight of objects whose property set is exactly `T`. -/
def exactWeight (T : Finset S) : G := ∑ x with P x = T, w x

/-- The total weight of objects having every property in `T`, possibly among others. -/
def atLeastWeight (T : Finset S) : G := ∑ x with T ⊆ P x, w x

/-- The total weight of objects having no properties outside `T`. -/
def atMostWeight (T : Finset S) : G := ∑ x with P x ⊆ T, w x

theorem exactWeight_def (T : Finset S) :
    exactWeight P w T = ∑ x with P x = T, w x := (rfl)

theorem atLeastWeight_def (T : Finset S) :
    atLeastWeight P w T = ∑ x with T ⊆ P x, w x := (rfl)

theorem atMostWeight_def (T : Finset S) :
    atMostWeight P w T = ∑ x with P x ⊆ T, w x := (rfl)

@[simp] theorem atLeastWeight_empty : atLeastWeight P w ∅ = ∑ x, w x := by
  simp [atLeastWeight_def]

@[simp] theorem atMostWeight_empty : atMostWeight P w ∅ = exactWeight P w ∅ := by
  simp [atMostWeight_def, exactWeight_def]

/-- The weight for properties restricted to `T` is the sum of the exact weights over
its subsets (Stanley, (2.8)). -/
theorem atMostWeight_eq_sum_subset (T : Finset S) :
    atMostWeight P w T = ∑ Y ∈ T.powerset, exactWeight P w Y := by
  simp only [atMostWeight_def, exactWeight_def, sum_fiberwise_eq_sum_filter, mem_powerset]

variable [Fintype S]

@[simp] theorem atLeastWeight_univ : atLeastWeight P w univ = exactWeight P w univ := by
  simp [atLeastWeight_def, exactWeight_def, univ_subset_iff]

@[simp] theorem atMostWeight_univ : atMostWeight P w univ = ∑ x, w x := by
  simp [atMostWeight_def]

/-- Summing the exact weights counts each object once. -/
@[simp] theorem sum_exactWeight : ∑ T, exactWeight P w T = ∑ x, w x := by
  simp only [exactWeight_def, sum_fiberwise]

/-- The weight for properties including `T` is the sum of the exact weights over
its supersets (Stanley, (2.3)). -/
theorem atLeastWeight_eq_sum_superset (T : Finset S) :
    atLeastWeight P w T = ∑ Y with T ⊆ Y, exactWeight P w Y := by
  simp [atLeastWeight_def, exactWeight_def, sum_fiberwise_eq_sum_filter]

end Counts

section Sieve

variable [AddCommGroup G] (P : A → Finset S) (w : A → G)

/-- Recover the weight for exactly `T` from weights for properties restricted to each
subset of `T` (Stanley, (2.8)). -/
theorem exactWeight_eq_sum_subset (T : Finset S) :
    exactWeight P w T = ∑ Y ∈ T.powerset, (-1 : ℤ) ^ #(T \ Y) • atMostWeight P w Y :=
  (sum_subset_eq_iff _ _).mp (atMostWeight_eq_sum_subset P w) T

variable [Fintype S]

/-- Recover the weight for exactly `T` from weights for properties including each
superset of `T` (Stanley, (2.4)). -/
theorem exactWeight_eq_sum_superset (T : Finset S) :
    exactWeight P w T = ∑ Y with T ⊆ Y, (-1 : ℤ) ^ #(Y \ T) • atLeastWeight P w Y :=
  (sum_superset_eq_iff _ _).mp (atLeastWeight_eq_sum_superset P w) T

/-- The sieve for the weight of the objects with none of the properties (Stanley, (2.5)). -/
theorem exactWeight_empty_eq_sum :
    exactWeight P w ∅ = ∑ Y, (-1 : ℤ) ^ #Y • atLeastWeight P w Y := by
  simpa using exactWeight_eq_sum_superset P w ∅

/-- The sieve grouped by the number of required properties (Stanley, (2.6)–(2.7)).
The inner sum is the total weight over all choices of `k` properties. -/
theorem exactWeight_empty_eq_sum_powersetCard :
    exactWeight P w ∅ = ∑ k ∈ range (Fintype.card S + 1),
      (-1 : ℤ) ^ k • ∑ Y ∈ univ.powersetCard k, atLeastWeight P w Y := by
  rw [exactWeight_empty_eq_sum, ← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_sum]
  exact sum_congr rfl fun Y hY ↦ by rw [(mem_powersetCard.mp hY).2]

end Sieve

section SetFamily

variable [Fintype S] [DecidableEq A] [AddCommMonoid G] (s : S → Finset A) (w : A → G)

/-- For membership properties, requiring every property in `T` gives the weight of the
intersection indexed by `T`. The empty intersection is the whole type. -/
theorem atLeastWeight_setFamily (T : Finset S) :
    atLeastWeight (fun x ↦ univ.filter fun i ↦ x ∈ s i) w T = ∑ x ∈ T.inf s, w x := by
  rw [atLeastWeight_def]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [Finset.subset_iff, mem_inf]

/-- For membership properties, having none of the properties means belonging to the
intersection of the complements, as in `Finset.inclusion_exclusion_sum_inf_compl`. -/
theorem exactWeight_empty_setFamily :
    exactWeight (fun x ↦ univ.filter fun i ↦ x ∈ s i) w ∅ =
      ∑ x ∈ univ.inf fun i ↦ (s i)ᶜ, w x := by
  rw [exactWeight_def]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [filter_eq_empty_iff, mem_inf]

end SetFamily

section Polynomial

open Polynomial

variable [Fintype S] {R : Type*} (P : A → Finset S)

/-- **Polynomial sieve** (Stanley, (2.25)). Marking a subset of the properties contributes
`y` for each marked property and `1` for each unmarked one. Taking `y = X` gives the
ordinary generating polynomial for the weights of required property sets. -/
theorem sum_exactWeight_mul_add_one_pow [Semiring R] (w : A → R) (y : R[X]) :
    ∑ T, C (exactWeight P w T) * (y + 1) ^ #T =
      ∑ Y, C (atLeastWeight P w Y) * y ^ #Y := by
  have expand (T : Finset S) : (y + 1) ^ #T = ∑ Y ∈ T.powerset, y ^ #Y := by
    rw [(Commute.one_right y).add_pow, sum_powerset_apply_card (y ^ ·)]
    simp only [one_pow, mul_one, nsmul_eq_mul']
  simp_rw [expand, mul_sum, atLeastWeight_eq_sum_superset, map_sum, sum_mul]
  exact sum_comm' (by intro T Y; simp)

/-- **Polynomial sieve in the shifted basis** (Stanley, (2.24)). The coefficient of
`(X - 1) ^ k` in the exact-count polynomial is the sum of `atLeastWeight` over all
`k`-element sets of properties. -/
theorem sum_exactWeight_mul_X_pow [Ring R] (w : A → R) :
    ∑ T, C (exactWeight P w T) * X ^ #T =
      ∑ Y, C (atLeastWeight P w Y) * (X - 1) ^ #Y := by
  rw [← sum_exactWeight_mul_add_one_pow, sub_add_cancel]

end Polynomial

end TauCeti
