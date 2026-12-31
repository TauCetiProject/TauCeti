/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Nat.Choose.Basic

/-!
# Layer-cake counting for families of natural numbers and integers

For a family `k` of natural numbers indexed by a finite set `s`, slice the values at every level
`j` and count the indices above it, `Nⱼ = #{i ∈ s | j < kᵢ}`. Each index is counted once at every
level below its value, so `∑ⱼ Nⱼ = ∑ᵢ kᵢ`, and each pair of indices is counted together at every
level below both values, so `∑ⱼ Nⱼ² = ∑_{i, i'} min kᵢ k_{i'}`. For a family of integers the
same count above a common lower bound gives the sum of the distances to this bound.

Combining the two gives the exponent identity behind the Conway–Sloane form of the local density
of a diagonal Jordan form `diag(uᵢ pᵏⁱ)` at an odd prime: the exponent
`∑ⱼ binom(Nⱼ + 1, 2)` of the density, doubled, plus the exponent `∑_{i, i'} (k_{i'} - kᵢ)⁺` of the
cross terms of the `p`-mass, is `(n + 1) ∑ kᵢ`.

Replacing the counts by weights, a linear combination of the sums of a sequence over `j < kᵢ` is a
weighted sum of the sequence, and similarly for a bilinear form in the sums over
`j < min kᵢ lᵢ'`.

## Main results

* `Finset.sum_mul_sum_range_eq`: `∑ᵢ aᵢ ∑_{j < kᵢ} fⱼ = ∑_{j < K} Aⱼ fⱼ`, where `Aⱼ` is the sum of
  the `aᵢ` with `j < kᵢ`, when every `kᵢ` is at most `K`.
* `Finset.sum_sum_mul_sum_range_min_eq`:
  `∑_{i, i'} uᵢ vᵢ' ∑_{j < min kᵢ lᵢ'} fⱼ = ∑_{j < K} Uⱼ Vⱼ fⱼ`, where `Uⱼ` and `Vⱼ` are the sums of
  the `uᵢ` with `j < kᵢ` and of the `vᵢ'` with `j < lᵢ'`.
* `Finset.sum_range_card_filter_lt`: `∑_{j < K} #{i ∈ s | j < kᵢ} = ∑_{i ∈ s} kᵢ` when every `kᵢ`
  is at most `K`.
* `Finset.sum_Ioc_card_filter_le`: `∑_{a < j ≤ b} #{i ∈ s | j ≤ wᵢ} = ∑_{i ∈ s} (wᵢ - a)` for
  integers `wᵢ` in `[a, b]`; `Finset.sum_Ioc_sum_filter_le` is the version with a weight `dᵢ` for
  each index, and `AddSubmonoid.sum_zsmul_mem_of_forall_sum_filter_le_mem` deduces that a submonoid
  contains `∑_{i ∈ s} wᵢ dᵢ` from its containing the sums of the `dᵢ` with `j ≤ wᵢ` for every
  integer `j`, and `-∑_{i ∈ s} dᵢ`.
* `Finset.sum_sum_min_eq_sum_card_filter_mul_card_filter` counts pairs from two families at
  each level up to any bound on their pairwise minima.
* `Finset.sum_sum_min_eq_sum_sq_card_filter` specializes this count to a single family,
  giving `∑_{i, i' ∈ s} min kᵢ k_{i'} = ∑_{j < K} #{i ∈ s | j < kᵢ}²`.
* `Finset.two_mul_sum_range_choose_add_sum_sum_tsub`:
  `2 ∑_{j < max k} binom(Nⱼ + 1, 2) + ∑_{i, i'} (k_{i'} - kᵢ) = (#s + 1) ∑ kᵢ`.
-/

public section

namespace Finset

/-- A linear combination of sums over ranges of lengths `r i ≤ n` is a weighted sum over `range n`:
the weight of the level `j` is the sum of the coefficients `a i` over the `i` with `j < r i`. -/
theorem sum_mul_sum_range_eq {R κ : Type*} [NonUnitalNonAssocSemiring R] (s : Finset κ)
    (a : κ → R) {r : κ → ℕ} {n : ℕ} (hr : ∀ i ∈ s, r i ≤ n) (f : ℕ → R) :
    ∑ i ∈ s, a i * ∑ j ∈ range (r i), f j =
      ∑ j ∈ range n, (∑ i ∈ s, if j < r i then a i else 0) * f j := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum, sum_range_ite_lt _ (hr i hi)]

/-- The bilinear form with coefficients `∑_{a < min (k i) (l j)} f a`, for lengths with
`min (k i) (l j) ≤ K`, is a weighted sum over `range K`: the weight of the level `a` is the product
of the sum of the coefficients `u i` over the `i` with `a < k i` and of that of the coefficients
`v j` over the `j` with `a < l j`. -/
theorem sum_sum_mul_sum_range_min_eq {R ι κ : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (t : Finset κ) (u : ι → R) (v : κ → R) {k : ι → ℕ} {l : κ → ℕ} {K : ℕ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, min (k i) (l j) ≤ K) (f : ℕ → R) :
    ∑ i ∈ s, ∑ j ∈ t, u i * v j * ∑ a ∈ range (min (k i) (l j)), f a =
      ∑ a ∈ range K, ((∑ i ∈ s, if a < k i then u i else 0) *
        ∑ j ∈ t, if a < l j then v j else 0) * f a := by
  have h := sum_mul_sum_range_eq (s ×ˢ t) (fun x ↦ u x.1 * v x.2) (n := K)
    (r := fun x ↦ min (k x.1) (l x.2))
    (fun x hx ↦ hK _ (mem_product.1 hx).1 _ (mem_product.1 hx).2) f
  rw [sum_product] at h
  rw [h]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_mul_sum, sum_product]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [lt_min_iff]
  split_ifs <;> simp_all

variable {ι κ : Type*} (s : Finset ι) (k : ι → ℕ)

/-- **Layer-cake counting.** If every `kᵢ` with `i ∈ s` is at most `K`, then counting at each level
`j < K` the indices with `j < kᵢ` gives `∑_{i ∈ s} kᵢ`. -/
theorem sum_range_card_filter_lt {K : ℕ} (hK : ∀ i ∈ s, k i ≤ K) :
    ∑ j ∈ range K, #{i ∈ s | j < k i} = ∑ i ∈ s, k i := by
  simpa using (sum_mul_sum_range_eq (R := ℕ) s (fun _ ↦ 1) hK fun _ ↦ 1).symm

/-- **Layer-cake summation for integers.** If every `wᵢ` with `i ∈ s` lies in `[a, b]`, then
summing at each level `j` with `a < j ≤ b` the terms `dᵢ` with `j ≤ wᵢ` gives
`∑_{i ∈ s} (wᵢ - a) dᵢ`. -/
theorem sum_Ioc_sum_filter_le {M : Type*} [AddCommGroup M] (d : ι → M) {w : ι → ℤ} {a b : ℤ}
    (ha : ∀ i ∈ s, a ≤ w i) (hb : ∀ i ∈ s, w i ≤ b) :
    ∑ j ∈ Ioc a b, ∑ i ∈ s with j ≤ w i, d i = ∑ i ∈ s, (w i - a) • d i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h := sum_Ioc_ite_le_eq_sub (R := ℤ) (ha i hi) (hb i hi)
  rw [Int.cast_id, Int.cast_id] at h
  simp_rw [← h, Finset.sum_smul, ite_smul, one_smul, zero_smul]

/-- **Layer-cake summation in a submonoid.** Let `S` be a submonoid of an abelian group, and let
`wᵢ` be integers. If `S` contains the sum of the `dᵢ` with `j ≤ wᵢ` for every integer `j`, and the
negative of the sum of all `dᵢ`, then it contains `∑ᵢ wᵢ dᵢ`. -/
theorem _root_.AddSubmonoid.sum_zsmul_mem_of_forall_sum_filter_le_mem {M : Type*} [AddCommGroup M]
    (S : AddSubmonoid M) {d : ι → M} {w : ι → ℤ} (h : ∀ j : ℤ, ∑ i ∈ s with j ≤ w i, d i ∈ S)
    (hneg : -∑ i ∈ s, d i ∈ S) : ∑ i ∈ s, w i • d i ∈ S := by
  -- The integers `wᵢ` lie in an interval `[a, b]` with `a = -n ≤ 0`.
  obtain ⟨a, ha⟩ := ((s.finite_toSet.image w).insert 0).bddBelow
  obtain ⟨b, hb⟩ := (s.finite_toSet.image w).bddAbove
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (ha (.inl rfl))
  have hcake := s.sum_Ioc_sum_filter_le d (fun i hi ↦ ha (.inr ⟨i, hi, rfl⟩))
    fun i hi ↦ hb ⟨i, hi, rfl⟩
  have key : ∑ i ∈ s, w i • d i =
      ∑ j ∈ Ioc (-(n : ℤ)) b, ∑ i ∈ s with j ≤ w i, d i + n • -∑ i ∈ s, d i := by
    simp [hcake, add_smul, sum_add_distrib, ← smul_sum]
  rw [key]
  exact S.add_mem (S.sum_mem fun j _ ↦ h j) (S.nsmul_mem hneg n)

/-- **Layer-cake counting for integers.** If every `wᵢ` with `i ∈ s` lies in `[a, b]`, then
counting at each level `j` with `a < j ≤ b` the indices with `j ≤ wᵢ` gives `∑_{i ∈ s} (wᵢ - a)`. -/
theorem sum_Ioc_card_filter_le {w : ι → ℤ} {a b : ℤ} (ha : ∀ i ∈ s, a ≤ w i)
    (hb : ∀ i ∈ s, w i ≤ b) :
    ∑ j ∈ Ioc a b, (#{i ∈ s | j ≤ w i} : ℤ) = ∑ i ∈ s, (w i - a) := by
  simpa using s.sum_Ioc_sum_filter_le (fun _ => (1 : ℤ)) ha hb

/-- **Layer-cake counting for two families.** The sum of pairwise minima of two families of
natural numbers is the sum over levels of the products of their counts above that level.
Only the pairwise minima need to be bounded by `K`. -/
theorem sum_sum_min_eq_sum_card_filter_mul_card_filter (t : Finset κ) (l : κ → ℕ) {K : ℕ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, min (k i) (l j) ≤ K) :
    (∑ i ∈ s, ∑ j ∈ t, min (k i) (l j)) =
      ∑ a ∈ range K, #{i ∈ s | a < k i} * #{j ∈ t | a < l j} := by
  simpa using
    sum_sum_mul_sum_range_min_eq (R := ℕ) s t (fun _ ↦ 1) (fun _ ↦ 1) hK fun _ ↦ 1

/-- **Layer-cake counting for pairs.** If every `kᵢ` with `i ∈ s` is at most `K`, the sum of
pairwise minima equals the sum over levels `j < K` of the squared counts above `j`. -/
theorem sum_sum_min_eq_sum_sq_card_filter (K : ℕ) (hK : ∀ i ∈ s, k i ≤ K) :
    (∑ i ∈ s, ∑ j ∈ s, min (k i) (k j)) = ∑ a ∈ range K, #{i ∈ s | a < k i} ^ 2 := by
  simpa only [sq] using sum_sum_min_eq_sum_card_filter_mul_card_filter s k s k (K := K)
    fun i hi _ _ => (min_le_left _ _).trans (hK i hi)

/-- **The Conway–Sloane exponent identity.** Twice `∑_{j < max k} binom(Nⱼ + 1, 2)`, where
`Nⱼ = #{i ∈ s | j < kᵢ}`, plus `∑_{i, i' ∈ s} (k_{i'} - kᵢ)` (truncated subtraction) is
`(#s + 1) ∑_{i ∈ s} kᵢ`. The first sum is the exponent of `p` in the local density of the
diagonal Jordan form `diag(uᵢ pᵏⁱ)` at an odd prime, the second is the exponent of `√p` in the
cross terms of its Conway–Sloane `p`-mass. -/
theorem two_mul_sum_range_choose_add_sum_sum_tsub :
    2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i) =
      (#s + 1) * ∑ i ∈ s, k i := by
  have hK (i : ι) (hi : i ∈ s) : k i ≤ s.sup k := le_sup hi
  have hchoose (N : ℕ) : 2 * (N + 1).choose 2 = N ^ 2 + N := by
    rw [Nat.succ_choose_two, Nat.sq_eq_add_two_mul_choose_two]
    ring
  calc 2 * ∑ j ∈ range (s.sup k), (#{i ∈ s | j < k i} + 1).choose 2 +
        ∑ i ∈ s, ∑ i' ∈ s, (k i' - k i)
      = ∑ i ∈ s, ∑ i' ∈ s, (min (k i) (k i') + (k i' - k i)) + ∑ i ∈ s, k i := by
        simp_rw [mul_sum, hchoose, sum_add_distrib, sum_range_card_filter_lt s k hK,
          ← sum_sum_min_eq_sum_sq_card_filter s k _ hK]
        ring
    _ = (#s + 1) * ∑ i ∈ s, k i := by
        rw [sum_comm]
        simp_rw [show ∀ i i', min (k i) (k i') + (k i' - k i) = k i' from fun i i' => by omega]
        simp [sum_const, add_mul, mul_sum, sum_add_distrib]

end Finset
