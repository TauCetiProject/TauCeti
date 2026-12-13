/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.WellFounded

/-!
# Relative ranks of the entries of a tuple

The relative rank of the entry `x i` of a tuple `x : Fin n → α` in a linear order is the number
`#{j ∈ Iio i | x i < x j}` of earlier entries above it; it is at most `i`. When the entries arrive
one at a time it is what an observer who sees only comparisons learns about the new entry. For a
permutation of `Fin n` the vector of relative ranks is an inversion table of the permutation.

The relative ranks determine the relative order of distinct entries: by induction on `k`, the
earlier entries above entry `k` form an upper set of the earlier entries, which is pinned down by
its cardinality once the earlier entries are known to be ordered alike. Hence a permutation of
`Fin n` is determined by its relative ranks, and since there are `n!` permutations and `n!`
vectors `r` with `r i ≤ i`, every such vector is the vector of relative ranks of exactly one
permutation. This is the combinatorial step in showing that the relative ranks of an
exchangeable sample without ties are independent and uniform.

## Main results

* `TauCeti.card_filter_Iio_lt_le`: the relative rank of entry `i` is at most `i`.
* `TauCeti.lt_iff_lt_of_card_filter_Iio_lt_eq`: two tuples of distinct entries with the same
  relative ranks order their entries alike.
* `TauCeti.perm_eq_of_card_filter_Iio_lt_eq`: a permutation of `Fin n` is determined by its
  relative ranks.
* `TauCeti.existsUnique_perm_card_filter_Iio_lt_eq`: every vector `r` with `r i ≤ i` is the
  vector of relative ranks of exactly one permutation of `Fin n`.
-/

public section

open Finset Function

namespace TauCeti

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The relative rank of entry `i` of a tuple, the number of earlier entries above it, is at
most `i`. -/
theorem card_filter_Iio_lt_le (x : Fin n → α) (i : Fin n) : #{j ∈ Iio i | x i < x j} ≤ i :=
  (card_filter_le _ _).trans (Fin.card_Iio i).le

/-- If the relative ranks of entry `c` of two tuples of distinct entries agree and their entries
before `c` are ordered alike, then the entries before `c` compare alike with entry `c`. -/
private theorem lt_apply_iff_of_card_filter_Iio_lt_eq {x : Fin n → α} {y : Fin n → β}
    (hx : Injective x) {c a : Fin n}
    (hc : #{j ∈ Iio c | x c < x j} = #{j ∈ Iio c | y c < y j})
    (hlt : ∀ i j, i < c → j < c → (x i < x j ↔ y i < y j)) (ha : a < c) :
    x c < x a ↔ y c < y a := by
  set S : Finset (Fin n) := {j ∈ Iio c | x c < x j}
  set T : Finset (Fin n) := {j ∈ Iio c | y c < y j}
  -- The earlier entries above entry `c` form an upper set of the earlier entries, so `S` and `T`
  -- are nested; having the same cardinality, they are equal.
  have hST : S ⊆ T ∨ T ⊆ S := by
    by_contra! h
    obtain ⟨a, haS, haT⟩ := not_subset.1 h.1
    obtain ⟨b, hbT, hbS⟩ := not_subset.1 h.2
    simp only [S, T, mem_filter, mem_Iio, not_and, not_lt] at haS haT hbT hbS
    have hxb : x b < x c := (hbS hbT.1).lt_of_ne (hx.ne (ne_of_lt hbT.1))
    have hyab : y b < y a := (hlt b a hbT.1 haS.1).1 (hxb.trans haS.2)
    exact absurd ((haT haS.1).trans_lt (hbT.2.trans hyab)) (lt_irrefl _)
  have hST' : S = T := by
    rcases hST with h | h
    · exact eq_of_subset_of_card_le h hc.ge
    · exact (eq_of_subset_of_card_le h hc.le).symm
  have hmem : a ∈ S ↔ a ∈ T := by rw [hST']
  simpa [S, T, ha] using hmem

/-- Two tuples of distinct entries with the same relative ranks order their entries alike. -/
theorem lt_iff_lt_of_card_filter_Iio_lt_eq {x : Fin n → α} {y : Fin n → β} (hx : Injective x)
    (hy : Injective y) (h : ∀ i, #{j ∈ Iio i | x i < x j} = #{j ∈ Iio i | y i < y j})
    (i j : Fin n) : x i < x j ↔ y i < y j := by
  suffices ∀ k : ℕ, ∀ i j : Fin n, (i : ℕ) < k → (j : ℕ) < k → (x i < x j ↔ y i < y j) from
    this n i j i.isLt j.isLt
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j hi hj
    -- The new pairs are those involving the entry with index `k`.
    have hk (c a : Fin n) (hc : (c : ℕ) = k) (ha : a < c) : x c < x a ↔ y c < y a :=
      lt_apply_iff_of_card_filter_Iio_lt_eq hx (h c)
        (fun i j hi hj ↦ ih i j (hc ▸ Fin.lt_def.1 hi) (hc ▸ Fin.lt_def.1 hj)) ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact ih i j hi hj
    · have hij : i < j := Fin.lt_def.2 (hj ▸ hi)
      rw [← (hx.ne hij.ne).le_iff_lt, ← (hy.ne hij.ne).le_iff_lt, ← not_lt, ← not_lt, hk j i hj hij]
    · exact hk i j hi (Fin.lt_def.2 (hi ▸ hj))
    · simp [Fin.ext (hi.trans hj.symm)]

/-- A permutation of `Fin n` is determined by its relative ranks. -/
theorem perm_eq_of_card_filter_Iio_lt_eq {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ i, #{j ∈ Iio i | σ i < σ j} = #{j ∈ Iio i | τ i < τ j}) : σ = τ := by
  have hmono : StrictMono fun a ↦ τ (σ.symm a) := fun a b hab ↦ by
    rw [← lt_iff_lt_of_card_filter_Iio_lt_eq σ.injective τ.injective h]
    simpa using hab
  have hid : (fun a ↦ τ (σ.symm a)) = id :=
    (hmono.range_inj_of_wellFoundedLT strictMono_id).1 (by
      rw [Set.range_id]
      exact Set.range_eq_univ.2 fun a ↦ ⟨σ (τ.symm a), by simp⟩)
  exact Equiv.ext fun i ↦ by simpa using (congrFun hid (σ i)).symm

/-- There are `n!` vectors `r : Fin n → ℕ` with `r i ≤ i` for every `i`. -/
private theorem card_piFinset_range_add_one :
    #(Fintype.piFinset fun i : Fin n ↦ range ((i : ℕ) + 1)) = n.factorial := by
  rw [Fintype.card_piFinset]
  simp only [card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1), prod_range_add_one_eq_factorial]

/-- Every vector `r` with `r i ≤ i` for every `i` is the vector of relative ranks of exactly one
permutation of `Fin n`. -/
theorem existsUnique_perm_card_filter_Iio_lt_eq {r : Fin n → ℕ} (hr : ∀ i, r i ≤ i) :
    ∃! σ : Equiv.Perm (Fin n), ∀ i, #{j ∈ Iio i | σ i < σ j} = r i := by
  classical
  let f : Equiv.Perm (Fin n) → Fin n → ℕ := fun σ i ↦ #{j ∈ Iio i | σ i < σ j}
  have hf : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      f σ ∈ Fintype.piFinset fun i : Fin n ↦ range ((i : ℕ) + 1) := fun σ _ ↦
    Fintype.mem_piFinset.2 fun i ↦ mem_range.2 (Nat.lt_succ_of_le (card_filter_Iio_lt_le σ i))
  have hinj : ∀ σ τ, σ ∈ (univ : Finset (Equiv.Perm (Fin n))) → τ ∈ (univ : Finset _) →
      f σ = f τ → σ = τ := fun σ τ _ _ hστ ↦ perm_eq_of_card_filter_Iio_lt_eq (congrFun hστ)
  -- The `n!` permutations inject into the `n!` vectors `r` with `r i ≤ i`, so they hit each one.
  obtain ⟨σ, -, hσ⟩ := surj_on_of_inj_on_of_card_le (fun σ _ ↦ f σ) hf hinj
    (by rw [card_piFinset_range_add_one, card_univ, Fintype.card_perm, Fintype.card_fin]) r
    (Fintype.mem_piFinset.2 fun i ↦ mem_range.2 (Nat.lt_succ_of_le (hr i)))
  exact ⟨σ, fun i ↦ (congrFun hσ i).symm, fun τ hτ ↦
    perm_eq_of_card_filter_Iio_lt_eq fun i ↦ (hτ i).trans (congrFun hσ i)⟩

end TauCeti
