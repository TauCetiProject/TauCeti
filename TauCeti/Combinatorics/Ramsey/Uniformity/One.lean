/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Hypergraph
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Hypergraph Ramsey numbers at uniformity one

At uniformity one, colouring the one-element subsets of `Fin n` is colouring its points, and a set
is monochromatic in colour `k` exactly when all its points have colour `k`. The hypergraph Ramsey
property therefore becomes the pigeonhole principle with a separate demand for each colour, and
for finitely many colours with every demand positive the Ramsey number is `1 + ∑ₖ (f k - 1)`:
on that many points some colour `k` occurs at least `f k` times, while on fewer points the points
can be split into classes of at most `f k - 1` points of each colour `k`.

## Main results

* `TauCeti.hypergraphRamseyProp_one_uniformity_iff_forall_exists_le_card`: at uniformity one the
  property says that every colouring of the points gives some colour `k` at least `f k` points.
* `TauCeti.hypergraphRamseyProp_one_uniformity_iff`: for finitely many colours and positive
  demands, the property holds on `n` points exactly when `1 + ∑ₖ (f k - 1) ≤ n`.
* `TauCeti.hypergraphRamseyNumber_one_uniformity`: the Ramsey number is then `1 + ∑ₖ (f k - 1)`.

## References

* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, DS1, §1,
  for the hypergraph Ramsey numbers `R(k₁, …, kᵣ; m)`.
-/

public section

open Finset

namespace TauCeti

variable {K : Type*} {f : K → ℕ} {n : ℕ}

/-- At uniformity one the hypergraph Ramsey property is the pigeonhole property of colourings of
the points: every colouring of `Fin n` gives some colour `k` to at least `f k` points. -/
theorem hypergraphRamseyProp_one_uniformity_iff_forall_exists_le_card [DecidableEq K] :
    HypergraphRamseyProp 1 f n ↔ ∀ c : Fin n → K, ∃ k, f k ≤ #{x | c x = k} := by
  rw [hypergraphRamseyProp_iff_forall]
  constructor
  · intro h c
    -- A one-element subset gets the colour of its point, which is also its least element.
    obtain ⟨k, S, hS, hc⟩ :=
      h fun t ↦ c (t.val.min' (card_pos.1 (t.property.symm ▸ Nat.one_pos)))
    refine ⟨k, hS ▸ card_le_card fun x hx ↦ ?_⟩
    simpa using hc {x} (card_singleton x) (singleton_subset_iff.2 hx)
  · intro h d
    obtain ⟨k, hk⟩ := h fun x ↦ d ⟨{x}, card_singleton x⟩
    obtain ⟨S, hSsub, hS⟩ := exists_subset_card_eq hk
    refine ⟨k, S, hS, fun t ht htS ↦ ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 ht
    simpa using hSsub (htS (mem_singleton_self x))

/-- **The pigeonhole principle as a hypergraph Ramsey property.** For finitely many colours and
positive demands, every colouring of the points of `Fin n` gives some colour `k` at least `f k`
points exactly when `1 + ∑ₖ (f k - 1) ≤ n`. -/
theorem hypergraphRamseyProp_one_uniformity_iff [Fintype K] (hf : ∀ k, 0 < f k) :
    HypergraphRamseyProp 1 f n ↔ 1 + ∑ k, (f k - 1) ≤ n := by
  classical
  rw [hypergraphRamseyProp_one_uniformity_iff_forall_exists_le_card]
  constructor
  · intro h
    by_contra! hn
    -- Embed the points into the disjoint union of blocks of `f k - 1` points, one block for each
    -- colour `k`, and colour each point by its block.
    have hcard : n ≤ Fintype.card (Σ k, Fin (f k - 1)) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      omega
    let e : Fin n ↪ Σ k, Fin (f k - 1) :=
      (Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding
    obtain ⟨k, hk⟩ := h fun x ↦ (e x).1
    have hle : #{x | (e x).1 = k} ≤ f k - 1 :=
      calc #{x | (e x).1 = k} = #(({x | (e x).1 = k} : Finset (Fin n)).map e) := (card_map _).symm
        _ ≤ #(({k} : Finset K).sigma fun _ ↦ univ) := card_le_card fun p hp ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_map.1 hp
          simpa using hx
        _ = f k - 1 := by simp
    have := hf k
    omega
  · intro hn c
    have hlt : ∑ k, (f k - 1) < ∑ k, #{x | c x = k} := by
      rw [← card_eq_sum_card_fiberwise fun x _ ↦ mem_univ (c x), card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt hlt
    exact ⟨k, by omega⟩

/-- At uniformity one, for finitely many colours and positive demands, the hypergraph Ramsey
number is `1 + ∑ₖ (f k - 1)`. With no colours it is `1`. -/
theorem hypergraphRamseyNumber_one_uniformity [Fintype K] (hf : ∀ k, 0 < f k) :
    hypergraphRamseyNumber 1 f = 1 + ∑ k, (f k - 1) :=
  le_antisymm ((hypergraphRamseyProp_one_uniformity_iff hf).2 le_rfl).hypergraphRamseyNumber_le
    ((hypergraphRamseyProp_one_uniformity_iff hf).1
      (hypergraphRamseyProp_hypergraphRamseyNumber 1 f))

end TauCeti
