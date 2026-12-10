/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic

/-!
# Diameter of abelian Cayley graphs

In a commutative group the order of the steps of a walk does not matter. Every vertex of a
connected Cayley graph with symmetric connection set `S` and diameter `D` is therefore a
product `∏ s ^ c s` over `s ∈ S` with exponents at most `D`. Thus a finite such group has at
most `(D + 1) ^ #S` elements, giving a polynomial lower bound on the diameter. These estimates
are used in `TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Abelian` to rule out abelian
expander families of bounded degree.

Every statement has an additive counterpart for `SimpleGraph.addCayley`.

## Main results

* `TauCeti.card_le_diam_mulCayley_add_one_pow`: the cardinality bound `(D + 1) ^ #S`.
* `TauCeti.diam_mulCayley_ge`, `TauCeti.diam_addCayley_ge`: the diameter is at least
  `|G| ^ (1 / #S) - 1`.

## References

* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs: A Beginner's Guide*, Oxford
  University Press (2011), proof of Proposition 4.25, p. 104.
-/

public section

open SimpleGraph Finset
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Balls in abelian Cayley graphs grow polynomially.** A connected Cayley graph of a finite
commutative group with a symmetric connection set of `d` elements and diameter `D` has at most
`(D + 1) ^ d` vertices: every element is a product `∏ s ^ c s` over `S` with exponents at most
`D`. -/
@[to_additive card_le_diam_addCayley_add_one_pow /-- **Balls in abelian Cayley graphs grow
polynomially.** A connected additive Cayley graph of a finite commutative group with a symmetric
connection set of `d` elements and diameter `D` has at most `(D + 1) ^ d` vertices: every element
is a sum `∑ c s • s` over `S` with coefficients at most `D`. -/]
theorem card_le_diam_mulCayley_add_one_pow {S : Finset G} (hS : S⁻¹ = S)
    (hc : (mulCayley (S : Set G)).Connected) :
    Fintype.card G ≤ ((mulCayley (S : Set G)).diam + 1) ^ #S := by
  have hne : Nonempty G := hc.nonempty
  have hsurj : Function.Surjective fun c : S → Fin ((mulCayley (S : Set G)).diam + 1) ↦
      ∏ s : S, (s : G) ^ (c s : ℕ) := by
    intro x
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist 1 x
    obtain ⟨m, hm, hmc, rfl⟩ : ∃ m : Multiset G, (∀ s ∈ m, s ∈ S) ∧ m.card = p.length ∧
        x = 1 * m.prod := by
      obtain ⟨l, hl, hlc, h⟩ := exists_list_prod_of_walk_mulCayley
        (S := (S : Set G)) (by rw [← Finset.coe_inv, hS]) p
      exact ⟨l, by simpa using hl, by simpa using hlc, by simpa using h⟩
    have hle (s : G) : m.count s < (mulCayley (S : Set G)).diam + 1 :=
      Nat.lt_succ_of_le <| (Multiset.count_le_card s m).trans <| by
        rw [hmc, hp]
        exact dist_le_diam (connected_iff_ediam_ne_top.1 hc)
    refine ⟨fun s ↦ ⟨m.count (s : G), hle s⟩, ?_⟩
    rw [one_mul, Finset.prod_multiset_count_of_subset m S
      (fun s hs ↦ hm s (Multiset.mem_toFinset.1 hs))]
    exact (Finset.prod_coe_sort S fun s : G ↦ s ^ m.count s)
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- **Diameter of abelian Cayley graphs.** A connected Cayley graph of a finite commutative
group `G` with a symmetric connection set of `d` elements has diameter at least
`|G| ^ (1 / d) - 1`. -/
@[to_additive /-- **Diameter of abelian Cayley graphs.** A connected additive Cayley graph of a
finite commutative group `A` with a symmetric connection set of `d` elements has diameter at
least `|A| ^ (1 / d) - 1`. -/]
theorem diam_mulCayley_ge {S : Finset G} (hS : S⁻¹ = S)
    (hc : (mulCayley (S : Set G)).Connected) :
    (Fintype.card G : ℝ) ^ (1 / (#S : ℝ)) - 1 ≤ (mulCayley (S : Set G)).diam := by
  rcases Nat.eq_zero_or_pos #S with h0 | h0
  · simp [h0]
  have h := card_le_diam_mulCayley_add_one_pow hS hc
  have h' : (Fintype.card G : ℝ) ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #S := by
    exact_mod_cast h
  rw [sub_le_iff_le_add, one_div]
  calc (Fintype.card G : ℝ) ^ ((#S : ℝ)⁻¹)
      ≤ ((((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #S) ^ ((#S : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h' (by positivity)
    _ = (mulCayley (S : Set G)).diam + 1 := Real.pow_rpow_inv_natCast (by positivity) h0.ne'

end TauCeti
