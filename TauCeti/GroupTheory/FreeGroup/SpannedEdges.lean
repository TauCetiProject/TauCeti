/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import TauCeti.GroupTheory.FreeGroup.StartsWith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Edges spanned by a finite subset of the Cayley tree of a free group

For a finite type `α`, the Cayley graph of `FreeGroup α` for left multiplication by the `2 |α|`
letters `mk [x]` is the `2 |α|`-regular tree: `g` and `mk [x] * g` are joined by an edge for every
letter `x`. A finite set `K` of vertices of a tree spans at most `|K| - 1` edges. Counted with
orientation, the edges inside `K` are the pairs `(x, c)` with `c ∈ K` and `mk [x]⁻¹ * c ∈ K`, that
is, the points of `mk [x] • K ∩ K` for each letter `x`, and each edge is counted twice, once for
each of its orientations. So

```text
∑ₓ |mk [x] • K ∩ K| ≤ 2 (|K| - 1).
```

The proof avoids graph theory: send each oriented edge inside `K` to its endpoint farther from
`1`, together with its orientation. Every vertex `c ≠ 1` has exactly one neighbour closer to `1`,
the one that cancels the first letter of its reduced word, so this map is injective; and an element
of `K` of least word length is the far endpoint of no edge inside `K`.

This is the combinatorial input to the expansion constant `(k - 1)/k` of the simple random walk on
the free group of rank `k`: of the `2k |K|` steps from the points of `K`, at least
`2k |K| - 2 (|K| - 1)` leave `K`.

## Main results

* `FreeGroup.norm_mk_singleton_mul_ne`: neighbours in the Cayley tree have different word lengths.
* `FreeGroup.eq_of_norm_mk_singleton_mul_lt`: a vertex has at most one neighbour closer to `1`.
* `FreeGroup.sum_card_mk_singleton_smul_inter_le`: a finite set `K` spans at most `|K| - 1` edges of
  the Cayley tree.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 (expansion of trees).
-/

public section

open Finset Pointwise

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Two neighbours `g` and `mk [x] * g` in the Cayley tree have different word lengths: one of them
is one letter longer than the other. -/
theorem norm_mk_singleton_mul_ne (x : α × Bool) (g : FreeGroup α) :
    norm (mk [x] * g) ≠ norm g := by
  rw [norm_mk_singleton_mul]
  split_ifs with h
  · have : 0 < norm g := by
      rw [norm, List.length_pos_iff]
      rintro h0
      simp [h0] at h
    omega
  · omega

/-- A vertex of the Cayley tree has at most one neighbour closer to `1`: at most one letter `x`
shortens `g` when multiplied on the left, the inverse of the first letter of `g`. -/
theorem eq_of_norm_mk_singleton_mul_lt {x y : α × Bool} {g : FreeGroup α}
    (hx : norm (mk [x] * g) < norm g) (hy : norm (mk [y] * g) < norm g) : x = y := by
  have h (z : α × Bool) (hz : norm (mk [z] * g) < norm g) : g ∈ startsWith (z.1, !z.2) :=
    mem_startsWith_iff_norm_inv_mul_lt.2 (by simpa only [inv_mk_singleton, Bool.not_not] using hz)
  have hxy := mem_startsWith_iff_head?_eq.1 (h x hx)
  rw [mem_startsWith_iff_head?_eq.1 (h y hy), Option.some_inj] at hxy
  simpa [Prod.ext_iff] using hxy.symm

/-- **A finite subset of the Cayley tree spans fewer edges than it has points.** For a finite set
`K` in the free group on a finite type, the oriented edges `(c, mk [x]⁻¹ * c)` of the Cayley tree
with both endpoints in `K`, which are the points of the sets `mk [x] • K ∩ K`, number at most
`2 (|K| - 1)`. -/
theorem sum_card_mk_singleton_smul_inter_le [Fintype α] (K : Finset (FreeGroup α)) :
    ∑ x : α × Bool, #(mk [x] • K ∩ K) ≤ 2 * (#K - 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  obtain ⟨m, hmK, hm⟩ := K.exists_min_image norm hK
  have hcard : #(K.erase m ×ˢ (univ : Finset Bool)) = 2 * (#K - 1) := by
    rw [card_product, card_erase_of_mem hmK, card_univ, Fintype.card_bool, mul_comm]
  rw [← card_sigma, ← hcard]
  -- Send the oriented edge from `(mk [x])⁻¹ * c` to `c` to its endpoint farther from `1`, flagged
  -- by whether that endpoint is `c`. The endpoints of an edge have different word lengths.
  have hne (x : α × Bool) (c : FreeGroup α) : norm c ≠ norm ((mk [x])⁻¹ * c) := by
    simpa only [mul_inv_cancel_left] using norm_mk_singleton_mul_ne x ((mk [x])⁻¹ * c)
  refine card_le_card_of_injOn (fun p ↦ if norm ((mk [p.1])⁻¹ * p.2) < norm p.2 then (p.2, true)
    else ((mk [p.1])⁻¹ * p.2, false)) ?_ ?_
  · -- An element `m` of `K` of least word length is the far endpoint of no edge inside `K`.
    rintro ⟨x, c⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_inter, Set.mem_inter_iff,
      mem_coe, true_and, ← inv_smul_mem_iff, smul_eq_mul] at hp
    have h1 := hm _ hp.1
    have h2 := hm _ hp.2
    have h3 := hne x c
    dsimp only
    split_ifs with hlt <;>
      simp only [mem_coe, mem_product, mem_erase, mem_univ, and_true, ne_eq, hp]
    · rintro rfl
      omega
    · rintro h
      rw [h] at h3 hlt
      omega
  · -- The far endpoint and the flag determine the letter: it cancels the first letter of the far
    -- endpoint, or of its inverse.
    rintro ⟨x, c⟩ - ⟨y, d⟩ - hxy
    dsimp only at hxy
    have hcx := hne x c
    have hdy := hne y d
    split_ifs at hxy with hx hy hy <;> simp only [Prod.mk.injEq, Bool.true_eq_false,
      Bool.false_eq_true, and_false, and_true] at hxy
    · subst hxy
      rw [inv_mk_singleton] at hx hy
      obtain rfl : x = y := by simpa [Prod.ext_iff] using eq_of_norm_mk_singleton_mul_lt hx hy
      rfl
    · have hx' : norm (mk [x] * ((mk [x])⁻¹ * c)) < norm ((mk [x])⁻¹ * c) := by
        rw [mul_inv_cancel_left]
        omega
      have hy' : norm (mk [y] * ((mk [y])⁻¹ * d)) < norm ((mk [y])⁻¹ * d) := by
        rw [mul_inv_cancel_left]
        omega
      rw [← hxy] at hy'
      obtain rfl := eq_of_norm_mk_singleton_mul_lt hx' hy'
      rw [mul_left_cancel hxy]

end FreeGroup
