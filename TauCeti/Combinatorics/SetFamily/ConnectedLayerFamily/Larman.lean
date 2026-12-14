/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# The Larman–Barnette bound for connected layer families

A connected layer family of rank `d` and length `N` on `n` points has `2N ≤ (n - 1) 2^d`
(`TauCeti.IsConnectedLayerFamily.two_mul_length_le`). This is the abstract form, due to
Eisenbrand, Hähnle, Razborov and Rothvoß, of the bounds of Larman and Barnette on the diameter of
a polytope graph.

The proof is by induction on `d`, after Santos. For `d ≤ 1` it is the bound `N + 1 ≤ C(n, d)`.
For `d ≥ 2`, the layers are cut into consecutive blocks: the first block ends at the last layer
`t` meeting the union `U₀` of the members of `L 0`. An element `e` of `U₀` lying in a member of
`L t` lies in a member of every layer up to `t`, so the link at `e` bounds the length `t` of the
block by induction on `d`. The remaining layers form a family on a ground set in which the
elements of the first block can only occur in the members of `L (t + 1)`, so that every element
lies in at most two blocks. The bookkeeping is done by induction on `N`, through the stronger
bound `2 (N + 1) + 2^d + |U₀| 2^(d - 1) ≤ 2 n 2^(d - 1) + 2`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), arXiv:1307.5900, Lemma 3.13, Theorem 3.14 and §3.4.
* D. G. Larman, *Paths on polytopes*, Proc. London Math. Soc. 20 (1970).
* D. Barnette, *An upper bound for the diameter of a polytope*, Discrete Math. 10 (1974), 9–13.
-/

public section

namespace TauCeti

open Finset

variable {α : Type*} {V : Finset α} {d N : ℕ} {L : ℕ → Finset (Finset α)}

namespace IsConnectedLayerFamily

/-- In a connected layer family of positive rank there is a last layer `L t` meeting the union of
the members of `L 0`: an element of a member of `L 0` lies in a member of `L t`, and no element of
a member of `L 0` lies in a member of a later layer. -/
private theorem exists_last_layer_meeting_first [DecidableEq α]
    (hL : IsConnectedLayerFamily V d N L)
    (hd : 0 < d) :
    ∃ t ≤ N, (∃ C ∈ L t, ∃ x ∈ C, x ∈ (L 0).biUnion id) ∧
      ∀ j, t < j → j ≤ N → ∀ C ∈ L j, ∀ x ∈ C, x ∉ (L 0).biUnion id := by
  set P := fun t ↦ ∃ C ∈ L t, ∃ x ∈ C, x ∈ (L 0).biUnion id
  have hP0 : P 0 := by
    obtain ⟨A, hA⟩ := hL.layer_nonempty 0 (Nat.zero_le N)
    obtain ⟨x, hx⟩ := card_pos.1 ((hL.card_eq (Nat.zero_le N) hA).symm ▸ hd)
    exact ⟨A, hA, x, hx, mem_biUnion.2 ⟨A, hA, hx⟩⟩
  classical
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_le N, Nat.findGreatest_spec (Nat.zero_le N) hP0,
    fun j htj hjN C hC x hx hx0 ↦ ?_⟩
  exact Nat.findGreatest_is_greatest htj hjN ⟨C, hC, x, hx, hx0⟩

end IsConnectedLayerFamily

/-- The elements appearing in layers zero through `t`. -/
private def blockUnion [DecidableEq α] (L : ℕ → Finset (Finset α)) (t : ℕ) : Finset α :=
  (range (t + 1)).biUnion fun i ↦ (L i).biUnion id

private theorem subset_blockUnion [DecidableEq α] {t : ℕ} (i : ℕ) (hi : i ≤ t)
    (B : Finset α) (hB : B ∈ L i) : B ⊆ blockUnion L t := fun _ hx ↦
  mem_biUnion.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), mem_biUnion.2 ⟨B, hB, hx⟩⟩

/-- The first block of a connected layer family of rank `m + 2`, the layers up to `t`, where an
element `e` lies in a member of `L 0` and in a member of `L t`: the link at `e` bounds its length
by induction on the rank, `2 t + 2^(m + 2) ≤ |U₁| 2^(m + 1)` for the union `U₁` of its members. -/
private theorem two_mul_add_le_card_mul [DecidableEq α] {m : ℕ}
    (ih : ∀ (V : Finset α) (N : ℕ) (L : ℕ → Finset (Finset α)),
      IsConnectedLayerFamily V (m + 1) N L → 2 * N ≤ (V.card - 1) * 2 ^ (m + 1))
    (hL : IsConnectedLayerFamily V (m + 2) N L) {t : ℕ} (ht : t ≤ N) {e : α}
    (he₀ : ∃ A ∈ L 0, e ∈ A) (het : ∃ C ∈ L t, e ∈ C) :
    2 * t + 2 * 2 ^ (m + 1) ≤
      (blockUnion L t).card * 2 ^ (m + 1) := by
  set U₁ := blockUnion L t
  have he (i : ℕ) (hi : i ≤ t) : ∃ B ∈ L i, e ∈ B :=
    hL.exists_mem_of_le (Nat.zero_le i) hi ht he₀ het
  have hlink := ih _ _ _ (((hL.of_le ht).of_subset subset_blockUnion).layerLink he)
  obtain ⟨A, hA, heA⟩ := he₀
  have hA₁ := subset_blockUnion 0 (Nat.zero_le t) A hA
  have hcard : m + 2 ≤ U₁.card := (hL.card_eq (Nat.zero_le N) hA) ▸ card_le_card hA₁
  rw [card_erase_of_mem (hA₁ heA)] at hlink
  obtain ⟨c, hc⟩ : ∃ c, U₁.card = c + 2 := ⟨U₁.card - 2, by omega⟩
  rw [hc, show c + 2 - 1 - 1 = c by omega] at hlink
  rw [hc, Nat.add_mul c]
  exact Nat.add_le_add_right hlink _

/-- The stronger bound behind the Larman–Barnette bound, for rank `m + 2` and assuming it for rank
`m + 1`: `2 (N + 1) + 2^(m + 2) + |U₀| 2^(m + 1) ≤ 2 n 2^(m + 1) + 2`, where `U₀` is the union of
the members of `L 0`. -/
private theorem two_mul_length_add_le [DecidableEq α] {m : ℕ}
    (ih : ∀ (V : Finset α) (N : ℕ) (L : ℕ → Finset (Finset α)),
      IsConnectedLayerFamily V (m + 1) N L → 2 * N ≤ (V.card - 1) * 2 ^ (m + 1))
    (N : ℕ) : ∀ (V : Finset α) (L : ℕ → Finset (Finset α)),
      IsConnectedLayerFamily V (m + 2) N L →
      2 * (N + 1) + 2 * 2 ^ (m + 1) + ((L 0).biUnion id).card * 2 ^ (m + 1) ≤
        2 * V.card * 2 ^ (m + 1) + 2 := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro V L hL
  obtain ⟨t, ht, ⟨C, hC, e, heC, he₀⟩, hmax⟩ := hL.exists_last_layer_meeting_first (by omega)
  obtain ⟨A, hA, heA⟩ := mem_biUnion.1 he₀
  have hb := two_mul_add_le_card_mul ih hL ht ⟨A, hA, heA⟩ ⟨C, hC, heC⟩
  set a := 2 ^ (m + 1)
  set U₀ := (L 0).biUnion id
  set U₁ := blockUnion L t
  have hU₁ : U₁ ⊆ V := biUnion_subset.2 fun i hi ↦ biUnion_subset.2 fun B hB ↦
    hL.subset_ground (by have := mem_range.1 hi; omega) hB
  have hU₀ : U₀ ⊆ U₁ := biUnion_subset.2 (subset_blockUnion 0 (Nat.zero_le t))
  have h₀ := card_le_card (hU₀.trans hU₁)
  have h₁ := card_le_card hU₁
  rcases ht.eq_or_lt with rfl | htN
  · linarith only [hb, Nat.mul_le_mul_right a h₀, Nat.mul_le_mul_right a h₁]
  -- the remaining layers live on the elements outside the first block and those of `L (t + 1)`
  set U₀' := (L (t + 1)).biUnion id
  set V' := (V \ U₁) ∪ (U₀' ∩ U₁)
  have hrest := (hL.shift htN).of_subset (W := V') fun i hi B hB x hx ↦ by
    by_cases hx₁ : x ∈ U₁
    · obtain ⟨p, hp, hpx⟩ := mem_biUnion.1 hx₁
      obtain ⟨D, hD, hxD⟩ := hL.exists_mem_of_le (i := p) (j := t + 1) (k := t + 1 + i)
        (by have := mem_range.1 hp; omega)
        (Nat.le_add_right _ i) (by omega) (by simpa using hpx) ⟨B, hB, hx⟩
      exact mem_union_right _ (mem_inter.2 ⟨mem_biUnion.2 ⟨D, hD, hxD⟩, hx₁⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hL.subset_ground (by omega) hB hx, hx₁⟩)
  have hIH : 2 * (N - (t + 1) + 1) + 2 * a + U₀'.card * a ≤ 2 * V'.card * a + 2 :=
    IH (N - (t + 1)) (by omega) V' _ hrest
  -- counting: no element of `U₀` lies in `U₀'`, and `V'` has at most `n - |U₁| + |U₀' ∩ U₁|`
  -- elements
  have hdisj : Disjoint U₀ (U₀' ∩ U₁) := disjoint_left.2 fun x hx₀ hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_biUnion.1 (mem_inter.1 hx).1
    exact hmax (t + 1) (Nat.lt_succ_self t) htN D hD x hxD hx₀
  have hc₁ : U₀.card + (U₀' ∩ U₁).card ≤ U₁.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hU₀ inter_subset_right)
  have hc₂ : (U₀' ∩ U₁).card ≤ U₀'.card := card_le_card inter_subset_left
  have hc₃ : V'.card + U₁.card ≤ V.card + (U₀' ∩ U₁).card := by
    have : V'.card ≤ (V \ U₁).card + (U₀' ∩ U₁).card := card_union_le _ _
    have := card_sdiff_add_card_eq_card hU₁
    omega
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hN : N = t + 1 + (N - (t + 1)) := by omega
  rw [hN]
  linarith only [hb, hIH, ha, Nat.mul_le_mul_right a hc₁, Nat.mul_le_mul_right a hc₂,
    Nat.mul_le_mul_right a hc₃]

namespace IsConnectedLayerFamily

/-- **The Larman–Barnette bound.** A connected layer family of rank `d` and length `N` on `n`
points has `2 N ≤ (n − 1) 2 ^ d`, that is `N ≤ (n − 1) 2 ^ (d − 1)` when `d ≥ 1`. -/
theorem two_mul_length_le (hL : IsConnectedLayerFamily V d N L) :
    2 * N ≤ (V.card - 1) * 2 ^ d := by
  classical
  induction d using Nat.strong_induction_on generalizing V N L with
  | _ d ih =>
  rcases d with _ | _ | m
  · have := hL.length_add_one_le_choose
    rw [Nat.choose_zero_right] at this
    omega
  · have := hL.length_add_one_le_choose
    rw [Nat.choose_one_right] at this
    omega
  · have h := two_mul_length_add_le (fun V N L hL ↦ ih (m + 1) (by omega) hL) N V L hL
    rw [pow_succ, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (m + 1)) 2,
      ← Nat.mul_assoc, Nat.mul_comm V.card 2]
    omega

end IsConnectedLayerFamily

end TauCeti
