/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Order.Interval.Finset.Nat

/-!
# Colouring Kneser graphs

For `2k ≤ n + 1`, where `n = |α|`, the Kneser graph `KG(α, k)` can be properly coloured with
`n + 2 - 2k` colours. For `k = 0` this is trivial: `KG(α, 0)` has a single vertex and no edges.
For `k ≥ 1`, number the points of `α` as `0, …, n - 1` and colour a `k`-subset `S` by the least
number of a point of `S`, capped at `n + 1 - 2k`. Two `k`-subsets with the same colour below the
cap share the point with that number. Two with the cap as colour lie among the last `2k - 1`
points, which hold no two disjoint `k`-subsets. For `k ≥ 1`, Lovász's theorem says that no
colouring with fewer colours exists; the upper bound proved here is its elementary half.

For the Petersen graph `KG(5, 2)` the bound is `3 = 5 + 2 - 4`. A closed walk of length `5`
shows that two colours do not suffice, so `TauCeti.chromaticNumber_petersenGraph` computes its
chromatic number as `3`.

## Main results

* `TauCeti.colorable_kneserGraph`: for `2k ≤ |α| + 1`, `KG(α, k)` is
  `(|α| + 2 - 2k)`-colourable.
* `TauCeti.chromaticNumber_petersenGraph`: the Petersen graph has chromatic number `3`.

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319-324.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671-691; arXiv:math/0103146, Lemma 3.1 (the colouring by least elements).
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] {k : ℕ}

/-- For `2k ≤ |α| + 1`, the Kneser graph `KG(α, k)` is `(|α| + 2 - 2k)`-colourable. -/
theorem colorable_kneserGraph (hk : 2 * k ≤ Fintype.card α + 1) :
    (kneserGraph α k).Colorable (Fintype.card α + 2 - 2 * k) := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · rw [kneserGraph_zero]
    exact (colorable_one_iff.2 rfl).mono (by omega)
  classical
  set n := Fintype.card α
  set e := Fintype.equivFin α
  -- The number of a point, capped at `n + 1 - 2k`.
  obtain ⟨g, hg⟩ : ∃ g : α → ℕ, ∀ a, g a = min (e a : ℕ) (n + 1 - 2 * k) := ⟨_, fun _ => rfl⟩
  have hne (S : {s : Finset α | s.card = k}) : (S : Finset α).Nonempty :=
    card_pos.1 (S.property.symm ▸ hk0)
  -- The colour of `S`: the least capped number of a point of `S`.
  obtain ⟨c, hc⟩ : ∃ c : {s : Finset α | s.card = k} → ℕ,
      ∀ S, c S = (S : Finset α).inf' (hne S) g := ⟨_, fun _ => rfl⟩
  have hc_le (S : {s : Finset α | s.card = k}) : c S ≤ n + 1 - 2 * k := by
    obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (hne S) g
    rw [hc, ha, hg]
    exact min_le_right _ _
  refine ⟨Coloring.mk (fun S => ⟨c S, by have := hc_le S; omega⟩) ?_⟩
  intro S T hST hcST
  have hST' : Disjoint (S : Finset α) T := (kneserGraph_adj_iff_disjoint hk0).1 hST
  have hcST' : c S = c T := Fin.mk.inj_iff.1 hcST
  rcases Nat.lt_or_ge (c S) (n + 1 - 2 * k) with hlt | hge
  · -- Below the cap, `S` and `T` both contain the point numbered `c S`.
    obtain ⟨a, ha, hca⟩ := exists_mem_eq_inf' (hne S) g
    obtain ⟨b, hb, hcb⟩ := exists_mem_eq_inf' (hne T) g
    rw [← hc] at hca hcb
    rw [hca, hg] at hlt
    rw [hca, hcb, hg, hg] at hcST'
    have hab : e a = e b := Fin.ext (by omega)
    exact disjoint_left.1 hST' ha (e.injective hab ▸ hb)
  · -- At the cap, `S ∪ T` lies among the `2k - 1` points numbered from `n + 1 - 2k` on.
    have hmem (U : {s : Finset α | s.card = k}) (hU : n + 1 - 2 * k ≤ c U) (a : α)
        (ha : a ∈ (U : Finset α)) : n + 1 - 2 * k ≤ e a := by
      have := (hc U ▸ hU).trans (inf'_le g ha)
      rw [hg] at this
      omega
    have hsub : ((S : Finset α) ∪ T).image (fun a => (e a : ℕ)) ⊆ Ico (n + 1 - 2 * k) n := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
      rcases mem_union.1 ha with ha | ha
      · exact mem_Ico.2 ⟨hmem S hge a ha, (e a).isLt⟩
      · exact mem_Ico.2 ⟨hmem T (hcST' ▸ hge) a ha, (e a).isLt⟩
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ fun a b h => e.injective (Fin.ext h),
      card_union_of_disjoint hST', S.property, T.property, Nat.card_Ico] at hcard
    omega

/-- The Petersen graph `KG(5, 2)` has chromatic number `3`. -/
theorem chromaticNumber_petersenGraph : petersenGraph.chromaticNumber = 3 := by
  have h3 : petersenGraph.chromaticNumber ≤ 3 := by
    simpa using (colorable_kneserGraph (α := Fin 5) (k := 2) (by simp)).chromaticNumber_le
  refine h3.antisymm ?_
  let p : petersenGraph.Walk ⟨{0, 1}, rfl⟩ ⟨{0, 1}, rfl⟩ :=
    .cons (v := ⟨{2, 3}, rfl⟩) (by decide) <|
    .cons (v := ⟨{0, 4}, rfl⟩) (by decide) <|
    .cons (v := ⟨{1, 2}, rfl⟩) (by decide) <|
    .cons (v := ⟨{3, 4}, rfl⟩) (by decide) <|
    .cons (by decide) .nil
  exact p.three_le_chromaticNumber_of_odd_loop (by decide)

end TauCeti
