/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Kneser.Dolnikov
import Mathlib.Order.Interval.Finset.Nat

/-!
# Colouring Kneser graphs

For `2k ≤ n + 1`, where `n = |α|`, the Kneser graph `KG(α, k)` can be properly coloured with
`n + 2 - 2k` colours. For `k = 0` this is trivial: `KG(α, 0)` has a single vertex and no edges.
For `k ≥ 1`, number the points of `α` as `0, …, n - 1` and colour a `k`-subset `S` by the least
number of a point of `S`, capped at `n + 1 - 2k`. Two `k`-subsets with the same colour below the
cap share the point with that number. Two with the cap as colour lie among the last `2k - 1`
points, which hold no two disjoint `k`-subsets.

For `k ≥ 1` no colouring with fewer colours exists, and so `KG(α, k)` has chromatic number
`n + 2 - 2k`: this is Kneser's conjecture, proved by Lovász. The lower bound follows from
Dol'nikov's theorem `TauCeti.dolnikov`. If `KG(α, k)` is `r`-colourable, then there are a set `Y`
of at most `r` points and a 2-colouring of the other points under which no `k`-subset avoiding
`Y` is monochromatic; each of the two colour classes outside `Y` then has fewer than `k` points,
so `n - r ≤ 2k - 2`.

For the Petersen graph `KG(5, 2)` the bound is `3 = 5 + 2 - 4`. A closed walk of length `5`
shows that two colours do not suffice, so `TauCeti.chromaticNumber_petersenGraph` computes its
chromatic number as `3`.

## Main results

* `TauCeti.colorable_kneserGraph`: for `2k ≤ |α| + 1`, `KG(α, k)` is
  `(|α| + 2 - 2k)`-colourable.
* `TauCeti.card_add_two_le_of_colorable_kneserGraph`: for `k ≥ 1`, an `r`-colourable `KG(α, k)`
  has `|α| + 2 ≤ r + 2k`.
* `TauCeti.chromaticNumber_kneserGraph`: Kneser's conjecture (Lovász's theorem), for `k ≥ 1` and
  `2k ≤ |α| + 1` the chromatic number of `KG(α, k)` is `|α| + 2 - 2k`.
* `TauCeti.chromaticNumber_petersenGraph`: the Petersen graph has chromatic number `3`.

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319-324.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671-691; arXiv:math/0103146, Lemmas 3.1 and 3.2 (pp. 4-5): the colouring by least
  elements, and the lower bound through the colourability defect.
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

/-- For `k ≥ 1`, no colouring of the Kneser graph `KG(α, k)` uses fewer than `|α| + 2 - 2k`
colours. This is the lower bound in Lovász's theorem, deduced from Dol'nikov's theorem: if
`KG(α, k)` is `r`-colourable, then removing some `r` points leaves a 2-colouring of the other
points with no monochromatic `k`-subset, so each colour class there has fewer than `k` points. -/
theorem card_add_two_le_of_colorable_kneserGraph (hk : 0 < k) {r : ℕ}
    (hr : (kneserGraph α k).Colorable r) : Fintype.card α + 2 ≤ r + 2 * k := by
  classical
  obtain ⟨Y, hY, c, hc⟩ := dolnikov (𝓕 := {s : Finset α | s.card = k})
    (fun S (hS : #S = k) => card_pos.1 (hS ▸ hk))
    (kneserGraph_eq_kneserGraphOf α k ▸ hr)
  -- outside `Y`, each colour class of `c` has fewer than `k` points
  have hlt (b : Bool) : #(Yᶜ.filter (c · = b)) < k := by
    by_contra! h
    obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq h
    obtain ⟨a, ha, a', ha', hne⟩ := hc S hSk
      (disjoint_left.2 fun x hx => mem_compl.1 (mem_filter.1 (hS hx)).1)
    exact hne ((mem_filter.1 (hS ha)).2.trans (mem_filter.1 (hS ha')).2.symm)
  have hsum := card_filter_add_card_filter_not (s := Yᶜ) (c · = true)
  simp only [Bool.not_eq_true, card_compl] at hsum
  have := hlt true
  have := hlt false
  omega

/-- **Kneser's conjecture** (Lovász's theorem). For `k ≥ 1` and `2k ≤ |α| + 1`, the Kneser graph
`KG(α, k)` has chromatic number `|α| + 2 - 2k`. -/
theorem chromaticNumber_kneserGraph (hk : 0 < k) (h : 2 * k ≤ Fintype.card α + 1) :
    (kneserGraph α k).chromaticNumber = (Fintype.card α + 2 - 2 * k : ℕ) := by
  have he : Fintype.card α + 2 - 2 * k = (Fintype.card α + 1 - 2 * k) + 1 := by omega
  rw [he, Nat.cast_add, Nat.cast_one, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨he ▸ colorable_kneserGraph h, fun hr => ?_⟩
  have := card_add_two_le_of_colorable_kneserGraph hk hr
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
