/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.Density
public import TauCeti.Combinatorics.Hypergraph.Polyad.Subpolyad
import Mathlib.Tactic.Linarith

/-!
# Top regularity over polyads

A coloring `H` of the unordered triples is `(δ, r)`-top-regular over a polyad `P` when, for every
top color `c` and every union of at most `r` subpolyads of `P` carrying at least a `δ`-fraction of
the support of `P`, the relative density of `c` on that union is within `δ` of its relative density
over `P`. Subpolyads select arbitrary subgraphs of the three pair graphs of `P`, so this is the
rank-`r` test surface of Rödl–Schacht and Nagle–Rödl–Schacht; rank one is the disc-regular case.
Each top color is controlled separately.

The weaker vertex-box condition `IsVertexBoxRegularOverPolyad` only tests restrictions of the
three vertex cells, keeping the full pair graphs. It follows from top regularity at any positive
rank.

Top regularity passes to smaller polyads. If the three pair graphs of a polyad `P'`, possibly over
another skeleton such as a refinement of the skeleton of `P`, lie in those of `P`, then every
subpolyad of `P'` is a subpolyad of `P` with the same support. Hence a large `P'` inherits the
relative densities of `P` up to `δ`, and the slicing lemma makes `H` top-regular over `P'` with a
parameter worsened by a factor depending only on the relative size of `P'`.

## Main definitions

* `TauCeti.Colored3Graph.IsTopRegularOverPolyad`: `(δ, r)`-regularity over a polyad.
* `TauCeti.Colored3Graph.IsVertexBoxRegularOverPolyad`: regularity on vertex-box restrictions.

## Main results

* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.abs_relDensityOn_sub_le`: the test applies to
  every family of at most `r` subpolyads, indexed by any finite type.
* `Colored3Graph.IsTopRegularOverPolyad.abs_relDensityOn_unionSupport_sub_mul_card_le_of_card_le`:
  the count-scaled form of the test, valid also below the size threshold.
* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.of_rank_le`: regularity at a higher rank implies
  regularity at every lower rank.
* `TauCeti.Colored3Graph.isTopRegularOverPolyad_one_iff`: at rank one the condition tests single
  subpolyads.
* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.nonneg`: the parameter of a top-regular coloring
  is nonnegative.
* `TauCeti.Colored3Graph.isTopRegularOverPolyad_of_abs_relDensityOn_sub_mul_card_le`: common
  count-to-density reduction for `(δ, r)`-top regularity from a count-scaled discrepancy budget.
* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.abs_relativeDensity_sub_le`: a large polyad with
  smaller pair graphs inherits the relative densities up to `δ`.
* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.of_pairSupport_subset`: the slicing lemma; top
  regularity passes to every polyad with smaller pair graphs and at least an `α`-fraction of the
  support, with parameter `max (2δ) (δ / α)`.
* `TauCeti.Colored3Graph.IsTopRegularOverPolyad.isVertexBoxRegularOverPolyad`: top regularity at a
  positive rank implies vertex-box regularity.
* `TauCeti.Colored3Graph.isTopRegularOverPolyad_const`: a constant coloring is top-regular over
  every polyad, at every rank and every positive parameter.
* `TauCeti.Colored3Graph.isTopRegularOverPolyad_of_card_support_le_one`: every coloring is
  top-regular over any polyad of support cardinality at most `1`, at every rank and positive
  parameter.

## References

* J. Komlós and M. Simonovits, *Szemerédi's regularity lemma and its applications in graph
  theory*, in Combinatorics, Paul Erdős is Eighty, Vol. 2 (1996), Fact 1.5 (the graph slicing
  lemma, whose argument the hypergraph slicing lemma follows).
* V. Rödl and M. Schacht, *Regular partitions of hypergraphs: regularity lemmas*,
  Combin. Probab. Comput. 16 (2007).
* B. Nagle, V. Rödl and M. Schacht, *The counting lemma for regular k-uniform hypergraphs*,
  Random Structures Algorithms 28 (2006).
-/

public section

open Finset

namespace TauCeti

variable {κ κ₂ V : Type*} [Fintype V] [DecidableEq V] {S : PairSkeleton3 κ₂ V} {P : Polyad3 S}

namespace Colored3Graph

open Subpolyad3

variable [DecidableEq κ] {H : Colored3Graph κ V} {δ δ' : ℝ} {r r' : ℕ}

variable (H P) in
/-- `H` is `(δ, r)`-top-regular over the polyad `P` when, for every top color `c` and every
family of `r` subpolyads of `P` whose union support has at least `δ` times the size of the
support of `P`, the relative density of `c` on that union is within `δ` of the relative density
of `c` over `P`. Members of the family may repeat, so this tests unions of at most `r`
subpolyads. -/
def IsTopRegularOverPolyad (δ : ℝ) (r : ℕ) : Prop :=
  ∀ (c : κ) (Q : Fin r → Subpolyad3 P), δ * #P.support ≤ #(unionSupport Q) →
    |(H.relDensityOn c (unionSupport Q) : ℝ) - H.relativeDensity c P| ≤ δ

/-- Unfolded form of `Colored3Graph.IsTopRegularOverPolyad`. -/
theorem isTopRegularOverPolyad_iff : H.IsTopRegularOverPolyad P δ r ↔
    ∀ (c : κ) (Q : Fin r → Subpolyad3 P), δ * #P.support ≤ #(unionSupport Q) →
      |(H.relDensityOn c (unionSupport Q) : ℝ) - H.relativeDensity c P| ≤ δ :=
  Iff.rfl

variable (H r) in
/-- Every polyad over `S` that is not `(δ, r)`-top-regular has `r` subpolyads whose union carries
at least a `δ`-proportion of its support and whose relative density in some top color deviates
from that of the polyad by at least `δ`. -/
theorem exists_subpolyads_witnessing_irregularity (S : PairSkeleton3 κ₂ V) :
    ∃ Q : (P : Polyad3 S) → Fin r → Subpolyad3 P, ∀ P : Polyad3 S,
      ¬H.IsTopRegularOverPolyad P δ r → ∃ c,
        δ * #P.support ≤ #(unionSupport (Q P)) ∧
          δ ≤ |(H.relDensityOn c (unionSupport (Q P)) : ℝ) - H.relativeDensity c P| := by
  classical
  have hw (P : Polyad3 S) : ∃ Q : Fin r → Subpolyad3 P, ¬H.IsTopRegularOverPolyad P δ r →
      ∃ c, δ * #P.support ≤ #(unionSupport Q) ∧
        δ ≤ |(H.relDensityOn c (unionSupport Q) : ℝ) - H.relativeDensity c P| := by
    by_cases hP : H.IsTopRegularOverPolyad P δ r
    · exact ⟨fun _ ↦ ofSubcells P ∅ ∅ ∅, fun h ↦ (h hP).elim⟩
    · simp only [isTopRegularOverPolyad_iff, not_forall, not_le] at hP
      obtain ⟨c, Q, hQ, hdev⟩ := hP
      exact ⟨Q, fun _ ↦ ⟨c, hQ, hdev.le⟩⟩
  choose Q hQ using hw
  exact ⟨Q, hQ⟩

/-- **The rank-`r` test.** A `(δ, r)`-top-regular coloring passes the test on the union of any
family of at most `r` subpolyads, indexed by an arbitrary finite type. -/
theorem IsTopRegularOverPolyad.abs_relDensityOn_sub_le (h : H.IsTopRegularOverPolyad P δ r)
    (c : κ) {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ r) (Q : ι → Subpolyad3 P)
    (hQ : δ * #P.support ≤ #(unionSupport Q)) :
    |(H.relDensityOn c (unionSupport Q) : ℝ) - H.relativeDensity c P| ≤ δ := by
  obtain ⟨Q', hQ'⟩ := exists_unionSupport_eq_of_card_le Q hι
  rw [← hQ'] at hQ ⊢
  exact h c Q' hQ

/-- Top regularity at a rank implies top regularity at every lower rank. -/
theorem IsTopRegularOverPolyad.of_rank_le (h : H.IsTopRegularOverPolyad P δ r') (hr : r ≤ r') :
    H.IsTopRegularOverPolyad P δ r :=
  fun c Q hQ ↦ h.abs_relDensityOn_sub_le c (by simpa using hr) Q hQ

/-- Top regularity is monotone in its parameter. -/
theorem IsTopRegularOverPolyad.mono (h : H.IsTopRegularOverPolyad P δ r) (hδ : δ ≤ δ') :
    H.IsTopRegularOverPolyad P δ' r :=
  fun c Q hQ ↦ (h c Q ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hQ)).trans hδ

/-- At rank one, top regularity tests single subpolyads. -/
theorem isTopRegularOverPolyad_one_iff : H.IsTopRegularOverPolyad P δ 1 ↔
    ∀ (c : κ) (Q : Subpolyad3 P), δ * #P.support ≤ #Q.support →
      |(H.relDensityOn c Q.support : ℝ) - H.relativeDensity c P| ≤ δ := by
  refine ⟨fun h c Q hQ ↦ ?_, fun h c Q hQ ↦ ?_⟩
  · simpa using h c (fun _ ↦ Q) (by simpa using hQ)
  · rw [unionSupport_unique] at hQ ⊢
    exact h c _ hQ

variable (H P r) in
/-- Every coloring is top-regular once `1 ≤ δ`, since relative densities lie in `[0, 1]`. -/
theorem isTopRegularOverPolyad_of_one_le (hδ : 1 ≤ δ) : H.IsTopRegularOverPolyad P δ r := by
  intro c Q _
  exact (H.abs_relDensityOn_sub_relativeDensity_le_one H c _ P).trans hδ

/-- Top regularity over a polyad forces a nonnegative parameter when the top palette is
nonempty: for a negative parameter, every family passes the size threshold. -/
theorem IsTopRegularOverPolyad.nonneg [Nonempty κ] (h : H.IsTopRegularOverPolyad P δ r) :
    0 ≤ δ := by
  by_contra! hδ
  have hQ : δ * #P.support ≤ #(unionSupport fun _ : Fin r ↦ ofSubcells P ∅ ∅ ∅) :=
    (mul_nonpos_of_nonpos_of_nonneg hδ.le (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  exact (abs_nonneg _).not_gt ((h (Classical.arbitrary κ) _ hQ).trans_lt hδ)

variable (H) in
/-- **Count-to-density reduction for top regularity.** If `0 < δ`, `ε ≤ δ²`, and whenever `δ < 1`
and `P.support.Nonempty` the count-scaled discrepancy of each top color `c` on `unionSupport U` is
at most `ε * #P.support` for every family of `r` subpolyads of `P` whose union support has
cardinality at least `δ * #P.support`, then `H` is `(δ, r)`-top-regular over `P`. -/
theorem isTopRegularOverPolyad_of_abs_relDensityOn_sub_mul_card_le {ε : ℝ}
    (hδ : 0 < δ) (hεδ : ε ≤ δ ^ 2)
    (hcount : δ < 1 → P.support.Nonempty → ∀ (c : κ) (U : Fin r → Subpolyad3 P),
      δ * #P.support ≤ #(unionSupport U) →
      |(H.relDensityOn c (unionSupport U) : ℝ) - H.relativeDensity c P| * #(unionSupport U) ≤
        ε * #P.support) :
    H.IsTopRegularOverPolyad P δ r := by
  obtain hδ₁ | hδ₁ := le_or_gt 1 δ
  · exact isTopRegularOverPolyad_of_one_le (H := H) (P := P) (r := r) hδ₁
  rw [isTopRegularOverPolyad_iff]
  intro c U hU
  set W := unionSupport U
  obtain hW | hW := (Nat.cast_nonneg (α := ℝ) #W).eq_or_lt
  · have hW' : W = ∅ := card_eq_zero.1 (by exact_mod_cast hW.symm)
    have hP' : P.support = ∅ := by
      have := nonpos_of_mul_nonpos_right (hU.trans hW.symm.le) hδ
      exact card_eq_zero.1 (by exact_mod_cast this.antisymm (Nat.cast_nonneg _))
    rw [hW', relDensityOn_empty, H.relativeDensity_of_support_eq_empty c hP']
    simpa using hδ.le
  have hPne : P.support.Nonempty :=
    card_pos.1 (Nat.cast_pos.1 (hW.trans_le (Nat.cast_le.2 (card_le_card (unionSupport_subset U)))))
  have hPpos : (0 : ℝ) < #P.support := Nat.cast_pos.2 hPne.card_pos
  refine le_of_mul_le_mul_right ?_ hW
  calc |(H.relDensityOn c W : ℝ) - H.relativeDensity c P| * #W
      ≤ ε * #P.support := hcount hδ₁ hPne c U hU
    _ ≤ δ ^ 2 * #P.support := mul_le_mul_of_nonneg_right hεδ hPpos.le
    _ = δ * (δ * #P.support) := by rw [sq, mul_assoc]
    _ ≤ δ * #W := mul_le_mul_of_nonneg_left hU hδ.le

/-- **Count-scaled rank-`r` test.** A `(δ, r)`-top-regular coloring bounds the count-scaled
discrepancy of each top color on the union of any family of at most `r` subpolyads by `δ |P|`.
Unlike the test itself, this also covers unions below the size threshold. -/
theorem IsTopRegularOverPolyad.abs_relDensityOn_unionSupport_sub_mul_card_le_of_card_le
    (h : H.IsTopRegularOverPolyad P δ r) (c : κ) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ r) (Q : ι → Subpolyad3 P) :
    |(H.relDensityOn c (unionSupport Q) : ℝ) - H.relativeDensity c P| * #(unionSupport Q) ≤
      δ * #P.support := by
  have : Nonempty κ := ⟨c⟩
  have hδ := h.nonneg
  by_cases hQ : δ * #P.support ≤ (#(unionSupport Q) : ℝ)
  · calc _ ≤ δ * #(unionSupport Q) := by
          gcongr
          exact h.abs_relDensityOn_sub_le c hι Q hQ
      _ ≤ _ := by gcongr; exact unionSupport_subset Q
  · calc _ ≤ 1 * (#(unionSupport Q) : ℝ) := by
          gcongr; exact H.abs_relDensityOn_sub_relativeDensity_le_one H c _ P
      _ ≤ _ := by simpa using (lt_of_not_ge hQ).le

section inclusion

variable {κ₂' : Type*} {S' : PairSkeleton3 κ₂' V} {P' : Polyad3 S'}
  (h₀₁ : P'.pairSupport₀₁ ⊆ P.pairSupport₀₁) (h₀₂ : P'.pairSupport₀₂ ⊆ P.pairSupport₀₂)
  (h₁₂ : P'.pairSupport₁₂ ⊆ P.pairSupport₁₂)
include h₀₁ h₀₂ h₁₂

/-- **Density inheritance.** If `H` is top-regular over `P` at a positive rank, then over every
polyad `P'` whose pair graphs lie in those of `P` and whose support passes the size threshold,
each top color has relative density within `δ` of its relative density over `P`. The polyad
`P'` may live over a different skeleton, for instance one refining the skeleton of `P`. -/
theorem IsTopRegularOverPolyad.abs_relativeDensity_sub_le (h : H.IsTopRegularOverPolyad P δ r)
    (hr : 1 ≤ r) (hP' : δ * #P.support ≤ #P'.support) (c : κ) :
    |(H.relativeDensity c P' : ℝ) - H.relativeDensity c P| ≤ δ := by
  have hQ := support_inclusion h₀₁ h₀₂ h₁₂ (ofSubcells P' P'.c₀ P'.c₁ P'.c₂)
  rw [support_ofSubcells_cells] at hQ
  have := isTopRegularOverPolyad_one_iff.1 (h.of_rank_le hr) c _ (hQ ▸ hP')
  rwa [hQ, ← relativeDensity_def] at this

/-- **Slicing lemma.** If `H` is `(δ, r)`-top-regular over `P` at a positive rank, then it is
`(max (2δ) (δ / α), r)`-top-regular over every polyad `P'` whose pair graphs lie in those of `P`
and whose support is at least an `α`-fraction of the support of `P`. The polyad `P'` may live
over a different skeleton, so this is how top regularity passes to a refined lower skeleton. -/
theorem IsTopRegularOverPolyad.of_pairSupport_subset (h : H.IsTopRegularOverPolyad P δ r)
    (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α) (hP' : α * #P.support ≤ #P'.support) :
    H.IsTopRegularOverPolyad P' (max (2 * δ) (δ / α)) r := by
  intro c Q hQ
  have hδ : 0 ≤ δ := haveI : Nonempty κ := ⟨c⟩; h.nonneg
  obtain hαδ | hδα := lt_or_ge α δ
  · exact isTopRegularOverPolyad_of_one_le (H := H) (P := P') (r := r)
      (le_max_of_le_right ((one_lt_div hα).2 hαδ).le) c Q hQ
  -- The included family passes the original size threshold over `P`.
  have hU : δ * #P.support ≤ #(unionSupport fun i ↦ (Q i).inclusion h₀₁ h₀₂ h₁₂) := by
    rw [unionSupport_inclusion]
    calc δ * #P.support = δ / α * (α * #P.support) := by rw [← mul_assoc, div_mul_cancel₀ δ hα.ne']
      _ ≤ δ / α * #P'.support := by gcongr
      _ ≤ max (2 * δ) (δ / α) * #P'.support := by gcongr; exact le_max_right _ _
      _ ≤ #(unionSupport Q) := hQ
  have h₁ := h c _ hU
  rw [unionSupport_inclusion] at h₁
  have h₂ := h.abs_relativeDensity_sub_le h₀₁ h₀₂ h₁₂ hr (by grw [hδα, hP']) c
  rw [abs_sub_comm] at h₂
  calc _ ≤ _ := abs_sub_le _ (H.relativeDensity c P : ℝ) _
    _ ≤ 2 * δ := by linarith
    _ ≤ _ := le_max_left _ _

end inclusion

variable (P r) in
/-- A constant coloring is `(δ, r)`-top-regular over every polyad, for every rank and every
positive parameter. -/
theorem isTopRegularOverPolyad_const (c₀ : κ) (hδ : 0 < δ) :
    (const c₀ : Colored3Graph κ V).IsTopRegularOverPolyad P δ r := by
  intro c Q hQ
  obtain hP | hP := P.support.eq_empty_or_nonempty
  · have hU : unionSupport Q = ∅ := subset_empty.1 (hP ▸ unionSupport_subset Q)
    rw [relativeDensity_of_support_eq_empty _ _ hP, hU]
    simpa using hδ.le
  · have hU : (unionSupport Q).Nonempty := by
      rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
      exact (mul_pos hδ (Nat.cast_pos.2 hP.card_pos)).trans_le hQ
    rw [relativeDensity_def]
    by_cases hc : c₀ = c
    · subst hc
      simpa [relDensityOn_const_self hU, relDensityOn_const_self hP] using hδ.le
    · simpa [relDensityOn_const_of_ne hc] using hδ.le

variable (H P r) in
/-- Every coloring is `(δ, r)`-top-regular over any polyad whose support has cardinality at most
`1`, for every positive parameter `δ` and every rank `r`: any nonempty subpolyad union equals the
whole support. -/
theorem isTopRegularOverPolyad_of_card_support_le_one (hP : #P.support ≤ 1) (hδ : 0 < δ) :
    H.IsTopRegularOverPolyad P δ r := by
  intro c Q hQ
  obtain hP0 | hPne := P.support.eq_empty_or_nonempty
  · have hU : unionSupport Q = ∅ := subset_empty.1 (hP0 ▸ unionSupport_subset Q)
    rw [relativeDensity_of_support_eq_empty _ _ hP0, hU]
    simpa using hδ.le
  · have hUpos : 0 < #(unionSupport Q) := by
      rw [← Nat.cast_pos (α := ℝ)]
      exact (mul_pos hδ (Nat.cast_pos.2 hPne.card_pos)).trans_le hQ
    have hUeq : unionSupport Q = P.support :=
      eq_of_subset_of_card_le (unionSupport_subset Q) (hP.trans hUpos)
    rw [relativeDensity_def, hUeq, sub_self, abs_zero]
    exact hδ.le

variable (H P) in
/-- `H` is `ε`-vertex-box-regular over the polyad `P` when, for every top color `c` and all
subsets of the three cells of `P` whose restriction of `P` keeps at least an `ε`-fraction of
its support, the relative density of `c` on the restriction is within `ε` of the relative density
of `c` over `P`. The restriction keeps the full pair graphs of `P` between the subsets. -/
def IsVertexBoxRegularOverPolyad (ε : ℝ) : Prop :=
  ∀ (c : κ), ∀ a₀ ⊆ P.c₀, ∀ a₁ ⊆ P.c₁, ∀ a₂ ⊆ P.c₂,
    ε * #P.support ≤ #(ofSubcells P a₀ a₁ a₂).support →
      |(H.relDensityOn c (ofSubcells P a₀ a₁ a₂).support : ℝ) - H.relativeDensity c P| ≤ ε

/-- Unfolded form of `Colored3Graph.IsVertexBoxRegularOverPolyad`, with the restricted support
written as a filter of the support of `P`. -/
theorem isVertexBoxRegularOverPolyad_iff {ε : ℝ} : H.IsVertexBoxRegularOverPolyad P ε ↔
    ∀ (c : κ), ∀ a₀ ⊆ P.c₀, ∀ a₁ ⊆ P.c₁, ∀ a₂ ⊆ P.c₂,
      ε * #P.support ≤ #{x ∈ P.support | x.val 0 ∈ a₀ ∧ x.val 1 ∈ a₁ ∧ x.val 2 ∈ a₂} →
        |(H.relDensityOn c {x ∈ P.support | x.val 0 ∈ a₀ ∧ x.val 1 ∈ a₁ ∧ x.val 2 ∈ a₂} : ℝ) -
          H.relativeDensity c P| ≤ ε := by
  simp only [IsVertexBoxRegularOverPolyad, support_ofSubcells]

/-- Vertex-box regularity is monotone in its parameter. -/
theorem IsVertexBoxRegularOverPolyad.mono {ε ε' : ℝ} (h : H.IsVertexBoxRegularOverPolyad P ε)
    (hε : ε ≤ ε') : H.IsVertexBoxRegularOverPolyad P ε' :=
  fun c a₀ h₀ a₁ h₁ a₂ h₂ hs ↦
    (h c a₀ h₀ a₁ h₁ a₂ h₂ ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hs)).trans
      hε

/-- Top regularity at a positive rank implies vertex-box regularity: a vertex-box restriction is
a single subpolyad. -/
theorem IsTopRegularOverPolyad.isVertexBoxRegularOverPolyad (h : H.IsTopRegularOverPolyad P δ r)
    (hr : 1 ≤ r) : H.IsVertexBoxRegularOverPolyad P δ :=
  fun c _ _ _ _ _ _ hs ↦ isTopRegularOverPolyad_one_iff.1 (h.of_rank_le hr) c _ hs

end Colored3Graph

end TauCeti
