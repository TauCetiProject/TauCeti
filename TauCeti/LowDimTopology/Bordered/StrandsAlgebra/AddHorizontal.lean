/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Resolution

/-!
# Adding horizontal strands to strand diagrams

A strand of a strand diagram is *horizontal* when it ends where it starts. The algebra `A(Z)` of a
pointed matched circle is spanned by sums of strand diagrams which differ only in their horizontal
strands, so its multiplication law reduces to understanding how horizontal strands behave under
concatenation. This file sets up that bookkeeping for strand diagrams on an arbitrary linear order;
moving a horizontal strand between matched points is treated in
`TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Horizontal`.

`TauCeti.StrandDiagram.addHorizontal φ U` is the diagram `φ` with a horizontal strand added at each
point of the finite set `U`; strands of `φ` starting or ending in `U` are dropped, so that the
operation is defined for every `U`. When `U` avoids the source and target of `φ` nothing is dropped,
and the source and target of the result are those of `φ` together with `U`. Conversely, every
diagram `φ` is obtained in this way from the diagram `TauCeti.StrandDiagram.eraseHorizontal φ` of
its strands that are not horizontal, by adding horizontal strands at the points
`TauCeti.StrandDiagram.horizontals φ`
(`TauCeti.StrandDiagram.addHorizontal_eraseHorizontal_horizontals`), and for a diagram without
horizontal strands, removing the horizontal strands added along a set `U` that avoids its source
and target gives it back (`TauCeti.StrandDiagram.eraseHorizontal_addHorizontal`).

A horizontal strand at `w` crosses exactly the strands `i ↦ j` of `φ` with `i < w < j`. Such a
strand of a composite `φ.trans ψ` passing through a point other than `w` crosses `w` in exactly one
of the two halves. So adding the same horizontal strands to both factors adds the same number of
crossings to both sides of the equation `inv (φ.trans ψ) = inv φ + inv ψ`, and does not change
whether two diagrams have a nonzero product in the strands algebra
(`TauCeti.StrandDiagram.composable_addHorizontal_iff`).

For a single chord `i ↦ j` these crossings are those with the horizontal strands strictly between
`i` and `j` (`TauCeti.StrandDiagram.inversionCount_single_addHorizontal`). Two chords, each
completed by a horizontal strand at an end of the other, are composable unless they overlap
(`TauCeti.StrandDiagram.composable_single_addHorizontal_iff`). Resolving the crossing of a chord
`i ↦ j` with the horizontal strand at `u` splits it into the abutting chords `i ↦ u` and `u ↦ j`
(`TauCeti.StrandDiagram.resolve_single_addHorizontal`), with exactly one crossing fewer
(`TauCeti.StrandDiagram.inversionCount_resolve_single_addHorizontal_add_one`).

## Main definitions

* `TauCeti.StrandDiagram.addHorizontal`: add horizontal strands along a finite set.
* `TauCeti.StrandDiagram.eraseHorizontal`: remove the horizontal strands.
* `TauCeti.StrandDiagram.horizontals`: the points with a horizontal strand.
* `TauCeti.StrandDiagram.horizontalCrossings`: the crossings of the strands of a diagram with
  horizontal strands at given points.

## Main results

* `TauCeti.StrandDiagram.source_addHorizontal`, `TauCeti.StrandDiagram.target_addHorizontal`: the
  source and target grow by the added points.
* `TauCeti.StrandDiagram.addHorizontal_trans_addHorizontal`: horizontal strands added to both
  factors pass through the composite.
* `TauCeti.StrandDiagram.composable_addHorizontal_iff`: adding common horizontal strands does not
  change composability.
* `TauCeti.StrandDiagram.inversionCount_addHorizontal`: the crossings of a diagram with added
  horizontal strands.
* `TauCeti.StrandDiagram.composable_single_addHorizontal_iff`: when two chords, completed by
  horizontal strands at each other's ends, are composable.
* `TauCeti.StrandDiagram.resolve_single_addHorizontal`,
  `TauCeti.StrandDiagram.inversionCount_resolve_single_addHorizontal_add_one`: resolving a crossing
  of a chord with a horizontal strand.
* `TauCeti.StrandDiagram.addHorizontal_eraseHorizontal_horizontals`,
  `TauCeti.StrandDiagram.eraseHorizontal_addHorizontal`,
  `TauCeti.StrandDiagram.horizontals_addHorizontal`: a diagram splits into its horizontal strands
  and the others.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.1 (strand
  diagrams and horizontal strands) and §3.2 (the algebra of a pointed matched circle).
-/

public section

open Finset

namespace TauCeti

namespace StrandDiagram

variable {α : Type*} [LinearOrder α]

/-- The diagram `φ` with a horizontal strand added at every point of `U`. Strands of `φ` starting
or ending in `U` are removed; when `U` avoids the source and the target of `φ` none are. -/
def addHorizontal (φ : StrandDiagram α) (U : Finset α) : StrandDiagram α where
  toPEquiv :=
    { toFun i := if i ∈ U then some i else (φ i).bind fun j ↦ if j ∈ U then none else some j
      invFun j := if j ∈ U then some j else
        (φ.toPEquiv.symm j).bind fun i ↦ if i ∈ U then none else some i
      inv i j := by
        have key : φ.toPEquiv.symm j = some i ↔ φ i = some j := PEquiv.eq_some_iff _
        split_ifs <;> grind [Option.bind_eq_some_iff] }
  le_of_mem' i j h := by
    -- `addHorizontal_apply` is not available yet: unfold the coercion of the `PEquiv` built above
    -- to its `toFun` field, and `j ∈ o` to `o = some j`.
    change (if i ∈ U then some i else _) = some j at h
    split_ifs at h with hi
    · exact (Option.some.inj h).le
    · obtain ⟨k, hk, hkj⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at hkj with hkU
      exact Option.some.inj hkj ▸ φ.le_of_mem hk

theorem addHorizontal_apply (φ : StrandDiagram α) (U : Finset α) (i : α) :
    φ.addHorizontal U i =
      if i ∈ U then some i else (φ i).bind fun j ↦ if j ∈ U then none else some j :=
  (rfl)

theorem mem_addHorizontal {φ : StrandDiagram α} {U : Finset α} {i j : α} :
    j ∈ φ.addHorizontal U i ↔ i ∈ U ∧ j = i ∨ i ∉ U ∧ j ∉ U ∧ j ∈ φ i := by
  rw [Option.mem_def, addHorizontal_apply]
  by_cases hi : i ∈ U
  · simp [hi, eq_comm]
  · simp only [hi, ↓reduceIte, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
      false_and, not_false_eq_true, true_and, false_or, Option.mem_def]
    grind

@[simp]
theorem addHorizontal_apply_of_mem (φ : StrandDiagram α) {U : Finset α} {i : α} (hi : i ∈ U) :
    φ.addHorizontal U i = some i := by
  simp [addHorizontal_apply, hi]

@[simp]
theorem addHorizontal_empty (φ : StrandDiagram α) : φ.addHorizontal ∅ = φ := by
  ext i j
  simp [← Option.mem_def, mem_addHorizontal]

/-- Adding horizontal strands in two steps adds them along the union. -/
@[simp]
theorem addHorizontal_addHorizontal (φ : StrandDiagram α) (U V : Finset α) :
    (φ.addHorizontal U).addHorizontal V = φ.addHorizontal (U ∪ V) := by
  ext i j
  simp only [← Option.mem_def, mem_addHorizontal, mem_union]
  grind

/-- Adding horizontal strands to an identity diagram gives an identity diagram. -/
@[simp]
theorem idOn_addHorizontal (s U : Finset α) : (idOn s).addHorizontal U = idOn (s ∪ U) := by
  ext i j
  simp only [← Option.mem_def, mem_addHorizontal, mem_idOn, mem_union]
  grind

/-- Horizontal strands added to both factors, along a set avoiding the target of the first, pass
through the composite. -/
theorem addHorizontal_trans_addHorizontal {φ ψ : StrandDiagram α} {W : Finset α}
    (h : ∀ i j, j ∈ φ i → j ∉ W) :
    (φ.addHorizontal W).trans (ψ.addHorizontal W) = (φ.trans ψ).addHorizontal W := by
  ext i k
  simp only [← Option.mem_def, mem_trans, mem_addHorizontal]
  have := h i
  grind

/-- The strands of a chord `i ↦ j` completed by horizontal strands at the points of a set `U`
avoiding its ends. -/
theorem mem_single_addHorizontal {i j : α} (h : i ≤ j) {U : Finset α} (hiU : i ∉ U) (hjU : j ∉ U)
    {k l : α} : l ∈ (single i j h).addHorizontal U k ↔ k ∈ U ∧ l = k ∨ k = i ∧ l = j := by
  rw [mem_addHorizontal, mem_single]
  grind

/-- The diagram of two chords `a ↦ b` and `c ↦ e`, written as the composite of the first chord
with a horizontal strand at `c` and the second with a horizontal strand at `b`. -/
theorem mem_single_addHorizontal_trans {a b c e : α} {hab : a ≤ b} {hce : c ≤ e} (hac : a ≠ c)
    (hbc : b ≠ c) (hbe : b ≠ e) {k l : α} :
    l ∈ ((single a b hab).addHorizontal {c}).trans ((single c e hce).addHorizontal {b}) k ↔
      k = a ∧ l = b ∨ k = c ∧ l = e := by
  simp only [mem_trans, mem_addHorizontal, mem_single, mem_singleton]
  constructor
  · rintro ⟨j, h₁, h₂⟩
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨l, by grind⟩
    · exact ⟨k, by grind⟩

/-- **Two chords with distinct ends commute as diagrams**: the chord `a ↦ b` followed by `c ↦ e`
and the chord `c ↦ e` followed by `a ↦ b` are the same diagram with two strands. -/
theorem single_addHorizontal_trans_comm {a b c e : α} {hab : a ≤ b} {hce : c ≤ e} (hac : a ≠ c)
    (hbc : b ≠ c) (hae : a ≠ e) (hbe : b ≠ e) :
    ((single a b hab).addHorizontal {c}).trans ((single c e hce).addHorizontal {b}) =
      ((single c e hce).addHorizontal {a}).trans ((single a b hab).addHorizontal {e}) := by
  refine ext fun k ↦ Option.ext fun l ↦ ?_
  rw [← Option.mem_def, ← Option.mem_def, mem_single_addHorizontal_trans hac hbc hbe,
    mem_single_addHorizontal_trans hac.symm hae.symm hbe.symm]
  tauto

/-- If `φ` has no horizontal strands, the horizontal strands of `φ.addHorizontal U` are exactly
those at the points of `U`. -/
theorem mem_addHorizontal_self {φ : StrandDiagram α} {U : Finset α} {i : α}
    (hφ : ∀ j, j ∉ φ j) : i ∈ φ.addHorizontal U i ↔ i ∈ U := by
  rw [mem_addHorizontal]
  simp [hφ i]

/-! ### Removing the horizontal strands -/

/-- The diagram `φ` with its horizontal strands removed: it keeps the strands `i ↦ j` of `φ` with
`i ≠ j`. Adding back the horizontal strands of `φ` recovers `φ`
(`TauCeti.StrandDiagram.addHorizontal_eraseHorizontal_horizontals`). -/
def eraseHorizontal (φ : StrandDiagram α) : StrandDiagram α where
  toPEquiv := (PEquiv.ofSet {i | φ i ≠ some i}).trans φ.toPEquiv
  le_of_mem' i j h := by
    obtain ⟨k, hk, hkj⟩ := PEquiv.mem_trans _ _ _ _ |>.1 h
    obtain ⟨rfl, -⟩ := PEquiv.mem_ofSet_iff.1 hk
    exact φ.le_of_mem hkj

theorem mem_eraseHorizontal {φ : StrandDiagram α} {i j : α} :
    j ∈ φ.eraseHorizontal i ↔ j ∈ φ i ∧ i ≠ j := by
  -- Unfold the coercion of `φ.eraseHorizontal` to the composite partial bijection defining it.
  have h : j ∈ φ.eraseHorizontal i ↔ j ∈ ((PEquiv.ofSet {i | φ i ≠ some i}).trans φ.toPEquiv) i :=
    Iff.rfl
  rw [h, PEquiv.mem_trans]
  constructor
  · rintro ⟨k, hk, hkj⟩
    obtain ⟨rfl, hks⟩ := PEquiv.mem_ofSet_iff.1 hk
    exact ⟨hkj, fun hij ↦ hks (by subst hij; exact hkj)⟩
  · rintro ⟨hij, hne⟩
    exact ⟨i, PEquiv.mem_ofSet_iff.2 ⟨rfl, fun hi ↦ hne (Option.some.inj (hi.symm.trans hij))⟩,
      hij⟩

/-- A diagram with its horizontal strands removed has no horizontal strands. -/
theorem notMem_eraseHorizontal_self (φ : StrandDiagram α) (i : α) : i ∉ φ.eraseHorizontal i :=
  fun h ↦ (mem_eraseHorizontal.1 h).2 rfl

section Finite

variable [Fintype α]

/-- When `U` avoids the target of `φ`, the source of `φ.addHorizontal U` is that of `φ` together
with `U`. -/
theorem source_addHorizontal {φ : StrandDiagram α} {U : Finset α} (ht : Disjoint φ.target U) :
    (φ.addHorizontal U).source = φ.source ∪ U := by
  ext i
  simp only [mem_source, mem_addHorizontal, mem_union]
  constructor
  · rintro ⟨j, (⟨hi, -⟩ | ⟨-, -, hij⟩)⟩
    · exact Or.inr hi
    · exact Or.inl ⟨j, hij⟩
  · intro hi'
    by_cases hi : i ∈ U
    · exact ⟨i, Or.inl ⟨hi, rfl⟩⟩
    obtain ⟨j, hij⟩ := hi'.resolve_right hi
    exact ⟨j, Or.inr ⟨hi, notMem_of_mem_of_disjoint_target ht hij, hij⟩⟩

/-- When `U` avoids the source of `φ`, the target of `φ.addHorizontal U` is that of `φ` together
with `U`. -/
theorem target_addHorizontal {φ : StrandDiagram α} {U : Finset α} (hs : Disjoint φ.source U) :
    (φ.addHorizontal U).target = φ.target ∪ U := by
  ext j
  simp only [mem_target, mem_addHorizontal, mem_union]
  constructor
  · rintro ⟨i, (⟨hi, rfl⟩ | ⟨-, -, hij⟩)⟩
    · exact Or.inr hi
    · exact Or.inl ⟨i, hij⟩
  · intro hj'
    by_cases hj : j ∈ U
    · exact ⟨j, Or.inl ⟨hj, rfl⟩⟩
    obtain ⟨i, hij⟩ := hj'.resolve_right hj
    exact ⟨i, Or.inr ⟨notMem_of_mem_of_disjoint_source hs hij, hj, hij⟩⟩

/-- On a point outside `U`, `φ.addHorizontal U` agrees with `φ` when `U` avoids the target. -/
@[simp]
theorem addHorizontal_apply_of_notMem {φ : StrandDiagram α} {U : Finset α}
    (ht : Disjoint φ.target U) {i : α} (hi : i ∉ U) : φ.addHorizontal U i = φ i := by
  ext j
  simp only [← Option.mem_def, mem_addHorizontal, hi, false_and, not_false_eq_true, true_and,
    false_or, and_iff_right_iff_imp]
  exact notMem_of_mem_of_disjoint_target ht

/-- The crossings of the strands of `φ` with horizontal strands at the points of `W`: pairs
`(i, w)` with `w ∈ W` and a strand `i ↦ j` of `φ` with `i < w < j`. -/
def horizontalCrossings (φ : StrandDiagram α) (W : Finset α) : Finset (α × α) :=
  (φ.source ×ˢ W).filter fun p ↦ p.1 < p.2 ∧ p.2 < (φ p.1).getD p.1

theorem mem_horizontalCrossings {φ : StrandDiagram α} {W : Finset α} {p : α × α} :
    p ∈ horizontalCrossings φ W ↔ p.2 ∈ W ∧ p.1 < p.2 ∧ ∃ j ∈ φ p.1, p.2 < j := by
  rw [horizontalCrossings, mem_filter, mem_product, mem_source]
  constructor
  · rintro ⟨⟨⟨j, hj⟩, hw⟩, hlt, hwj⟩
    rw [Option.mem_def] at hj
    exact ⟨hw, hlt, j, hj, by simpa [hj] using hwj⟩
  · rintro ⟨hw, hlt, j, hj, hwj⟩
    rw [Option.mem_def] at hj
    exact ⟨⟨⟨j, hj⟩, hw⟩, hlt, by simpa [hj] using hwj⟩

/-- **The crossings with horizontal strands.** If `W` avoids the source and target of `φ`, the
crossings of `φ.addHorizontal W` are those of `φ` together with one crossing for each strand
`i ↦ j` of `φ` and each `w ∈ W` with `i < w < j`. -/
theorem inversions_addHorizontal {φ : StrandDiagram α} {W : Finset α}
    (hs : Disjoint φ.source W) (ht : Disjoint φ.target W) :
    (φ.addHorizontal W).inversions = φ.inversions ∪ horizontalCrossings φ W := by
  have hnotW {i j : α} (hij : j ∈ φ i) : i ∉ W ∧ j ∉ W :=
    ⟨notMem_of_mem_of_disjoint_source hs hij, notMem_of_mem_of_disjoint_target ht hij⟩
  ext ⟨i, k⟩
  simp only [mem_union, mem_inversions, mem_horizontalCrossings, mem_addHorizontal]
  constructor
  · rintro ⟨hik, a, (⟨hiW, rfl⟩ | ⟨_, _, hia⟩), b, (⟨hkW, rfl⟩ | ⟨_, _, hkb⟩), hba⟩
    · exact absurd (hik.trans hba) (lt_irrefl _)
    · exact absurd (hik.trans_le (φ.le_of_mem hkb)) (not_lt.2 hba.le)
    · exact Or.inr ⟨hkW, hik, a, hia, hba⟩
    · exact Or.inl ⟨hik, a, hia, b, hkb, hba⟩
  · rintro (⟨hik, a, hia, b, hkb, hba⟩ | ⟨hkW, hik, a, hia, hka⟩)
    · exact ⟨hik, a, Or.inr ⟨(hnotW hia).1, (hnotW hia).2, hia⟩, b,
        Or.inr ⟨(hnotW hkb).1, (hnotW hkb).2, hkb⟩, hba⟩
    · exact ⟨hik, a, Or.inr ⟨(hnotW hia).1, (hnotW hia).2, hia⟩, k, Or.inl ⟨hkW, rfl⟩, hka⟩

/-- **Counting crossings with horizontal strands.** If `W` avoids the source and target of `φ`,
the diagram `φ.addHorizontal W` has the crossings of `φ` and one more for each strand `i ↦ j` of
`φ` and each `w ∈ W` with `i < w < j`. -/
theorem inversionCount_addHorizontal {φ : StrandDiagram α} {W : Finset α}
    (hs : Disjoint φ.source W) (ht : Disjoint φ.target W) :
    (φ.addHorizontal W).inversionCount = φ.inversionCount + #(horizontalCrossings φ W) := by
  rw [inversionCount_def, inversionCount_def, inversions_addHorizontal hs ht,
    card_union_of_disjoint]
  rw [disjoint_left]
  rintro ⟨i, k⟩ hφ hW
  obtain ⟨-, -, -, b, hkb, -⟩ := mem_inversions.1 hφ
  exact notMem_of_mem_of_disjoint_source hs hkb (mem_horizontalCrossings.1 hW).1

/-- Crossings with horizontal strands are additive under composition: a strand `i ↦ j ↦ k` of
`φ.trans ψ` crosses a horizontal strand at `w ≠ j` in exactly one of the two halves. -/
private theorem card_horizontalCrossings_trans {φ ψ : StrandDiagram α} {W : Finset α}
    (hφψ : φ.target = ψ.source) (ht : Disjoint φ.target W) :
    #(horizontalCrossings (φ.trans ψ) W) =
      #(horizontalCrossings φ W) + #(horizontalCrossings ψ W) := by
  set C := horizontalCrossings (φ.trans ψ) W
  rw [← card_filter_add_card_filter_not (s := C) fun p ↦ ∃ j ∈ φ p.1, p.2 < j]
  congr 1
  · -- The crossings in the first half are the crossings of `φ`.
    congr 1
    ext ⟨i, w⟩
    simp only [C, mem_filter, mem_horizontalCrossings, mem_trans]
    constructor
    · rintro ⟨⟨hw, hiw, -⟩, j, hij, hwj⟩
      exact ⟨hw, hiw, j, hij, hwj⟩
    · rintro ⟨hw, hiw, j, hij, hwj⟩
      obtain ⟨k, hjk⟩ := mem_source.1 (hφψ ▸ mem_target.2 ⟨i, hij⟩)
      exact ⟨⟨hw, hiw, k, ⟨j, hij, hjk⟩, hwj.trans_le (ψ.le_of_mem hjk)⟩, j, hij, hwj⟩
  · -- The crossings in the second half are carried by `φ` onto the crossings of `ψ`.
    refine card_bij (fun p _ ↦ ((φ p.1).getD p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨i, w⟩ hp
      simp only [C, mem_filter, mem_horizontalCrossings, mem_trans, not_exists, not_and,
        not_lt] at hp
      obtain ⟨⟨hw, -, k, ⟨j, hij, hjk⟩, hwk⟩, hjw⟩ := hp
      rw [Option.mem_def] at hij
      have hjw' : j < w := lt_of_le_of_ne (hjw j hij) fun h ↦
        notMem_of_mem_of_disjoint_target ht hij (h ▸ hw)
      simp only [hij, Option.getD_some]
      exact mem_horizontalCrossings.2 ⟨hw, hjw', k, hjk, hwk⟩
    · rintro ⟨i, w⟩ hp ⟨i', w'⟩ hp' he
      simp only [C, mem_filter, mem_horizontalCrossings, mem_trans] at hp hp'
      obtain ⟨⟨-, -, -, ⟨j, hij, -⟩, -⟩, -⟩ := hp
      obtain ⟨⟨-, -, -, ⟨j', hij', -⟩, -⟩, -⟩ := hp'
      rw [Option.mem_def] at hij hij'
      simp only [hij, hij', Option.getD_some, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Prod.ext (φ.toPEquiv.inj hij hij') rfl
    · rintro ⟨j, w⟩ hp
      obtain ⟨hw, hjw, k, hjk, hwk⟩ := mem_horizontalCrossings.1 hp
      obtain ⟨i, hij⟩ := mem_target.1 (hφψ ▸ mem_source.2 ⟨k, hjk⟩)
      refine ⟨(i, w), ?_, ?_⟩
      · simp only [C, mem_filter, mem_horizontalCrossings, mem_trans, not_exists, not_and,
          not_lt]
        refine ⟨⟨hw, (φ.le_of_mem hij).trans_lt hjw, k, ⟨j, hij, hjk⟩, hwk⟩, fun j' hij' ↦ ?_⟩
        exact (Option.mem_unique hij' hij ▸ hjw).le
      · rw [Option.mem_def] at hij
        simp [hij]

/-- **Common horizontal strands do not affect composability.** If `W` avoids the sources and
targets of `φ` and `ψ`, then `φ.addHorizontal W` and `ψ.addHorizontal W` have a nonzero product in
the strands algebra exactly when `φ` and `ψ` do. -/
theorem composable_addHorizontal_iff {φ ψ : StrandDiagram α} {W : Finset α}
    (hφs : Disjoint φ.source W) (hφt : Disjoint φ.target W) (hψs : Disjoint ψ.source W)
    (hψt : Disjoint ψ.target W) :
    (φ.addHorizontal W).Composable (ψ.addHorizontal W) ↔ φ.Composable ψ := by
  have htarget : (φ.addHorizontal W).target = (ψ.addHorizontal W).source ↔ φ.target = ψ.source := by
    rw [target_addHorizontal hφs, source_addHorizontal hψt]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    ext i
    constructor <;> intro hi
    · have := h ▸ mem_union_left W hi
      exact (mem_union.1 this).resolve_right (disjoint_left.1 hφt hi)
    · have := h.symm ▸ mem_union_left W hi
      exact (mem_union.1 this).resolve_right (disjoint_left.1 hψs hi)
  rw [composable_iff, composable_iff, htarget]
  refine and_congr_right fun hφψ ↦ ?_
  rw [addHorizontal_trans_addHorizontal fun _ _ ↦ notMem_of_mem_of_disjoint_target hφt,
    inversionCount_addHorizontal hφs hφt, inversionCount_addHorizontal hψs hψt,
    inversionCount_addHorizontal (by rwa [source_trans_of_target_eq hφψ])
      (by rwa [target_trans_of_target_eq hφψ]), card_horizontalCrossings_trans hφψ hφt]
  omega

/-! ### Chords with horizontal strands -/

/-- The crossings of a chord `i ↦ j` with horizontal strands at the points of `U` are those with
the points of `U` strictly between `i` and `j`. -/
theorem horizontalCrossings_single {i j : α} (h : i ≤ j) (U : Finset α) :
    horizontalCrossings (single i j h) U =
      ({u ∈ U | i < u ∧ u < j} : Finset α).image (Prod.mk i) := by
  ext ⟨p, q⟩
  simp only [mem_horizontalCrossings, mem_single, mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨hq, hpq, l, ⟨rfl, rfl⟩, hql⟩
    exact ⟨q, ⟨hq, hpq, hql⟩, rfl, rfl⟩
  · rintro ⟨u, ⟨hu, h₁, h₂⟩, rfl, rfl⟩
    exact ⟨hu, h₁, j, ⟨rfl, rfl⟩, h₂⟩

/-- The crossings of a chord `i ↦ j` with horizontal strands at the points of a set `U` avoiding
its ends: the chord crosses each horizontal strand strictly between its ends. -/
theorem inversions_single_addHorizontal {i j : α} (h : i ≤ j) {U : Finset α} (hiU : i ∉ U)
    (hjU : j ∉ U) :
    ((single i j h).addHorizontal U).inversions =
      ({u ∈ U | i < u ∧ u < j} : Finset α).image (Prod.mk i) := by
  rw [inversions_addHorizontal (by rwa [source_single, disjoint_singleton_left])
    (by rwa [target_single, disjoint_singleton_left]),
    inversions_eq_empty_of_card_source_le_one (by rw [source_single, card_singleton]),
    empty_union, horizontalCrossings_single]

/-- A chord `i ↦ j` with horizontal strands at the points of a set `U` avoiding its ends has one
crossing for each point of `U` strictly between `i` and `j`. -/
theorem inversionCount_single_addHorizontal {i j : α} (h : i ≤ j) {U : Finset α} (hiU : i ∉ U)
    (hjU : j ∉ U) :
    ((single i j h).addHorizontal U).inversionCount = #{u ∈ U | i < u ∧ u < j} := by
  rw [inversionCount_addHorizontal (by rwa [source_single, disjoint_singleton_left])
    (by rwa [target_single, disjoint_singleton_left]), inversionCount_single, zero_add,
    horizontalCrossings_single, card_image_of_injective _ (Prod.mk_right_injective i)]

/-- **When a chord can be followed by another.** For distinct points `a`, `b`, `c` and a point `e`
other than `b`, with `a < b` and `c < e`, the chord `a ↦ b`, completed by a horizontal strand at
`c`, is composable with the chord `c ↦ e`, completed by a horizontal strand at `b`, unless the
chords overlap with `a < c < b < e`: then each piece has one crossing with the horizontal strand
and the composite has none. -/
theorem composable_single_addHorizontal_iff {a b c e : α} (hab : a < b) (hce : c < e) (hac : a ≠ c)
    (hbc : b ≠ c) (hbe : b ≠ e) :
    ((single a b hab.le).addHorizontal {c}).Composable ((single c e hce.le).addHorizontal {b}) ↔
      ¬(a < c ∧ c < b ∧ b < e) := by
  have h₁ : ((single a b hab.le).addHorizontal {c}).source = {a, c} := by
    rw [source_addHorizontal (by simpa [target_single] using hbc), source_single,
      ← insert_eq]
  have h₂ : ((single c e hce.le).addHorizontal {b}).source = {c, b} := by
    rw [source_addHorizontal (by simpa [target_single, eq_comm] using hbe), source_single,
      ← insert_eq]
  have ht : ((single a b hab.le).addHorizontal {c}).target =
      ((single c e hce.le).addHorizontal {b}).source := by
    rw [target_addHorizontal (by simpa [source_single] using hac), target_single, h₂, pair_comm,
      ← insert_eq]
  rw [composable_iff, and_iff_right ht,
    inversionCount_eq_ite_of_source_eq_pair
      ((mem_single_addHorizontal hab.le (by simpa using hac) (by simpa using hbc)).2
        (.inr ⟨rfl, rfl⟩))
      (mem_addHorizontal.2 (.inl ⟨mem_singleton_self c, rfl⟩)) h₁,
    inversionCount_eq_ite_of_source_eq_pair
      ((mem_single_addHorizontal hce.le (by simpa using hbc.symm) (by simpa using hbe.symm)).2
        (.inr ⟨rfl, rfl⟩))
      (mem_addHorizontal.2 (.inl ⟨mem_singleton_self b, rfl⟩)) h₂,
    inversionCount_eq_ite_of_source_eq_pair (x' := b) (y' := e)
      ((mem_single_addHorizontal_trans hac hbc hbe).2 (.inl ⟨rfl, rfl⟩))
      ((mem_single_addHorizontal_trans hac hbc hbe).2 (.inr ⟨rfl, rfl⟩))
      (by rw [source_trans_of_target_eq ht, h₁])]
  split_ifs <;> grind

/-- **A chord followed by the chord ending at its start.** For `i < w < j`, the chord `w ↦ j`,
completed by a horizontal strand at `i`, is composable with the chord `i ↦ w`, completed by a
horizontal strand at `j`; the composite is the pair of abutting strands `i ↦ w` and `w ↦ j`
(`TauCeti.StrandDiagram.mem_single_addHorizontal_trans`). -/
theorem composable_single_addHorizontal_of_lt {i w j : α} (hiw : i < w) (hwj : w < j) :
    ((single w j hwj.le).addHorizontal {i}).Composable ((single i w hiw.le).addHorizontal {j}) :=
  (composable_single_addHorizontal_iff hwj hiw hiw.ne' (hiw.trans hwj).ne' hwj.ne').2
    fun h ↦ lt_asymm hiw h.1

/-! ### Resolving a crossing of a chord with a horizontal strand -/

section ChordHorizontal

variable {i j : α} (h : i < j) {U : Finset α}

variable {u : α} (hu : u ∈ U) (hiu : i < u) (huj : u < j)
include h hu hiu huj

/-- Resolving the crossing of the chord `i ↦ j` with the horizontal strand at `u` gives the strands
`i ↦ u` and `u ↦ j`, keeping the other horizontal strands. -/
theorem mem_resolve_single_addHorizontal (hiU : i ∉ U) (hjU : j ∉ U) {k l : α} :
    l ∈ ((single i j h.le).addHorizontal U).resolve (i, u) k ↔
      k = i ∧ l = u ∨ k = u ∧ l = j ∨ k ∈ U.erase u ∧ l = k := by
  have hp : (i, u) ∈ ((single i j h.le).addHorizontal U).inversions := by
    rw [inversions_single_addHorizontal h.le hiU hjU]
    exact mem_image_of_mem _ (mem_filter.2 ⟨hu, hiu, huj⟩)
  rw [Option.mem_def, resolve_apply hp, ← Option.mem_def, mem_single_addHorizontal h.le hiU hjU,
    Equiv.swap_apply_def, mem_erase]
  split_ifs <;> grind

/-- The resolution of the crossing of the chord `i ↦ j` with the horizontal strand at `u` is the
pair of abutting chords `i ↦ u` and `u ↦ j`, completed by the other horizontal strands. -/
theorem resolve_single_addHorizontal (hiU : i ∉ U) (hjU : j ∉ U) :
    ((single i j h.le).addHorizontal U).resolve (i, u) =
      (((single u j huj.le).addHorizontal {i}).trans
        ((single i u hiu.le).addHorizontal {j})).addHorizontal (U.erase u) := by
  refine ext fun k ↦ Option.ext fun l ↦ ?_
  rw [← Option.mem_def, ← Option.mem_def, mem_resolve_single_addHorizontal h hu hiu huj hiU hjU,
    mem_addHorizontal, mem_single_addHorizontal_trans hiu.ne' (hiu.trans huj).ne' huj.ne']
  grind

/-- **Each crossing of a chord with a horizontal strand is resolvable**: the resolution has exactly
one crossing fewer, since every other horizontal strand strictly between `i` and `j` crosses
exactly one of the strands `i ↦ u` and `u ↦ j`. -/
theorem inversionCount_resolve_single_addHorizontal_add_one (hiU : i ∉ U) (hjU : j ∉ U) :
    (((single i j h.le).addHorizontal U).resolve (i, u)).inversionCount + 1 =
      ((single i j h.le).addHorizontal U).inversionCount := by
  set A : Finset α := {v ∈ U | i < v ∧ v < u}
  set B : Finset α := {v ∈ U | u < v ∧ v < j}
  have hinv : (((single i j h.le).addHorizontal U).resolve (i, u)).inversions =
      A.image (Prod.mk i) ∪ B.image (Prod.mk u) := by
    ext ⟨p, q⟩
    simp only [StrandDiagram.mem_inversions, mem_resolve_single_addHorizontal h hu hiu huj hiU hjU,
      mem_union, mem_image, mem_filter, A, B, mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, a, ha, b, hb, hba⟩
      grind
    · rintro (⟨v, ⟨hv, h₁, h₂⟩, rfl, rfl⟩ | ⟨v, ⟨hv, h₁, h₂⟩, rfl, rfl⟩)
      · exact ⟨h₁, u, .inl ⟨rfl, rfl⟩, v, .inr (.inr ⟨⟨h₂.ne, hv⟩, rfl⟩), h₂⟩
      · exact ⟨h₁, j, .inr (.inl ⟨rfl, rfl⟩), v, .inr (.inr ⟨⟨h₁.ne', hv⟩, rfl⟩), h₂⟩
  have hdisj : Disjoint (A.image (Prod.mk i)) (B.image (Prod.mk u)) := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨v, -, rfl⟩ ⟨v', -, he⟩
    exact hiu.ne' (congrArg Prod.fst he)
  have hsplit : ({v ∈ U | i < v ∧ v < j} : Finset α) = insert u (A ∪ B) := by
    ext v
    simp only [mem_filter, mem_insert, mem_union, A, B]
    grind
  have huAB : u ∉ A ∪ B := by simp [A, B]
  have hAB : Disjoint A B := by
    simp only [disjoint_left, mem_filter, A, B]
    exact fun _ h₁ h₂ ↦ lt_asymm h₁.2.2 h₂.2.1
  rw [inversionCount_single_addHorizontal h.le hiU hjU, inversionCount_def, hinv,
    card_union_of_disjoint hdisj, card_image_of_injective _ (Prod.mk_right_injective i),
    card_image_of_injective _ (Prod.mk_right_injective u), hsplit, card_insert_of_notMem huAB,
    card_union_of_disjoint hAB]

end ChordHorizontal

/-! ### Splitting a diagram into its horizontal and other strands -/

/-- The points at which `φ` has a horizontal strand. -/
def horizontals (φ : StrandDiagram α) : Finset α :=
  {i | φ i = some i}

@[simp]
theorem mem_horizontals {φ : StrandDiagram α} {i : α} : i ∈ φ.horizontals ↔ i ∈ φ i := by
  simp [horizontals, Option.mem_def]

theorem horizontals_subset_source (φ : StrandDiagram α) : φ.horizontals ⊆ φ.source :=
  fun i hi ↦ mem_source.2 ⟨i, mem_horizontals.1 hi⟩

theorem horizontals_subset_target (φ : StrandDiagram α) : φ.horizontals ⊆ φ.target :=
  fun i hi ↦ mem_target.2 ⟨i, mem_horizontals.1 hi⟩

/-- The starting points of the strands of `φ` that are not horizontal. -/
@[simp]
theorem source_eraseHorizontal (φ : StrandDiagram α) :
    φ.eraseHorizontal.source = φ.source \ φ.horizontals := by
  ext i
  simp only [mem_source, mem_eraseHorizontal, mem_sdiff, mem_horizontals]
  constructor
  · rintro ⟨j, hij, hne⟩
    exact ⟨⟨j, hij⟩, fun hi ↦ hne (Option.mem_unique hi hij)⟩
  · rintro ⟨⟨j, hij⟩, hi⟩
    exact ⟨j, hij, fun h ↦ hi (by rwa [← h] at hij)⟩

/-- The end points of the strands of `φ` that are not horizontal. -/
@[simp]
theorem target_eraseHorizontal (φ : StrandDiagram α) :
    φ.eraseHorizontal.target = φ.target \ φ.horizontals := by
  ext j
  simp only [mem_target, mem_eraseHorizontal, mem_sdiff, mem_horizontals]
  constructor
  · rintro ⟨i, hij, hne⟩
    exact ⟨⟨i, hij⟩, fun hj ↦ hne (φ.eq_of_mem_of_mem hij hj)⟩
  · rintro ⟨⟨i, hij⟩, hj⟩
    exact ⟨i, hij, fun h ↦ hj (by rwa [h] at hij)⟩

/-- **Every diagram is a diagram without horizontal strands with horizontal strands added.**
Adding back the horizontal strands of `φ` to `φ` with its horizontal strands removed gives `φ`. -/
@[simp]
theorem addHorizontal_eraseHorizontal_horizontals (φ : StrandDiagram α) :
    φ.eraseHorizontal.addHorizontal φ.horizontals = φ := by
  ext i j
  simp only [← Option.mem_def, mem_addHorizontal, mem_horizontals, mem_eraseHorizontal]
  constructor
  · rintro (⟨hi, rfl⟩ | ⟨-, -, hij, -⟩)
    exacts [hi, hij]
  · intro hij
    by_cases hi : i ∈ φ i
    · exact Or.inl ⟨hi, Option.mem_unique hij hi⟩
    · refine Or.inr ⟨hi, fun hj ↦ hi ?_, hij, fun h ↦ hi (by rwa [← h] at hij)⟩
      rwa [φ.eq_of_mem_of_mem hij hj]

variable {ρ : StrandDiagram α} {U : Finset α}

/-- If `ρ` has no horizontal strands, the horizontal strands of `ρ.addHorizontal U` are those at
the points of `U`. -/
@[simp]
theorem horizontals_addHorizontal (hρ : ∀ j, j ∉ ρ j) : (ρ.addHorizontal U).horizontals = U := by
  ext i
  rw [mem_horizontals, mem_addHorizontal_self hρ]

/-- If `ρ` has no horizontal strands and `U` avoids its source and target, removing the horizontal
strands of `ρ.addHorizontal U` gives back `ρ`. -/
theorem eraseHorizontal_addHorizontal (hρ : ∀ j, j ∉ ρ j) (hs : Disjoint ρ.source U)
    (ht : Disjoint ρ.target U) : (ρ.addHorizontal U).eraseHorizontal = ρ := by
  ext i j
  simp only [← Option.mem_def, mem_eraseHorizontal, mem_addHorizontal]
  constructor
  · rintro ⟨⟨-, rfl⟩ | ⟨-, -, hij⟩, hne⟩
    exacts [absurd rfl hne, hij]
  · intro hij
    exact ⟨Or.inr ⟨notMem_of_mem_of_disjoint_source hs hij,
      notMem_of_mem_of_disjoint_target ht hij, hij⟩, fun h ↦ hρ i (h ▸ hij)⟩

end Finite

/-- Adding horizontal strands to a diagram without horizontal strands is injective. -/
theorem addHorizontal_injective [Finite α] {ρ : StrandDiagram α} (hρ : ∀ j, j ∉ ρ j) :
    Function.Injective ρ.addHorizontal := fun U V h ↦ by
  have := Fintype.ofFinite α
  rw [← horizontals_addHorizontal (U := U) hρ, h, horizontals_addHorizontal hρ]

end StrandDiagram

end TauCeti
