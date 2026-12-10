/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.Tableau
import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.Combinatorics.Young.Sublevel

/-!
# The dominance lemma for tableaux

Two tableaux of different shapes can be compared by asking how the rows of one meet the columns
of the other.  The **dominance lemma** says that if the labels of each row of a `μ`-tableau `s`
land in pairwise distinct columns of a `ν`-tableau `t`, then `ν` dominates `μ`.

The proof is a double count.  Write the labels of the first `k` rows of `s` as a set `X`; it has
`μ₁ + ⋯ + μ_k` elements.  Inside a fixed column of `t` each of those `k` rows contributes at most
one label, so `X` meets that column in at most `k` labels, and of course in at most as many
labels as the column is long.  Summing over the columns of `t`, the cells of `ν` in its first `k`
rows -- of which there are exactly `min k (colLen j)` in column `j` -- already accommodate `X`,
so `μ₁ + ⋯ + μ_k ≤ ν₁ + ⋯ + ν_k`.

The counting itself is `YoungDiagram.card_filter_le_sum_take_rowLens` from
`TauCeti/Combinatorics/Young/Diagram.lean`, stated for an
arbitrary finite index type carrying a row function and an injection into the cells: this is what
the tableau statement, where the index type is the set of labels, unfolds to, and it keeps the
counting free of any tableau bookkeeping.  The lemma is the combinatorial engine behind the
triangularity of the Specht modules in the dominance order: a homomorphism from the Specht module
`S^ν` into the permutation module `M^μ` is nonzero only when `ν` dominates `μ`, because the
column antisymmetrizer of a `ν`-tableau kills every `μ`-tabloid unless the row/column condition
below holds.

## Main results

* `TauCeti.YoungTableau.sum_take_rowLens_le_of_injective`: the dominance lemma for two tableaux.
* `TauCeti.YoungTableau.rowCount_le_rowCount_of_injective`: the dominance lemma on the labels
  below each cutoff, when the column tableau is standard; this is the tableau dominance of Murphy's
  pairing lemma.
* `TauCeti.dominates_of_rowIndex_colIndex_injective`: the dominance lemma for partitions.
* `TauCeti.exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates`: its contrapositive, producing two
  distinct labels sharing a row of `s` and a column of `t` when dominance fails.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Lemma 3.15.
* B. E. Sagan, *The Symmetric Group*, 2nd edition (2001), Lemma 2.2.4.
-/

public section

namespace TauCeti

open YoungDiagram (ofPartition)

namespace YoungTableau

variable {lam m : YoungDiagram}

/-- **The dominance lemma.** Let `s` be an `m`-tableau and `t` a `lam`-tableau whose labels are
identified by `σ`.  If the labels of each row of `s` occupy pairwise distinct columns of `t`,
then every partial sum of the row lengths of `m` is at most the corresponding partial sum for
`lam`.

The hypothesis says that no row of `s` meets a column of `t` in two distinct labels, once the
labels are matched up by `σ`. -/
theorem sum_take_rowLens_le_of_injective (t : YoungTableau lam) (s : YoungTableau m)
    (σ : Fin m.card ≃ Fin lam.card)
    (h : ∀ x y, rowIndex s x = rowIndex s y → colIndex t (σ x) = colIndex t (σ y) → x = y)
    (k : ℕ) : (m.rowLens.take k).sum ≤ (lam.rowLens.take k).sum := by
  classical
  have hp : Function.Injective fun y => (rowIndex s (σ.symm y), colIndex t y) := by
    intro x y hxy
    have h := h (σ.symm x) (σ.symm y) (congrArg Prod.fst hxy)
      (by simpa only [Equiv.apply_symm_apply] using congrArg Prod.snd hxy)
    exact σ.symm.injective h
  have hcount : (Finset.univ.filter fun y => rowIndex s (σ.symm y) < k).card =
      (Finset.univ.filter fun x => rowIndex s x < k).card :=
    Finset.card_equiv σ.symm fun y => by simp
  simpa only [hcount, card_filter_rowIndex_lt] using
    card_filter_lt_le_card_filter_rowIndex_lt t hp k

/-- **The dominance lemma on initial segments of the labels.** Let `s` be an `m`-tableau and `t`
a standard `lam`-tableau, their labels identified along `m.card = lam.card`. If the labels of each
row of `s` occupy pairwise distinct columns of `t`, then for every `k` and `i`, among the labels
below `k`, at most as many lie in the first `i + 1` rows of `s` as in the first `i + 1` rows
of `t`.

The labels of `t` below `k` fill a Young diagram, since `t` is standard, and the bound is the
counting of the dominance lemma inside that diagram. Thus for every `k` the shape filled by the
labels below `k` in `t` dominates the row distribution of those labels in `s`. -/
theorem rowCount_le_rowCount_of_injective (t : StandardYoungTableau lam) (s : YoungTableau m)
    (h : m.card = lam.card)
    (hst : ∀ x y, rowIndex s x = rowIndex s y →
      colIndex t.toTableau (Fin.cast h x) = colIndex t.toTableau (Fin.cast h y) → x = y)
    (k i : ℕ) : rowCount s k i ≤ rowCount t.toTableau k i := by
  classical
  -- The cells of `t` carrying a label below `k` form a Young diagram `D`.
  let D := lam.strictSublevel (fun c => (t c : ℕ))
    (Fin.val_strictMono.comp t.strictMono_toTableau).monotone k
  let cell : Fin lam.card → ℕ × ℕ := fun x => ((t.toTableau.symm x : ↥lam.cells) : ℕ × ℕ)
  have hcell (x : Fin lam.card) : ∃ hc : cell x ∈ lam, t ⟨cell x, hc⟩ = x :=
    ⟨(t.toTableau.symm x).property, t.toTableau.apply_symm_apply x⟩
  have hD (x : Fin lam.card) (hx : (x : ℕ) < k) : cell x ∈ D := by
    obtain ⟨hc, hx'⟩ := hcell x
    exact YoungDiagram.mem_strictSublevel.mpr ⟨hc, by rw [hx']; exact hx⟩
  have key := YoungDiagram.card_filter_le_sum_take_rowLens D
    (fun x : {x : Fin m.card // (x : ℕ) < k} => rowIndex s x) (fun x => cell (Fin.cast h x))
    (fun x => hD _ x.property)
    (fun x y hxy => Subtype.ext (Fin.cast_injective h (t.toTableau.symm.injective
      (Subtype.ext hxy))))
    (fun x y hr hc => Subtype.ext (hst x y hr (by simpa only [colIndex_def] using hc))) (i + 1)
  -- Both sides of `key` count labels below `k` in the first `i + 1` rows.
  have hs : (Finset.univ.filter fun x : {x : Fin m.card // (x : ℕ) < k} =>
      rowIndex s x < i + 1).card = rowCount s k i := by
    rw [rowCount_def]
    refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ => Subtype.ext)
      fun x hx => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨x.property, Nat.lt_succ_iff.mp hx⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hx.2⟩, rfl⟩
  have ht : (D.rowLens.take (i + 1)).sum = rowCount t.toTableau k i := by
    rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst, rowCount_def]
    symm
    refine Finset.card_bij (fun x _ => cell x) (fun x hx => ?_)
      (fun x _ y _ hxy => t.toTableau.symm.injective (Subtype.ext hxy)) fun c hc => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨hD x hx.1,
        Nat.lt_succ_of_le (by simpa only [rowIndex_def] using hx.2)⟩
    · obtain ⟨hcD, hc1⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc, hlt⟩ : ∃ hc : c ∈ lam, (t ⟨c, hc⟩ : ℕ) < k :=
        YoungDiagram.mem_strictSublevel.mp hcD
      refine ⟨t ⟨c, hc⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← StandardYoungTableau.toTableau_apply, rowIndex_apply]
        exact ⟨hlt, Nat.lt_succ_iff.mp hc1⟩
      · simp only [cell, ← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
  rw [← hs, ← ht]
  exact key

end YoungTableau

open YoungTableau in
/-- **The dominance lemma for partitions.** If the labels of each row of a `μ`-tableau `s` land
in pairwise distinct columns of a `ν`-tableau `t`, along an identification `σ` of their labels,
then `ν` dominates `μ`. -/
theorem dominates_of_rowIndex_colIndex_injective {n : ℕ} {μ ν : n.Partition}
    (t : YoungTableau (ofPartition ν)) (s : YoungTableau (ofPartition μ))
    (σ : Fin (ofPartition μ).card ≃ Fin (ofPartition ν).card)
    (h : ∀ x y, rowIndex s x = rowIndex s y → colIndex t (σ x) = colIndex t (σ y) → x = y) :
    ν.Dominates μ := by
  refine Nat.Partition.dominates_iff.mpr fun k => ?_
  simpa only [YoungDiagram.rowLens_ofPartition_eq_sort_parts] using
    sum_take_rowLens_le_of_injective t s σ h k

open YoungTableau in
/-- **The contrapositive of the dominance lemma.** When `ν` fails to dominate `μ`, every
`ν`-tableau has a column meeting a row of every `μ`-tableau in two distinct labels. -/
theorem exists_ne_rowIndex_eq_colIndex_eq_of_not_dominates {n : ℕ} {μ ν : n.Partition}
    (t : YoungTableau (ofPartition ν)) (s : YoungTableau (ofPartition μ))
    (σ : Fin (ofPartition μ).card ≃ Fin (ofPartition ν).card) (h : ¬ν.Dominates μ) :
    ∃ x y, x ≠ y ∧ rowIndex s x = rowIndex s y ∧ colIndex t (σ x) = colIndex t (σ y) := by
  by_contra hcon
  refine h (dominates_of_rowIndex_colIndex_injective t s σ fun x y hr hc => ?_)
  by_contra hxy
  exact hcon ⟨x, y, hxy, hr, hc⟩

end TauCeti
