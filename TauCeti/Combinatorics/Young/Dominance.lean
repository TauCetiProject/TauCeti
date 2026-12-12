/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.Sublevel
public import TauCeti.Combinatorics.Young.Tableau
import TauCeti.Combinatorics.Young.StandardTableau.Order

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
* `TauCeti.YoungTableau.sum_take_rowLens_strictSublevel_eq_rowCount`: the diagram filled by the
  labels below a cutoff counts those labels row by row.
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

/-- **The rows of a strict sublevel diagram count labels.** When the labels of `t` increase along
the rows and down the columns, the cells carrying the labels below `k` form the Young diagram
`lam.strictSublevel`, and its first `i + 1` rows hold exactly the labels below `k` that `t` places
in its first `i + 1` rows. -/
theorem sum_take_rowLens_strictSublevel_eq_rowCount (t : YoungTableau lam)
    (ht : Monotone fun c : ↥lam.cells => (t c : ℕ)) (k i : ℕ) :
    ((lam.strictSublevel (fun c => (t c : ℕ)) ht k).rowLens.take (i + 1)).sum =
      rowCount t k i := by
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst, rowCount_def,
    ← Finset.card_map (t.symm.toEmbedding.trans (Function.Embedding.subtype _))]
  congr 1
  ext c
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_strictSublevel,
    Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.subtype_apply, rowIndex_def, Nat.lt_add_one_iff]
  constructor
  · rintro ⟨⟨hc, hk⟩, hi⟩
    exact ⟨t ⟨c, hc⟩, ⟨hk, by simpa using hi⟩, by simp⟩
  · rintro ⟨a, ⟨hk, hi⟩, rfl⟩
    exact ⟨⟨(t.symm a).property, by simpa using hk⟩, hi⟩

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
  have hmono : Monotone fun c : ↥lam.cells => (t.toTableau c : ℕ) :=
    (Fin.val_strictMono.comp t.strictMono_toTableau).monotone
  -- The labels of `s` below `k`, placed in the cells of `t`, lie in the diagram filled by the
  -- labels of `t` below `k`; count them there.
  have key := YoungDiagram.card_filter_le_sum_take_rowLens (lam.strictSublevel _ hmono k)
    (fun x : {x : Fin m.card // (x : ℕ) < k} => rowIndex s x)
    (fun x => (t.toTableau.symm (Fin.cast h x) : ℕ × ℕ))
    (fun x => YoungDiagram.mem_strictSublevel.mpr
      ⟨(t.toTableau.symm (Fin.cast h x)).property, by simpa using x.property⟩)
    (fun x y hxy => Subtype.ext (Fin.cast_injective h (t.toTableau.symm.injective
      (Subtype.ext hxy))))
    (fun x y hr hc => Subtype.ext (hst x y hr (by simpa only [colIndex_def] using hc))) (i + 1)
  have hs : (Finset.univ.filter fun x : {x : Fin m.card // (x : ℕ) < k} =>
      rowIndex s x < i + 1).card = rowCount s k i := by
    rw [rowCount_def, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp [and_comm]
  rwa [hs, sum_take_rowLens_strictSublevel_eq_rowCount] at key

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
