/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Order.Preorder.StrictRank
import Mathlib.Order.Interval.Finset.Fin

/-!
# The complementary labelling of a finite poset

For a labelling `γ : P → L` of a finite set `P` by a preorder `L`, the **complementary labelling**
`TauCeti.complLabel γ` sends `t` to the number of elements `s` with `γ t < γ s`: it is the strict
rank `TauCeti.strictRank` of `γ` read in the dual order (`TauCeti.complLabel_eq_strictRank`). It
reverses strict inequalities between labels (`TauCeti.complLabel_lt_complLabel_of_lt`), so it is
dual natural when `γ` is natural and natural when `γ` is dual natural (`StrictMono.complLabel`,
`StrictAnti.complLabel`), and its values are below `p = |P|` (`TauCeti.complLabel_lt_card`).

For labels in a linear order, it compares elements in exactly the reverse of the order of `γ`
(`TauCeti.complLabel_lt_complLabel_iff`). There, for an injective labelling it is injective
(`TauCeti.complLabel_injective`), so it takes the values `0, …, p - 1`, in the reverse of the order
of `γ`; for a bijection `γ : P ≃ Fin p` it is `t ↦ p - 1 - γ t` (`TauCeti.complLabel_equiv_apply`),
and in general the complementary labelling of `complLabel γ` is the strict rank of `γ`, which ranks
the elements in the order of `γ` (`TauCeti.complLabel_complLabel_eq_strictRank`).

Two uses of the complementary labelling:

* **Order-reversing P-partitions.** Stanley's *Enumerative Combinatorics* works with
  order-reversing `(P, ω)`-partitions: maps `f` with `f t ≤ f s` for `s ≤ t`, and `f t < f s` for
  `s < t` with `ω t < ω s`. These are exactly the `(Pᵒᵈ, complLabel ω)`-partitions in the
  order-preserving convention of `TauCeti.IsPPartition`, read on the dual poset with the
  complementary labelling, for labels in a linear order
  (`TauCeti.isPPartition_orderDual_complLabel_iff`). For an injective `ω`, passing to `Pᵒᵈ`
  without complementing the labels would exchange the weak and the strict inequalities.
* **Complementary descent sets.** For labels in a linear order, if the label word `γ ∘ u` of a
  word `u` in the elements of `P` is injective, then the label word `complLabel γ ∘ u` descends
  exactly at the positions where `γ ∘ u` ascends (`TauCeti.descentSet_complLabel_comp`). In
  particular, for an injective `γ`, the label words of a linear extension for `γ` and for
  `complLabel γ` have complementary descent sets in `{0, …, p - 2}`.

## Main definitions

* `TauCeti.complLabel γ`: the complementary labelling `t ↦ #{s | γ t < γ s}`.

## Main results

* `TauCeti.complLabel_lt_complLabel_iff`: for labels in a linear order, the complementary
  labelling reverses the order of `γ`.
* `TauCeti.isPPartition_complLabel_iff`: the P-partitions for `complLabel γ` are those for `γ`
  with the labels compared in the reversed order.
* `TauCeti.isPPartition_orderDual_complLabel_iff`: the translation from the order-reversing
  convention.
* `TauCeti.descentSet_complLabel_comp`: the label words of `complLabel γ` have the complementary
  descent sets.
* `TauCeti.complLabel_equiv_apply`: the complementary labelling of a bijection `P ≃ Fin p`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University
  Press, 2012, Definition 3.15.1 and §3.15.3 (the complementary labelling).
* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* I. M. Gessel, *A historical survey of P-partitions*, in *The Mathematical Legacy of Richard P.
  Stanley*, American Mathematical Society, 2016, §2; arXiv:1506.03508.
* AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
  (Apache-2.0), formalizes Stanley's order-reversing convention (`IsPOmegaPartition`,
  `EnumerativeCombinatorics/Definitions.lean`) and the complementary labelling
  (`PPartition/Reciprocity.lean`); the statements here are in the order-preserving convention.
-/

public section

namespace TauCeti

open Finset Function

variable {P L : Type*} [Fintype P]

section Preorder

variable [Preorder L] [DecidableLT L] {γ : P → L}

/-- The **complementary labelling** of a labelling `γ : P → L` of a finite set: `t` is sent to the
number of elements `s` with `γ t < γ s`, the strict rank of `γ t` in the dual order. It reverses
strict inequalities between labels (`TauCeti.complLabel_lt_complLabel_of_lt`); for labels in a
linear order it compares elements in exactly the reverse of the order of `γ`
(`TauCeti.complLabel_lt_complLabel_iff`). -/
def complLabel (γ : P → L) : P → ℕ :=
  strictRank (OrderDual.toDual ∘ γ)

/-- The complementary labelling is the strict rank of the labelling read in the dual order. -/
theorem complLabel_eq_strictRank (γ : P → L) :
    complLabel γ = strictRank (OrderDual.toDual ∘ γ) := (rfl)

/-- The complementary labelling sends `t` to the number of elements `s` with `γ t < γ s`. -/
theorem complLabel_def (γ : P → L) (t : P) : complLabel γ t = #{s | γ t < γ s} :=
  strictRank_def _ t

/-- The complementary labelling takes values below the number of elements, since `t` itself is not
counted in `complLabel γ t`. -/
@[simp]
theorem complLabel_lt_card (t : P) : complLabel γ t < Fintype.card P :=
  strictRank_lt_card _ t

/-- The complementary labelling reverses strict inequalities between labels. For labels in a
linear order this is an equivalence (`TauCeti.complLabel_lt_complLabel_iff`). -/
theorem complLabel_lt_complLabel_of_lt {s t : P} (h : γ t < γ s) :
    complLabel γ s < complLabel γ t :=
  strictRank_lt_strictRank_of_lt (x := OrderDual.toDual ∘ γ) h

/-- The complementary labelling reverses inequalities between labels. For labels in a linear order
this is an equivalence (`TauCeti.complLabel_le_complLabel_iff`). -/
theorem complLabel_le_complLabel_of_le {s t : P} (h : γ t ≤ γ s) :
    complLabel γ s ≤ complLabel γ t :=
  strictRank_le_strictRank_of_le (x := OrderDual.toDual ∘ γ) h

/-- **A natural labelling has a dual natural complementary labelling.** -/
theorem _root_.StrictMono.complLabel [Preorder P] (hγ : StrictMono γ) :
    StrictAnti (complLabel γ) :=
  fun _ _ hst => complLabel_lt_complLabel_of_lt (hγ hst)

/-- **A dual natural labelling has a natural complementary labelling.** -/
theorem _root_.StrictAnti.complLabel [Preorder P] (hγ : StrictAnti γ) :
    StrictMono (complLabel γ) :=
  fun _ _ hst => complLabel_lt_complLabel_of_lt (hγ hst)

end Preorder

section LinearOrder

variable [LinearOrder L] {γ : P → L}

/-- **The complementary labelling reverses the order of the labels.** -/
@[simp]
theorem complLabel_lt_complLabel_iff {s t : P} : complLabel γ s < complLabel γ t ↔ γ t < γ s :=
  strictRank_lt_strictRank_iff (x := OrderDual.toDual ∘ γ)

/-- The complementary labelling reverses the order of the labels. -/
@[simp]
theorem complLabel_le_complLabel_iff {s t : P} : complLabel γ s ≤ complLabel γ t ↔ γ t ≤ γ s :=
  strictRank_le_strictRank_iff (x := OrderDual.toDual ∘ γ)

/-- Two elements have the same complementary label exactly when they have the same label. -/
@[simp]
theorem complLabel_eq_complLabel_iff {s t : P} : complLabel γ s = complLabel γ t ↔ γ s = γ t :=
  strictRank_eq_strictRank_iff (x := OrderDual.toDual ∘ γ)

/-- For labels in a linear order, the complementary labelling of an injective labelling is
injective. -/
theorem complLabel_injective (hγ : Injective γ) : Injective (complLabel γ) := fun _ _ h =>
  hγ (complLabel_eq_complLabel_iff.mp h)

/-- **The complementary labelling of the complementary labelling** is the strict rank of `γ`: it
sends `t` to the number `#{s | γ s < γ t}` of elements with a smaller label, so it compares
elements in the order of `γ` (`TauCeti.strictRank_lt_strictRank_iff`). -/
@[simp]
theorem complLabel_complLabel_eq_strictRank : complLabel (complLabel γ) = strictRank γ :=
  funext fun t => by
    simp only [complLabel_def (complLabel γ), complLabel_lt_complLabel_iff, strictRank_def]

/-- **The P-partitions for the complementary labelling** are those for `γ` with the labels compared
in the reversed order. -/
theorem isPPartition_complLabel_iff [PartialOrder P] {σ : Type*} [Preorder σ] {f : P → σ} :
    IsPPartition (complLabel γ) f ↔ IsPPartition (OrderDual.toDual ∘ γ) f :=
  isPPartition_congr_label_of_lt fun _ _ _ => by
    rw [complLabel_lt_complLabel_iff, comp_apply, comp_apply, OrderDual.toDual_lt_toDual]

/-- **Order-reversing P-partitions as P-partitions of the dual poset.** For a labelling `ω` of a
finite poset `P`, a function `f : P → σ` is order-reversing, with `f t < f s` whenever `s < t` and
`ω t < ω s`, exactly when `f`, read on the dual poset `Pᵒᵈ`, is a partition for the
complementary labelling `complLabel ω`. The order-reversing maps are Stanley's
`(P, ω)`-partitions in *Enumerative Combinatorics*. -/
theorem isPPartition_orderDual_complLabel_iff [PartialOrder P] {σ : Type*} [Preorder σ]
    {ω : P → L} {f : P → σ} :
    IsPPartition (complLabel ω ∘ OrderDual.ofDual : Pᵒᵈ → ℕ) (f ∘ OrderDual.ofDual) ↔
      Antitone f ∧ ∀ ⦃s t⦄, s < t → ω t < ω s → f t < f s :=
  ⟨fun h => ⟨monotone_comp_ofDual_iff.mp h.monotone, fun _ _ hst hω =>
      h.lt (OrderDual.toDual_lt_toDual.mpr hst) (complLabel_lt_complLabel_iff.mpr hω)⟩,
    fun ⟨hf, h⟩ => ⟨monotone_comp_ofDual_iff.mpr hf, fun _ _ hst hω =>
      h hst (complLabel_lt_complLabel_iff.mp hω)⟩⟩

/-- The label words of the complementary labelling descend at the same positions as the words of
`γ` with the labels compared in the reversed order. -/
theorem descentSet_complLabel_comp_eq_toDual_comp {n : ℕ} (u : Fin n → P) :
    descentSet (complLabel γ ∘ u) = descentSet (OrderDual.toDual ∘ γ ∘ u) := by
  ext i
  simp only [mem_descentSet, comp_apply, complLabel_lt_complLabel_iff,
    OrderDual.toDual_lt_toDual]

/-- **The label words of the complementary labelling have the complementary descent sets**: if
the label word `γ ∘ u` of a word `u : Fin n → P` is injective, then `complLabel γ ∘ u` descends
exactly at the positions `i ≤ n - 2` where `γ ∘ u` ascends. This applies to the linear extensions
of `P`, for an injective labelling `γ`. -/
theorem descentSet_complLabel_comp {n : ℕ} {u : Fin n → P} (hu : Injective (γ ∘ u)) :
    descentSet (complLabel γ ∘ u) = range (n - 1) \ descentSet (γ ∘ u) := by
  rw [descentSet_complLabel_comp_eq_toDual_comp, descentSet_toDual_comp hu]

end LinearOrder

/-- **The complementary labelling of a bijection `γ : P ≃ Fin n`** is `t ↦ n - 1 - γ t`, the value
of `γ t` reflected in `Fin n`. So the label words `complLabel γ ∘ w` of the linear extensions are
the complements `i ↦ n - 1 - u i` of the label words `u = γ ∘ w`. -/
@[simp]
theorem complLabel_equiv_apply {n : ℕ} (γ : P ≃ Fin n) (t : P) :
    complLabel γ t = (γ t).rev := by
  rw [complLabel_def, Fin.val_rev, show n - ((γ t : ℕ) + 1) = n - 1 - γ t by omega,
    ← Fin.card_Ioi]
  refine card_nbij' γ γ.symm (fun s hs => ?_) (fun i hi => ?_) (fun s _ => by simp)
    fun i _ => by simp
  · simpa using hs
  · simpa using hi

end TauCeti
