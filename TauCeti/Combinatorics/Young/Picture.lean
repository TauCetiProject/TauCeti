/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.ReadingOrder
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Pictures between skew shapes

Write cells as pairs `(i, j)`, row `i` and column `j`, with the rows numbered downwards. A cell `x`
is *weakly northwest* of `y` if `x ≤ y` componentwise, and *weakly southwest* of `y` if it lies in
the row of `y` or below, and in the column of `y` or to its left. A **picture** between two skew
shapes is a bijection `f` of their cells such that

* if `a` is weakly northwest of `b`, then `f a` is weakly southwest of `f b`;
* if `f a` is weakly northwest of `f b`, then `a` is weakly southwest of `b`.

The number of pictures between two skew shapes is the intertwining number of their skew Schur
functions.

The two conditions are symmetric in the two shapes, and the inverse of a picture is a picture
(`Equiv.isPicture_comp_symm_iff`). `TauCeti.IsPicture p q` states them for two maps
`p : ι → α × β` and `q : ι → γ × δ` that give the position of each element of an index type `ι` in
the one shape and in the other. A bijection `f` of cells is the case where `p` is the inclusion of
the first shape and `q a = f a`.

The main result describes pictures by the **reading order**, which reads the rows from the bottom
row up, each from left to right. A bijection `f` is a picture exactly when both `f` and its inverse
carry each strict northwest relation `a < b` to cells read in the order of `a` and `b`
(`Equiv.isPicture_coe_comp_iff_strictMono`, with the reading order given by `Prod.bottomUpLabel`).
In other words, when the cells of each shape are numbered in reading order, the filling of the first
shape with the number of `f a` in each cell `a`, and the filling of the second shape given in the
same way by the inverse of `f`, are both standard. This connects pictures with pairs of standard
tableaux whose reading words are inverse permutations. Skew shapes matter here only through being
order-connected: the result holds for any two injections of a finite type into products `α × β`,
with partially ordered rows `α` and linearly ordered columns `β`, whose ranges are order-connected
(`Function.Injective.isPicture_iff_toLex_lt`).

There is a mirrored form, with *northeast* in place of *southwest*. In it the reading order is
replaced by the one that reads the rows from the top row down, each from right to left, as in the
Littlewood--Richardson reading word. Its conditions are those of a picture after the order of both
coordinates of the second shape is reversed (`TauCeti.isPicture_map_toDual_comp_iff`), so it follows
from the first form (`Function.Injective.isPicture_map_toDual_comp_iff_toLex_lt`,
`Equiv.isPicture_map_toDual_comp_iff_strictMono`).

## Main definitions

* `TauCeti.IsPicture`: two maps into products satisfy the two conditions of a picture.

## Main results

* `Function.Injective.isPicture_iff_toLex_lt`: pictures in terms of the reading order, for finite
  order-connected sets in products of a partial order of rows and a linear order of columns.
* `Equiv.isPicture_coe_comp_iff_strictMono`: the same for a bijection between the cells of two skew
  shapes.
* `Equiv.isPicture_map_toDual_comp_iff_strictMono`: the mirrored form for skew shapes.

## References

* A. V. Zelevinsky, *A generalization of the Littlewood--Richardson rule and the
  Robinson--Schensted--Knuth correspondence*, J. Algebra 69 (1981), 82--94.
* S. Fomin and C. Greene, *A Littlewood--Richardson miscellany*, European J. Combin. 14 (1993),
  191--212.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Theorem A1.3.8, p. 435.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0, file
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/IntertwiningBijection.lean`.
  `Equiv.isPicture_coe_comp_iff_strictMono` corresponds to
  `EnumerativeCombinatorics.conditions_iff`. The proof adapts the descent of
  `EnumerativeCombinatorics.exists_symm_lt_and_lt_of_below` and
  `EnumerativeCombinatorics.not_lt_and_lt_of_below`, there for neighbouring cells of a column, and
  the reduction to rows and columns of `EnumerativeCombinatorics.isWeaklySW_of_isWeaklyNW`.
-/

public section

open Function OrderDual

namespace TauCeti

variable {ι κ α β γ δ : Type*}

/-- Two maps `p` and `q` from a type `ι` to products, whose points `(i, j)` are thought of as cells
in row `i` and column `j`, form a **picture** if `q a` is weakly southwest of `q b` whenever `p a`
is weakly northwest of `p b`, and `p a` is weakly southwest of `p b` whenever `q a` is weakly
northwest of `q b`. Here `x` is weakly northwest of `y` if `x ≤ y`, and weakly southwest of `y` if
`y.1 ≤ x.1` and `x.2 ≤ y.2`. -/
@[mk_iff]
structure IsPicture [LE α] [LE β] [LE γ] [LE δ] (p : ι → α × β) (q : ι → γ × δ) : Prop where
  /-- If `p a` is weakly northwest of `p b`, then `q a` is weakly southwest of `q b`. -/
  southwest_right : ∀ ⦃a b⦄, p a ≤ p b → (q b).1 ≤ (q a).1 ∧ (q a).2 ≤ (q b).2
  /-- If `q a` is weakly northwest of `q b`, then `p a` is weakly southwest of `p b`. -/
  southwest_left : ∀ ⦃a b⦄, q a ≤ q b → (p b).1 ≤ (p a).1 ∧ (p a).2 ≤ (p b).2

section LE

variable [LE α] [LE β] [LE γ] [LE δ] {p : ι → α × β} {q : ι → γ × δ}

/-- The conditions of a picture are symmetric in the two maps. -/
theorem IsPicture.symm (h : IsPicture p q) : IsPicture q p :=
  ⟨h.southwest_left, h.southwest_right⟩

/-- The conditions of a picture are symmetric in the two maps. -/
theorem isPicture_comm : IsPicture p q ↔ IsPicture q p :=
  ⟨.symm, .symm⟩

/-- A picture stays a picture when its index type is mapped to. -/
theorem IsPicture.comp (h : IsPicture p q) (g : κ → ι) : IsPicture (p ∘ g) (q ∘ g) :=
  ⟨fun _ _ hab => h.southwest_right hab, fun _ _ hab => h.southwest_left hab⟩

/-- Two maps form a picture exactly when they do after composition with a surjection `g` onto their
index type. In particular, being a picture does not depend on the names of the indices. -/
theorem _root_.Function.Surjective.isPicture_comp_iff {g : κ → ι} (hg : Surjective g) :
    IsPicture (p ∘ g) (q ∘ g) ↔ IsPicture p q :=
  ⟨fun h => by simpa [comp_assoc, (rightInverse_surjInv hg).comp_eq_id] using h.comp (surjInv hg),
    fun h => h.comp g⟩

/-- The inverse of a picture is a picture: for a bijection `f` of the index types, `p` and `q ∘ f`
form a picture exactly when `q` and `p ∘ f.symm` do. -/
theorem _root_.Equiv.isPicture_comp_symm_iff {q : κ → γ × δ} (f : ι ≃ κ) :
    IsPicture q (p ∘ f.symm) ↔ IsPicture p (q ∘ f) := by
  rw [← f.surjective.isPicture_comp_iff, isPicture_comm, comp_assoc, f.symm_comp_self, comp_id]

/-- **Mirrored pictures**: when the order of both coordinates of `q` is reversed, the conditions of
a picture say that `q a` is weakly northeast of `q b` whenever `p a` is weakly northwest of `p b`,
and that `p a` is weakly northeast of `p b` whenever `q a` is weakly northwest of `q b`. -/
theorem isPicture_map_toDual_comp_iff :
    IsPicture p (Prod.map toDual toDual ∘ q) ↔
      (∀ ⦃a b⦄, p a ≤ p b → (q a).1 ≤ (q b).1 ∧ (q b).2 ≤ (q a).2) ∧
        ∀ ⦃a b⦄, q a ≤ q b → (p a).1 ≤ (p b).1 ∧ (p b).2 ≤ (p a).2 := by
  simp only [isPicture_iff, comp_apply, Prod.map_fst, Prod.map_snd, toDual_le_toDual, Prod.le_def]
  exact and_congr_right fun _ => forall_comm

end LE

/-! ### Pictures and the reading order -/

/-- In a picture, if `p a < p b`, then `q a` comes before `q b` in the reading order, which reads
the rows from the bottom up, each from left to right. -/
theorem IsPicture.toLex_lt [Preorder α] [Preorder β] [PartialOrder γ] [Preorder δ]
    {p : ι → α × β} {q : ι → γ × δ} (h : IsPicture p q) {a b : ι} (hab : p a < p b) :
    toLex (toDual (q a).1, (q a).2) < toLex (toDual (q b).1, (q b).2) := by
  have hsw := h.southwest_right hab.le
  refine Prod.Lex.toLex_strictMono <|
    lt_of_le_not_ge ⟨toDual_le_toDual.mpr hsw.1, hsw.2⟩ fun h' => ?_
  have hqab : q a ≤ q b := ⟨toDual_le_toDual.mp h'.1, hsw.2⟩
  exact hab.not_ge ⟨(h.southwest_left hqab).1, (h.southwest_left ⟨hsw.1, h'.2⟩).2⟩

section ReadingOrder

variable [PartialOrder α] [LinearOrder β] [PartialOrder γ] [LinearOrder δ]
  {p : ι → α × β} {q : ι → γ × δ}

/-- One step of the descent for `Function.Injective.isPicture_iff_toLex_lt`. Let `p a` and `p b`
lie in one column, while `q b` lies strictly above and strictly to the left of `q a`. Then the cell
in the row of `q a` and the column of `q b` is `q x` for an index `x` such that `p x` lies strictly
above and strictly to the left of `p b`. -/
private theorem exists_northwest_of_column (hqc : (Set.range q).OrdConnected)
    (hpq : ∀ a b, p a < p b →
      toLex (toDual (q a).1, (q a).2) < toLex (toDual (q b).1, (q b).2))
    (hqp : ∀ a b, q a < q b →
      toLex (toDual (p a).1, (p a).2) < toLex (toDual (p b).1, (p b).2))
    {a b : ι} (hcol : (p a).2 = (p b).2)
    (h₁ : (q b).1 < (q a).1) (h₂ : (q b).2 < (q a).2) :
    ∃ x, q x = ((q a).1, (q b).2) ∧ (p x).1 < (p b).1 ∧ (p x).2 < (p b).2 := by
  obtain ⟨x, hx⟩ :=
    hqc.mk_mem_of_le (Set.mem_range_self b) (Set.mem_range_self a) ⟨h₁.le, h₂.le⟩
  have hbx := hqp b x
  have hxa := hqp x a
  have hax := hpq a x
  have hbx' := hpq b x
  simp only [Prod.Lex.toLex_lt_toLex, toDual_lt_toDual, toDual_inj, Prod.lt_iff, hx]
    at hbx hxa hax hbx'
  refine ⟨x, hx, ?_⟩
  grind

/-- If `p a` and `p b` lie in one column, then `q b` does not lie both strictly above and strictly
to the left of `q a`. -/
private theorem not_northwest_of_column [Finite ι] (hpc : (Set.range p).OrdConnected)
    (hqc : (Set.range q).OrdConnected)
    (hpq : ∀ a b, p a < p b →
      toLex (toDual (q a).1, (q a).2) < toLex (toDual (q b).1, (q b).2))
    (hqp : ∀ a b, q a < q b →
      toLex (toDual (p a).1, (p a).2) < toLex (toDual (p b).1, (p b).2))
    {a b : ι} (hcol : (p a).2 = (p b).2) :
    ¬ ((q b).1 < (q a).1 ∧ (q b).2 < (q a).2) := by
  intro hab
  -- From a counterexample in the leftmost column, two steps of `exists_northwest_of_column`, one
  -- for `p` and `q` and one for `q` and `p`, give a counterexample in a column further to the left.
  let s : Set ι := {a | ∃ b, (p a).2 = (p b).2 ∧ (q b).1 < (q a).1 ∧ (q b).2 < (q a).2}
  obtain ⟨a, ⟨b, hcol, h₁, h₂⟩, hmin⟩ :=
    Set.exists_min_image s (fun a => (p a).2) s.toFinite ⟨a, b, hcol, hab⟩
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_northwest_of_column hqc hpq hqp hcol h₁ h₂
  obtain ⟨y, hy, hy₁, hy₂⟩ := exists_northwest_of_column (a := b) (b := x) hpc hqp hpq
    (by rw [hx]) hx₁ hx₂
  refine (hmin x ⟨y, by rw [hy], hy₁, hy₂⟩).not_gt ?_
  rwa [hcol]

/-- If `p a < p b` puts `q a` before `q b` in the reading order, and `q a < q b` puts `p a` before
`p b`, then `p a ≤ p b` puts `q a` weakly southwest of `q b`. -/
private theorem southwest_of_toLex_lt [Finite ι] (hp : Injective p)
    (hpc : (Set.range p).OrdConnected) (hqc : (Set.range q).OrdConnected)
    (hpq : ∀ a b, p a < p b →
      toLex (toDual (q a).1, (q a).2) < toLex (toDual (q b).1, (q b).2))
    (hqp : ∀ a b, q a < q b →
      toLex (toDual (p a).1, (p a).2) < toLex (toDual (p b).1, (p b).2))
    ⦃a b : ι⦄ (hab : p a ≤ p b) : (q b).1 ≤ (q a).1 ∧ (q a).2 ≤ (q b).2 := by
  -- It is enough to treat cells in one row and cells in one column.
  have h : (toDual (q a).1, (q a).2) ≤ (toDual (q b).1, (q b).2) := by
    refine hpc.apply_le_apply_of_le (g := fun a => (toDual (q a).1, (q a).2)) hp
      (fun c d hrow hlt => ?_) (fun c d hcol hlt => ?_) hab
    · have hcd := hpq c d (Prod.lt_iff.mpr (.inr ⟨hrow.le, hlt⟩))
      have hdc := hqp d c
      simp only [Prod.Lex.toLex_lt_toLex, toDual_lt_toDual, toDual_inj, Prod.lt_iff] at hcd hdc
      simp only [Prod.mk_le_mk, toDual_le_toDual]
      grind
    · have hcd := hpq c d (Prod.lt_iff.mpr (.inl ⟨hlt, hcol.le⟩))
      have hnot := not_northwest_of_column hpc hqc hpq hqp hcol
      rw [Prod.Lex.toLex_lt_toLex, toDual_lt_toDual, toDual_inj] at hcd
      simp only [Prod.mk_le_mk, toDual_le_toDual]
      grind
  exact ⟨toDual_le_toDual.mp h.1, h.2⟩

/-- **Pictures in terms of the reading order.** Let `p` and `q` be injections of a finite type into
products of a partial order (the rows) and a linear order (the columns), with order-connected
ranges. They form a picture exactly when `q a` comes before `q b` in the reading order for all
`p a < p b`, and `p a` comes before `p b` for all `q a < q b`. The reading order reads the rows from
the bottom up, each from left to right; it is the lexicographic order for the reversed order of the
rows. -/
theorem _root_.Function.Injective.isPicture_iff_toLex_lt [Finite ι]
    (hp : Injective p) (hq : Injective q)
    (hpc : (Set.range p).OrdConnected) (hqc : (Set.range q).OrdConnected) :
    IsPicture p q ↔
      (∀ a b, p a < p b →
        toLex (toDual (q a).1, (q a).2) < toLex (toDual (q b).1, (q b).2)) ∧
      ∀ a b, q a < q b →
        toLex (toDual (p a).1, (p a).2) < toLex (toDual (p b).1, (p b).2) := by
  refine ⟨fun h => ⟨fun _ _ => h.toLex_lt, fun _ _ => h.symm.toLex_lt⟩, fun ⟨hpq, hqp⟩ => ?_⟩
  exact ⟨southwest_of_toLex_lt hp hpc hqc hpq hqp, southwest_of_toLex_lt hq hqc hpc hqp hpq⟩

/-- **Mirrored pictures in terms of the reading order.** Let `p` and `q` be injections of a finite
type into products of a partial order (the rows) and a linear order (the columns), with
order-connected ranges. They form a mirrored picture, with northeast in place of southwest
(`isPicture_map_toDual_comp_iff`), exactly when `q a` comes before `q b` for all `p a < p b`, and
`p a` comes before `p b` for all `q a < q b`, where now the rows are read from the top down, each
from right to left. -/
theorem _root_.Function.Injective.isPicture_map_toDual_comp_iff_toLex_lt [Finite ι]
    (hp : Injective p) (hq : Injective q)
    (hpc : (Set.range p).OrdConnected) (hqc : (Set.range q).OrdConnected) :
    IsPicture p (Prod.map toDual toDual ∘ q) ↔
      (∀ a b, p a < p b →
        toLex ((q a).1, toDual (q a).2) < toLex ((q b).1, toDual (q b).2)) ∧
      ∀ a b, q a < q b →
        toLex ((p a).1, toDual (p a).2) < toLex ((p b).1, toDual (p b).2) := by
  -- By definition, this range is the preimage of the range of `q` under `ofDual`, and the product
  -- of the dual orders is the dual of the product order.
  have hrange : (Set.range (Prod.map toDual toDual ∘ q)).OrdConnected := hqc.dual
  rw [hp.isPicture_iff_toLex_lt ((toDual.injective.prodMap toDual.injective).comp hq) hpc hrange]
  simp only [Prod.Lex.toLex_lt_toLex, comp_apply, Prod.map_fst, Prod.map_snd, toDual_lt_toDual,
    toDual_inj, Prod.lt_iff, toDual_le_toDual]
  refine and_congr_right fun _ => forall_comm.trans ?_
  simp only [eq_comm]

end ReadingOrder

/-! ### Pictures between skew shapes -/

section Skew

variable {μ ν ρ σ : YoungDiagram}

/-- **A bijection `f` between the cells of two skew shapes is a picture exactly when `f` and its
inverse are strictly monotone** from the product order of the cells to the reading order, which
reads the rows from the bottom up, each from left to right. -/
theorem _root_.Equiv.isPicture_coe_comp_iff_strictMono
    (f : ↥(ν.cells \ μ.cells) ≃ ↥(σ.cells \ ρ.cells)) :
    IsPicture Subtype.val (Subtype.val ∘ f) ↔
      StrictMono (fun a => (f a).val.bottomUpLabel) ∧
        StrictMono fun b => (f.symm b).val.bottomUpLabel := by
  rw [Subtype.val_injective.isPicture_iff_toLex_lt (Subtype.val_injective.comp f.injective)
    (μ.ordConnected_range_coe_cells_sdiff ν)
    (by simpa using ρ.ordConnected_range_coe_cells_sdiff σ)]
  refine and_congr ?_ (Iff.trans ?_ f.surjective.forall₂.symm)
  · simp only [StrictMono, comp_apply, Subtype.coe_lt_coe, Prod.bottomUpLabel_apply]
  · simp only [comp_apply, Equiv.symm_apply_apply, Subtype.coe_lt_coe, Prod.bottomUpLabel_apply]

/-- **Mirrored pictures between skew shapes**: a bijection `f` between the cells of two skew shapes
satisfies the conditions of a picture with northeast in place of southwest exactly when `f` and its
inverse are strictly monotone from the product order of the cells to the order that reads the rows
from the top down, each from right to left. -/
theorem _root_.Equiv.isPicture_map_toDual_comp_iff_strictMono
    (f : ↥(ν.cells \ μ.cells) ≃ ↥(σ.cells \ ρ.cells)) :
    IsPicture Subtype.val (Prod.map toDual toDual ∘ Subtype.val ∘ f) ↔
      StrictMono (fun a => toLex ((f a).val.1, toDual (f a).val.2)) ∧
        StrictMono fun b => toLex ((f.symm b).val.1, toDual (f.symm b).val.2) := by
  rw [Subtype.val_injective.isPicture_map_toDual_comp_iff_toLex_lt
    (Subtype.val_injective.comp f.injective)
    (μ.ordConnected_range_coe_cells_sdiff ν)
    (by simpa using ρ.ordConnected_range_coe_cells_sdiff σ)]
  refine and_congr ?_ (Iff.trans ?_ f.surjective.forall₂.symm)
  · simp only [StrictMono, comp_apply, Subtype.coe_lt_coe]
  · simp only [comp_apply, Equiv.symm_apply_apply, Subtype.coe_lt_coe]

end Skew

end TauCeti
