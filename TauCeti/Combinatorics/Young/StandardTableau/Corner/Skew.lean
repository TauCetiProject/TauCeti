/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

/-!
# The corner recursion for standard skew tableaux

The largest label of a standard tableau of a nonempty skew shape `outer / inner` sits at a corner
of `outer` (`TauCeti.SkewStandardYoungTableau.isCorner_maxCell`): a cell of `outer` to its right
or below it would be a skew cell carrying a larger label. Deleting that corner leaves a standard
tableau of the skew shape `(outer - c) / inner`, and labelling a corner `c` of `outer` with the
new largest label inverts this. Summing over the corners gives the **corner recursion**

`#SYT(outer / inner) = ∑ c ∈ corners outer, #SYT((outer - c) / inner)`

when `outer` has more cells than `inner` (`TauCeti.SkewStandardYoungTableau.card_eq_sum_corners`).
A corner of `outer` lying in `inner` contributes nothing, since `inner` is then not contained in
`outer - c`. For `inner = ∅` this is the corner recursion `TauCeti.standardCount_eq_sum_corners`
of straight shapes. It is the combinatorial side of the branching rule `h₁^⊥ s_(λ/μ) =
∑_c s_((λ - c)/μ)`, by which `⟨s_(λ/μ), h₁ⁿ⟩` counts the standard tableaux of shape `λ/μ`.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.maxCell`: the cell carrying the largest label.
* `TauCeti.SkewStandardYoungTableau.restrict`: delete the corner carrying the largest label.
* `TauCeti.SkewStandardYoungTableau.extend`: the inverse, labelling a corner of the outer diagram
  with the largest label.
* `TauCeti.SkewStandardYoungTableau.sigmaCornerEquiv`: the decomposition of the standard tableaux
  of a nonempty skew shape over the corners carrying their largest label.

## Main results

* `TauCeti.SkewStandardYoungTableau.isCorner_maxCell`: the largest label sits at a corner of the
  outer diagram.
* `TauCeti.SkewStandardYoungTableau.card_eq_sum_corners`: the corner recursion.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Sections 1.1 and 2.1.
-/

public section

namespace TauCeti

namespace SkewStandardYoungTableau

open YoungDiagram

variable {inner outer : YoungDiagram} {c : ℕ × ℕ}

/-- The number of skew cells is the difference of the sizes of the two diagrams. -/
private theorem card_cells_sdiff (h : inner ≤ outer) :
    Fintype.card ↥(outer.cells \ inner.cells) = outer.card - inner.card := by
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset (cells_subset_iff.mpr h)]

/-! ### The cell carrying the largest label -/

/-- The cell of a standard tableau of a nonempty skew shape `outer / inner` that carries the
largest label, `|outer| - |inner| - 1`. -/
def maxCell (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) : ℕ × ℕ :=
  (T.labeling.symm ⟨outer.card - inner.card - 1, by omega⟩ : ↥(outer.cells \ inner.cells))

/-- The cell carrying the largest label is a skew cell. -/
theorem maxCell_mem_sdiff (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) :
    maxCell h T ∈ outer.cells \ inner.cells :=
  (T.labeling.symm _).property

/-- The label at `TauCeti.SkewStandardYoungTableau.maxCell` is the largest one. -/
theorem apply_maxCell (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) :
    (T ⟨maxCell h T, maxCell_mem_sdiff h T⟩).val + 1 = outer.card - inner.card := by
  have hT : T ⟨maxCell h T, maxCell_mem_sdiff h T⟩ = ⟨outer.card - inner.card - 1, by omega⟩ :=
    T.labeling.apply_symm_apply _
  rw [hT, Fin.val_mk]
  omega

/-- A cell carries the largest label exactly when it is the cell
`TauCeti.SkewStandardYoungTableau.maxCell`. -/
theorem maxCell_eq_iff (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer)
    (hc : c ∈ outer.cells \ inner.cells) :
    maxCell h T = c ↔ (T ⟨c, hc⟩).val + 1 = outer.card - inner.card := by
  refine ⟨fun hm => ?_, fun hT => ?_⟩
  · subst hm
    exact apply_maxCell h T
  · have hval : T ⟨c, hc⟩ = T ⟨maxCell h T, maxCell_mem_sdiff h T⟩ :=
      Fin.ext (by have := apply_maxCell h T; omega)
    exact (congrArg Subtype.val (T.bijective.injective hval)).symm

/-- **The largest label of a standard skew tableau sits at a corner of the outer diagram.** A cell
of the outer diagram weakly after it is not in the inner diagram, which is a lower set, so the
cell to its right or below it would be a skew cell carrying a strictly larger label. -/
theorem isCorner_maxCell (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) :
    outer.IsCorner (maxCell h T) := by
  have hm := maxCell_mem_sdiff h T
  -- No skew cell carries a label larger than the largest one.
  have hbig (d : ℕ × ℕ) (hd : d ∈ outer.cells \ inner.cells) : ¬T ⟨_, hm⟩ < T ⟨d, hd⟩ := by
    have := apply_maxCell h T
    have := (T ⟨d, hd⟩).isLt
    rw [Fin.lt_def]
    omega
  have hskew (d : ℕ × ℕ) (hd : d ∈ outer) (hle : maxCell h T ≤ d) : d ∈ outer.cells \ inner.cells :=
    Finset.mem_sdiff.mpr ⟨hd, fun hdi => (Finset.mem_sdiff.mp hm).2 (inner.isLowerSet hle hdi)⟩
  refine (isCorner_def outer _).mpr ⟨(Finset.mem_sdiff.mp hm).1, fun hd => ?_, fun hd => ?_⟩
  · exact hbig _ (hskew _ hd (Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩))
      (T.row_strict _ _ rfl (Nat.lt_succ_self _))
  · exact hbig _ (hskew _ hd (Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩))
      (T.col_strict _ _ rfl (Nat.lt_succ_self _))

/-! ### Deleting the corner carrying the largest label -/

/-- A skew cell of `(outer - c) / inner` is a skew cell of `outer / inner`. -/
private theorem mem_sdiff_of_mem_erase {d : ℕ × ℕ} (hd : d ∈ (outer.erase c).cells \ inner.cells) :
    d ∈ outer.cells \ inner.cells :=
  Finset.mem_sdiff.mpr ⟨mem_of_mem_erase (Finset.mem_sdiff.mp hd).1, (Finset.mem_sdiff.mp hd).2⟩

/-- A skew cell of `outer / inner` other than `c` is a skew cell of `(outer - c) / inner`. -/
private theorem mem_erase_sdiff (hc : outer.IsCorner c) {d : ℕ × ℕ}
    (hd : d ∈ outer.cells \ inner.cells) (hdc : d ≠ c) :
    d ∈ (outer.erase c).cells \ inner.cells :=
  Finset.mem_sdiff.mpr ⟨hc.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp hd).1, hdc⟩,
    (Finset.mem_sdiff.mp hd).2⟩

/-- Erasing a corner of the outer diagram outside the inner one removes one skew cell. -/
private theorem card_sub_card_erase (hc : outer.IsCorner c) (hle : inner ≤ outer.erase c) :
    outer.card - inner.card = (outer.erase c).card - inner.card + 1 := by
  have := hc.card_erase
  have : inner.card ≤ (outer.erase c).card := Finset.card_le_card (cells_subset_iff.mpr hle)
  omega

/-- Once the corner `c` carries the largest label, every other skew cell carries a label below
the number of cells of `(outer - c) / inner`. -/
private theorem restrict_lt (hc : outer.IsCorner c) (T : SkewStandardYoungTableau inner outer)
    (hci : c ∉ inner)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩).val + 1 = outer.card - inner.card)
    (d : ↥((outer.erase c).cells \ inner.cells)) :
    (T ⟨d.val, mem_sdiff_of_mem_erase d.property⟩).val < (outer.erase c).card - inner.card := by
  have hne : T ⟨d.val, mem_sdiff_of_mem_erase d.property⟩ ≠
      T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩ := fun h =>
    (hc.mem_erase_iff.mp (Finset.mem_sdiff.mp d.property).1).2
      (congrArg Subtype.val (T.bijective.injective h))
  have := Fin.val_ne_of_ne hne
  have := (T ⟨d.val, mem_sdiff_of_mem_erase d.property⟩).isLt
  have := card_sub_card_erase hc (le_erase_of_notMem T.le hci)
  omega

/-- **Deleting the corner carrying the largest label** from a standard skew tableau. The corner
`c` and the fact that it carries the largest label are parameters rather than being read off `T`,
so that the shape of the result does not depend on `T`. -/
noncomputable def restrict (hc : outer.IsCorner c) (T : SkewStandardYoungTableau inner outer)
    (hci : c ∉ inner)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩).val + 1 = outer.card - inner.card) :
    SkewStandardYoungTableau inner (outer.erase c) where
  le := le_erase_of_notMem T.le hci
  labeling := Equiv.ofBijective
    (fun d => ⟨(T ⟨d.val, mem_sdiff_of_mem_erase d.property⟩).val, restrict_lt hc T hci hT d⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab => by
        have h : T ⟨a.val, mem_sdiff_of_mem_erase a.property⟩ =
            T ⟨b.val, mem_sdiff_of_mem_erase b.property⟩ := by
          have hab' := congrArg Fin.val hab
          exact Fin.ext hab'
        have hv := congrArg Subtype.val (T.bijective.injective h)
        exact Subtype.ext hv, by
        rw [card_cells_sdiff (le_erase_of_notMem T.le hci), Fintype.card_fin]⟩
  row_strict' a b hi hj := T.row_strict _ _ hi hj
  col_strict' a b hj hi := T.col_strict _ _ hj hi

/-- Deleting the corner carrying the largest label leaves every other label unchanged. -/
@[simp]
theorem restrict_apply_val (hc : outer.IsCorner c) (T : SkewStandardYoungTableau inner outer)
    (hci : c ∉ inner)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩).val + 1 = outer.card - inner.card)
    (d : ↥((outer.erase c).cells \ inner.cells)) (hd : d.val ∈ outer.cells \ inner.cells) :
    (restrict hc T hci hT d).val = (T ⟨d.val, hd⟩).val :=
  (rfl)

/-! ### Restoring a corner with the largest label -/

/-- The corner `c` erased from the outer diagram lies outside the inner diagram. -/
private theorem notMem_inner (U : SkewStandardYoungTableau inner (outer.erase c)) : c ∉ inner :=
  fun h => notMem_erase (U.le h)

/-- The labelling underlying `TauCeti.SkewStandardYoungTableau.extend`: the corner `c` gets the
largest label and every other skew cell keeps its label. -/
private def extendLabel (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (d : ↥(outer.cells \ inner.cells)) :
    Fin (outer.card - inner.card) :=
  if hd : d.val = c then
    ⟨(outer.erase c).card - inner.card, by have := card_sub_card_erase hc U.le; omega⟩
  else
    ⟨(U ⟨d.val, mem_erase_sdiff hc d.property hd⟩).val, by
      have := (U ⟨d.val, mem_erase_sdiff hc d.property hd⟩).isLt
      have := card_sub_card_erase hc U.le
      omega⟩

private theorem extendLabel_of_eq (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (d : ↥(outer.cells \ inner.cells))
    (hd : d.val = c) : (extendLabel hc U d).val = (outer.erase c).card - inner.card := by
  rw [extendLabel, dite_eq_left hd]

private theorem extendLabel_of_ne (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (d : ↥(outer.cells \ inner.cells))
    (hd : d.val ≠ c) :
    (extendLabel hc U d).val = (U ⟨d.val, mem_erase_sdiff hc d.property hd⟩).val := by
  rw [extendLabel, dite_eq_right hd]

/-- Restoring the corner labels distinct skew cells by distinct labels. -/
private theorem extendLabel_injective (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) :
    Function.Injective (extendLabel hc U) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  by_cases ha : a.val = c <;> by_cases hb : b.val = c
  · exact Subtype.ext (ha.trans hb.symm)
  · rw [extendLabel_of_eq hc U a ha, extendLabel_of_ne hc U b hb] at hv
    have := (U ⟨b.val, mem_erase_sdiff hc b.property hb⟩).isLt
    omega
  · rw [extendLabel_of_ne hc U a ha, extendLabel_of_eq hc U b hb] at hv
    have := (U ⟨a.val, mem_erase_sdiff hc a.property ha⟩).isLt
    omega
  · rw [extendLabel_of_ne hc U a ha, extendLabel_of_ne hc U b hb] at hv
    have hv' := congrArg Subtype.val (U.bijective.injective (Fin.ext hv))
    exact Subtype.ext hv'

/-- Restoring the corner keeps the labels strictly increasing from a skew cell to a distinct skew
cell weakly after it, provided `U` does so on the cells other than the corner. Every skew cell
weakly after the corner is the corner itself, which carries the largest label. -/
private theorem extendLabel_lt (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (a b : ↥(outer.cells \ inner.cells))
    (hab : a.val ≤ b.val) (hne : a.val ≠ b.val)
    (hU : ∀ (ha : a.val ≠ c) (hb : b.val ≠ c), U ⟨a.val, mem_erase_sdiff hc a.property ha⟩ <
      U ⟨b.val, mem_erase_sdiff hc b.property hb⟩) :
    extendLabel hc U a < extendLabel hc U b := by
  have ha : a.val ≠ c := fun h => hne (h.trans
    (hc.eq_of_le (Finset.mem_sdiff.mp b.property).1 (h ▸ hab)).symm)
  rw [Fin.lt_def, extendLabel_of_ne hc U a ha]
  by_cases hb : b.val = c
  · rw [extendLabel_of_eq hc U b hb]
    exact (U _).isLt
  · rw [extendLabel_of_ne hc U b hb]
    exact Fin.lt_def.mp (hU ha hb)

/-- **Restoring a corner with the largest label**: the standard skew tableau of shape
`outer / inner` obtained from one of shape `(outer - c) / inner` by labelling the corner `c` with
`|outer - c| - |inner|`. -/
noncomputable def extend (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) :
    SkewStandardYoungTableau inner outer where
  le := U.le.trans (erase_le outer c)
  labeling := Equiv.ofBijective (extendLabel hc U) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨extendLabel_injective hc U, by
      rw [card_cells_sdiff (U.le.trans (erase_le outer c)), Fintype.card_fin]⟩
  row_strict' a b hi hj := extendLabel_lt hc U a b (Prod.le_def.mpr ⟨hi.le, hj.le⟩)
    (fun h => hj.ne (congrArg Prod.snd h)) fun _ _ => U.row_strict _ _ hi hj
  col_strict' a b hj hi := extendLabel_lt hc U a b (Prod.le_def.mpr ⟨hi.le, hj.le⟩)
    (fun h => hi.ne (congrArg Prod.fst h)) fun _ _ => U.col_strict _ _ hj hi

/-- The restored corner carries the largest label. -/
@[simp]
theorem extend_apply_self (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (hd : c ∈ outer.cells \ inner.cells) :
    (extend hc U ⟨c, hd⟩).val = (outer.erase c).card - inner.card :=
  extendLabel_of_eq hc U _ rfl

/-- Away from the restored corner the labels are unchanged. -/
theorem extend_apply_val_of_mem (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (d : ↥(outer.cells \ inner.cells))
    (hd : d.val ∈ (outer.erase c).cells \ inner.cells) :
    (extend hc U d).val = (U ⟨d.val, hd⟩).val :=
  extendLabel_of_ne hc U d fun h => notMem_erase (h ▸ (Finset.mem_sdiff.mp hd).1)

/-- Deleting the restored corner gives back the original tableau. -/
@[simp]
theorem restrict_extend (hc : outer.IsCorner c)
    (U : SkewStandardYoungTableau inner (outer.erase c)) (hci : c ∉ inner)
    (hT : (extend hc U ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩).val + 1 =
      outer.card - inner.card) :
    restrict hc (extend hc U) hci hT = U :=
  ext fun d => Fin.ext <| by
    rw [restrict_apply_val _ _ _ _ _ (mem_sdiff_of_mem_erase d.property),
      extend_apply_val_of_mem _ _ _ d.property]

/-- Restoring the deleted corner gives back the original tableau. -/
@[simp]
theorem extend_restrict (hc : outer.IsCorner c) (T : SkewStandardYoungTableau inner outer)
    (hci : c ∉ inner)
    (hT : (T ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hci⟩⟩).val + 1 = outer.card - inner.card) :
    extend hc (restrict hc T hci hT) = T := by
  refine ext fun d => Fin.ext ?_
  by_cases hd : d.val = c
  · obtain ⟨d, hd'⟩ := d
    subst hd
    rw [extend_apply_self]
    have hT' : (T ⟨d, hd'⟩).val + 1 = outer.card - inner.card := hT
    have := card_sub_card_erase hc (le_erase_of_notMem T.le hci)
    omega
  · rw [extend_apply_val_of_mem _ _ _ (mem_erase_sdiff hc d.property hd),
      restrict_apply_val _ _ _ _ _ d.property]

/-! ### The corner decomposition -/

/-- The corner of the outer diagram carrying the largest label. -/
private def maxCorner (h : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) :
    {c : ℕ × ℕ // c ∈ outer.corners} :=
  ⟨maxCell h T, mem_corners.mpr (isCorner_maxCell h T)⟩

/-- The standard skew tableaux carrying their largest label at the corner `c` are the standard
tableaux of shape `(outer - c) / inner`. -/
private noncomputable def cornerFiberEquiv (h : inner.card < outer.card)
    (c : {c : ℕ × ℕ // c ∈ outer.corners}) :
    {T : SkewStandardYoungTableau inner outer // maxCorner h T = c} ≃
      SkewStandardYoungTableau inner (outer.erase c.val) where
  toFun T :=
    have hm : maxCell h T.val = c.val := congrArg Subtype.val T.property
    have hci : c.val ∉ inner := hm ▸ (Finset.mem_sdiff.mp (maxCell_mem_sdiff h T.val)).2
    restrict (mem_corners.mp c.property) T.val hci <|
      (maxCell_eq_iff h T.val (Finset.mem_sdiff.mpr ⟨(mem_corners.mp c.property).mem, hci⟩)).mp hm
  invFun U := ⟨extend (mem_corners.mp c.property) U, Subtype.ext <|
    (maxCell_eq_iff h _ (Finset.mem_sdiff.mpr ⟨(mem_corners.mp c.property).mem,
      notMem_inner U⟩)).mpr <| by
      rw [extend_apply_self]
      exact (card_sub_card_erase (mem_corners.mp c.property) U.le).symm⟩
  left_inv T := Subtype.ext (extend_restrict _ _ _ _)
  right_inv U := restrict_extend _ _ _ _

/-- **The corner decomposition** of the standard tableaux of a nonempty skew shape `outer / inner`.
The forward map sends a corner `c` of `outer` and a standard tableau of shape `(outer - c) / inner`
to the tableau obtained by restoring `c` with the largest label
(`TauCeti.SkewStandardYoungTableau.sigmaCornerEquiv_apply`). Its inverse reads off the corner
carrying the largest label and deletes it. -/
noncomputable def sigmaCornerEquiv (h : inner.card < outer.card) :
    (Σ c : {c : ℕ × ℕ // c ∈ outer.corners},
      SkewStandardYoungTableau inner (outer.erase c.val)) ≃
      SkewStandardYoungTableau inner outer :=
  (Equiv.sigmaCongrRight fun c => (cornerFiberEquiv h c).symm).trans
    (Equiv.sigmaFiberEquiv (maxCorner h))

@[simp]
theorem sigmaCornerEquiv_apply (h : inner.card < outer.card)
    (c : {c : ℕ × ℕ // c ∈ outer.corners})
    (U : SkewStandardYoungTableau inner (outer.erase c.val)) :
    sigmaCornerEquiv h ⟨c, U⟩ = extend (mem_corners.mp c.property) U :=
  (rfl)

/-- **The corner recursion for standard skew tableaux**: when `outer` has more cells than `inner`,
the standard tableaux of shape `outer / inner` are counted by the corner `c` of `outer` carrying
their largest label, together with what is left of shape `(outer - c) / inner` after deleting it.
-/
theorem card_eq_sum_corners (h : inner.card < outer.card) :
    Fintype.card (SkewStandardYoungTableau inner outer) =
      ∑ c ∈ outer.corners, Fintype.card (SkewStandardYoungTableau inner (outer.erase c)) := by
  rw [← Fintype.card_congr (sigmaCornerEquiv h), Fintype.card_sigma,
    ← Finset.sum_coe_sort outer.corners]

end SkewStandardYoungTableau

end TauCeti
