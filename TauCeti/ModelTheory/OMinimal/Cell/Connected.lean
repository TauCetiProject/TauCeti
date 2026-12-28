/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Cell.Basic
import TauCeti.ModelTheory.OMinimal.OneVariable

/-!
# Cells are definably connected

Let `S` be an o-minimal structure on a dense linear order `R` without endpoints. The order `R` need
not be complete, so an interval of `R`, and a cell of `S`, need not be connected in the order
topology. They are *definably connected*: a cell is not the disjoint union of two nonempty
relatively open subsets one of which, equivalently each of which, is definable. This is the form in
which connectedness is available for definable sets over an arbitrary dense order.

The proof is by induction on the number of coordinates. The fibres of a cell over its projection are
order-connected subsets of `R`, for which the statement is definable induction on the line, and the
projection is an open map, so a separation of the cell induces one of its projection.

## Main results

* `TauCeti.OMinimalStructure.IsCell.subset_or_subset`: cells are definably connected.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  {S : OMinimalStructure R} {n d : ℕ}

/-- If `U` and `V` separate a cell `C` of `Rⁿ⁺¹` as in `IsCell.subset_or_subset`, then each fibre of
`C` over `Rⁿ` lies in `U` or in `V`. -/
private theorem IsCell.setOf_cons_mem_subset_or_subset {C : Set (Fin (n + 1) → R)}
    (h : S.IsCell (n + 1) d C) {U V : Set (Fin (n + 1) → R)} (hU : S.Definable (n + 1) U)
    (hUo : IsOpen (Subtype.val ⁻¹' U : Set C)) (hVo : IsOpen (Subtype.val ⁻¹' V : Set C))
    (hCUV : C ⊆ U ∪ V) (hUV : Disjoint (C ∩ U) (C ∩ V)) (y : Fin n → R) :
    {t : R | Fin.cons t y ∈ C} ⊆ {t | Fin.cons t y ∈ U} ∨
      {t : R | Fin.cons t y ∈ C} ⊆ {t | Fin.cons t y ∈ V} := by
  let j : {t : R | Fin.cons t y ∈ C} → C := fun t => ⟨Fin.cons t.val y, t.property⟩
  have hj : Continuous j := by fun_prop
  refine (hU.setOf_cons_mem y).subset_or_subset_of_ordConnected (h.ordConnected_setOf_cons_mem y)
    (hUo.preimage hj) (hVo.preimage hj) (fun t ht => hCUV ht) ?_
  exact disjoint_left.2 fun t ht ht' => disjoint_left.1 hUV ht ht'

variable [NoMinOrder R] [NoMaxOrder R]

/-- **Cells are definably connected** (van den Dries, Chapter 3, §2). If two sets `U` and `V` are
open in the cell `C`, cover `C` and have disjoint traces on `C`, and `U` is definable, then one of
them contains `C`. The trace of `V` on `C` is then definable as well, being the complement of `U` in
`C`. -/
theorem IsCell.subset_or_subset {C : Set (Fin n → R)} (h : S.IsCell n d C) {U V : Set (Fin n → R)}
    (hU : S.Definable n U) (hUo : IsOpen (Subtype.val ⁻¹' U : Set C))
    (hVo : IsOpen (Subtype.val ⁻¹' V : Set C)) (hCUV : C ⊆ U ∪ V)
    (hUV : Disjoint (C ∩ U) (C ∩ V)) : C ⊆ U ∨ C ⊆ V := by
  induction n generalizing d with
  | zero =>
    obtain ⟨-, rfl⟩ := isCell_zero_iff.1 h
    exact (hCUV (mem_univ default)).imp (fun hU y _ => Subsingleton.elim default y ▸ hU)
      fun hV y _ => Subsingleton.elim default y ▸ hV
  | succ n ih =>
    obtain rfl | ⟨x, -⟩ := C.eq_empty_or_nonempty
    · exact .inl (empty_subset U)
    have : Nonempty R := ⟨x 0⟩
    obtain ⟨_, hD, -⟩ := h.exists_image_tail
    -- Since each fibre of `C` lies in `U` or in `V`, a point of `C` lies in `U` as soon as a point
    -- of `C` with the same projection does.
    have hsep {z w : Fin (n + 1) → R} (hz : z ∈ C) (hw : w ∈ C) (hzw : Fin.tail z = Fin.tail w)
        (hzU : z ∈ U) : w ∈ U := by
      have hz' : Fin.cons (z 0) (Fin.tail w) = z := by rw [← hzw, Fin.cons_self_tail]
      refine (h.setOf_cons_mem_subset_or_subset hU hUo hVo hCUV hUV (Fin.tail w)).elim
        (fun h => ?_) fun h => ?_
      · simpa using h (show w 0 ∈ {t : R | Fin.cons t (Fin.tail w) ∈ C} by simpa)
      · have hzV : z ∈ V := by
          simpa [hz'] using h (show z 0 ∈ {t : R | Fin.cons t (Fin.tail w) ∈ C} by simpa [hz'])
        exact (disjoint_left.1 hUV ⟨hz, hzU⟩ ⟨hz, hzV⟩).elim
    -- The projections of `C ∩ U` and `C ∩ V` separate the projection of `C`.
    have hopen {W : Set (Fin (n + 1) → R)} (hW : IsOpen (Subtype.val ⁻¹' W : Set C)) :
        IsOpen (Subtype.val ⁻¹' (Fin.tail '' (C ∩ W)) : Set (Fin.tail '' C)) := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨_, _⟩ ⟨z, ⟨hzC, hzW⟩, rfl⟩
      rw [preimage_coe_mem_nhds_subtype, ← h.map_tail_nhdsWithin hzC]
      exact image_mem_map (inter_mem self_mem_nhdsWithin
        ((preimage_coe_mem_nhds_subtype (a := ⟨z, hzC⟩)).1 (hW.mem_nhds hzW)))
    have hor := ih hD (h.definable.inter hU).image_tail (hopen hUo) (V := Fin.tail '' (C ∩ V))
      (hopen hVo) ?_ ?_
    · refine hor.imp (fun hor z hz => ?_) fun hor z hz => ?_
      · obtain ⟨w, hw, hwz⟩ := hor (mem_image_of_mem _ hz)
        exact hsep hw.1 hz hwz hw.2
      · obtain ⟨w, hw, hwz⟩ := hor (mem_image_of_mem _ hz)
        by_contra hzV
        exact disjoint_left.1 hUV
          ⟨hw.1, hsep hz hw.1 hwz.symm ((hCUV hz).resolve_right hzV)⟩ hw
    · rw [← image_union, ← inter_union_distrib_left, inter_eq_left.2 hCUV]
    · rw [disjoint_left]
      rintro _ ⟨-, z, hz, rfl⟩ ⟨-, w, hw, hwz⟩
      exact disjoint_left.1 hUV ⟨hw.1, hsep hz.1 hw.1 hwz.symm hz.2⟩ hw

end TauCeti.OMinimalStructure
