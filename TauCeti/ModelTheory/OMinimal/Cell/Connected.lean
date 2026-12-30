/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Cell.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.Topology.Connected.Basic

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
* `TauCeti.OMinimalStructure.IsCell.subset_of_subset_iUnion`: a cell covered by sets that are
  open in it lies in each definable one that it meets and whose trace on it is disjoint from the
  traces of the others.
* `TauCeti.OMinimalStructure.IsCell.forall_lt_or_forall_lt`: two continuous definable functions on a
  cell whose values never coincide are ordered in the same way at every point.
* `TauCeti.OMinimalStructure.IsCell.isConnected`: over a conditionally complete dense linear order
  without endpoints equipped with the order topology, every cell is connected.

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

/-- Let a cell `C` be covered by sets `U j` that are open in `C`. If `C` meets a definable member
`U i`, and `U i` and `U j` have disjoint traces on `C` for each `j ≠ i`, then `C` lies in `U i`. -/
theorem IsCell.subset_of_subset_iUnion {ι : Type*} {C : Set (Fin n → R)} (h : S.IsCell n d C)
    {U : ι → Set (Fin n → R)} (hUo : ∀ i, IsOpen (Subtype.val ⁻¹' U i : Set C))
    (hCU : C ⊆ ⋃ i, U i) {i : ι} (hU : S.Definable n (U i))
    (hdisj : ∀ j, j ≠ i → Disjoint (C ∩ U i) (C ∩ U j)) (hi : (C ∩ U i).Nonempty) : C ⊆ U i := by
  classical
  have hd : Disjoint (C ∩ U i) (C ∩ ⋃ (j) (_ : j ≠ i), U j) := by
    simpa only [inter_iUnion₂, disjoint_iUnion₂_right] using hdisj
  refine (h.subset_or_subset hU (hUo i) (V := ⋃ (j) (_ : j ≠ i), U j) ?_ ?_ hd).resolve_right
    fun hV => ?_
  · simp_rw [preimage_iUnion]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j
  · exact hCU.trans (iSup_split_single U i).le
  · obtain ⟨x, hx⟩ := hi
    exact disjoint_left.1 hd hx ⟨hx.1, hV hx.1⟩

/-- Two continuous definable functions on a cell whose values never coincide are strictly ordered in
the same way at every point of the cell. -/
theorem IsCell.forall_lt_or_forall_lt {C : Set (Fin n → R)} (h : S.IsCell n d C)
    {f g : (Fin n → R) → R} (hf : S.DefinableFunOn f C) (hfc : ContinuousOn f C)
    (hg : S.DefinableFunOn g C) (hgc : ContinuousOn g C) (hne : ∀ x ∈ C, f x ≠ g x) :
    (∀ x ∈ C, f x < g x) ∨ ∀ x ∈ C, g x < f x := by
  have hopen {f g : (Fin n → R) → R} (hfc : ContinuousOn f C) (hgc : ContinuousOn g C) :
      IsOpen (Subtype.val ⁻¹' {x ∈ C | f x < g x} : Set C) := by
    simpa [preimage] using isOpen_lt hfc.domRestrict hgc.domRestrict
  refine (h.subset_or_subset (hf.definable_inter_setOf_lt hg) (hopen hfc hgc) (hopen hgc hfc)
    (fun x hx => (hne x hx).lt_or_gt.imp (.intro hx) (.intro hx)) ?_).imp
      (fun h x hx => (h hx).2) fun h x hx => (h hx).2
  exact disjoint_left.2 fun x hx hx' => hx.2.2.asymm hx'.2.2

end TauCeti.OMinimalStructure

namespace TauCeti.OMinimalStructure

/-- Every cell of an o-minimal structure on a conditionally complete densely ordered linear order
without endpoints is connected. The projection-openness step adapts
`TauCeti.OMinimalStructure.IsCell.subset_or_subset`. -/
theorem IsCell.isConnected {R : Type*} [ConditionallyCompleteLinearOrder R] [DenselyOrdered R]
    [NoMinOrder R] [NoMaxOrder R] [TopologicalSpace R] [OrderTopology R]
    {S : OMinimalStructure R} {n d : ℕ} {C : Set (Fin n → R)}
    (h : S.IsCell n d C) : IsConnected C := by
  induction n generalizing d with
  | zero =>
    obtain ⟨-, rfl⟩ := isCell_zero_iff.1 h
    exact ⟨univ_nonempty, fun u v _ _ _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ =>
      ⟨x, mem_univ x, hxu, (Subsingleton.elim x y ▸ hyv)⟩⟩
  | succ n ih =>
    obtain ⟨_, hD, -⟩ := h.exists_image_tail
    have hDconn : IsPreconnected (univ : Set (Fin.tail '' C)) :=
      (isPreconnected_iff_preconnectedSpace.1 (ih hD).isPreconnected).isPreconnected_univ
    have hopen : IsOpenMap (C.imageFactorization Fin.tail) := by
      rw [isOpenMap_iff_nhds_le]
      intro z
      rw [← Filter.comap_map Subtype.val_injective (f := map (C.imageFactorization Fin.tail) (𝓝 z)),
        ← Filter.comap_map Subtype.val_injective (f := 𝓝 (C.imageFactorization Fin.tail z))]
      refine Filter.comap_mono ?_
      rw [map_nhds_subtypeVal, Filter.map_map, imageFactorization_eq, ← Filter.map_map,
        map_nhds_subtypeVal]
      exact (h.map_tail_nhdsWithin z.property).ge
    have hfib : ∀ y ∈ (univ : Set (Fin.tail '' C)),
        IsPreconnected (C.imageFactorization Fin.tail ⁻¹' {y}) := by
      intro y _
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have heq : Subtype.val '' (C.imageFactorization Fin.tail ⁻¹' {y}) =
          (fun t : R => Fin.cons t y.val) '' {t : R | Fin.cons t y.val ∈ C} := by
        ext x
        constructor
        · rintro ⟨⟨x, hxC⟩, hx, rfl⟩
          have hxt : Fin.tail x = y.val := congrArg Subtype.val hx
          exact ⟨x 0, by rw [mem_ofPred_eq, ← hxt, Fin.cons_self_tail]; exact hxC,
            by dsimp only; rw [← hxt, Fin.cons_self_tail]⟩
        · rintro ⟨t, htC, rfl⟩
          exact ⟨⟨Fin.cons t y.val, htC⟩, Subtype.ext (by simp [Set.imageFactorization]), rfl⟩
      rw [heq]
      exact (h.ordConnected_setOf_cons_mem y.val).isPreconnected.image _ (by fun_prop)
    have hpre : IsPreconnected (univ : Set C) := by
      simpa only [preimage_univ] using
        hopen.isPreconnected_preimage hfib hDconn
          (imageFactorization_surjective.range_eq.symm ▸ Subset.rfl)
    exact ⟨h.nonempty, by
      simpa only [image_univ, Subtype.range_coe] using
        hpre.image Subtype.val continuous_subtypeVal.continuousOn⟩

end TauCeti.OMinimalStructure
