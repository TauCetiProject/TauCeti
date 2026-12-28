/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Basic
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Orbit.Closure

/-!
# Connected components after edge deletion

Only the component containing the deleted edge can split or vanish. Its surviving
components are represented by the next darts at the two ends of the edge, when present.

## Main statements

* `componentOf_deleteEdge_eq_iff_of_ne`: every other component stays intact.
* `componentOf_deleteEdge_eq_of_faceOf_ne`: surviving darts in the affected component
  stay connected when the faces differ.
* `card_connectedComponent_deleteEdge`, `card_connectedComponent_deleteEdge_bounds`:
  component counts for distinct faces and bounds for a single face, respectively.
* `TauCeti.CombinatorialMap.IsConnected.deleteEdge`, `TauCeti.CombinatorialMap.IsPlanar.deleteEdge`:
  between distinct faces, a connected or planar map stays so if another edge remains.
* `TauCeti.CombinatorialMap.IsPlanar.card_connectedComponent_deleteEdge_add`,
  `TauCeti.CombinatorialMap.IsPlanar.componentOf_deleteEdge_ne`: in a planar map deleting a bridge
  leaves the components of `σ r` and `σ (α r)`, or fewer if one of these darts is deleted.
* `TauCeti.CombinatorialMap.IsConnected.deleteEdge_of_σ_eq`,
  `TauCeti.CombinatorialMap.IsPlanar.deleteEdge_of_σ_eq`: when a pendant edge is deleted, a
  connected map stays connected and a planar map stays planar, if another edge remains.

For every edge of a planar map:

* `TauCeti.CombinatorialMap.IsPlanar.isPlanar_component_deleteEdge`: the components that remain are
  planar.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (deletion of the root edge of a rooted planar map).
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {r : D}

section Counts

variable [Finite D]

/-- Let `d` be a remaining dart in the component of `r`. After deleting the edge of `r`, the
component of `d` contains the dart `σ a` after one of the two darts `a` of this edge. -/
theorem exists_componentOf_deleteEdge_eq {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.componentOf d = M.componentOf r) :
    ∃ a, (a = r ∨ a = M.α r) ∧ ∃ x : ({r, M.α r}ᶜ : Set D), (x : D) = M.σ a ∧
      (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf x := by
  -- With `r` and `α r`, the darts of these components form a set preserved by `σ` and `α`.
  let T : Set D := {z | ∀ hz : z ∈ ({r, M.α r}ᶜ : Set D), ∃ a, (a = r ∨ a = M.α r) ∧
    ∃ x : ({r, M.α r}ᶜ : Set D), (x : D) = M.σ a ∧
      (M.deleteEdge r).componentOf ⟨z, hz⟩ = (M.deleteEdge r).componentOf x}
  have hT : MulAction.orbit M.cartographicGroup r ⊆ T := by
    rw [← closure_pair_eq_cartographicGroup]
    refine MulAction.orbit_closure_subset_of_finite (toFinite _)
      (fun h ↦ (h (mem_insert _ _)).elim) ?_
    rintro _ (rfl | rfl) z hz hz'
    · rw [Perm.smul_def] at hz'
      by_cases hzr : z ∈ ({r, M.α r}ᶜ : Set D)
      · have hσ : (M.deleteEdge r).σ ⟨z, hzr⟩ = ⟨M.σ z, hz'⟩ :=
          Subtype.ext (coe_deleteEdge_σ_of_mem hz')
        simpa only [Perm.smul_def, ← hσ, componentOf_σ] using hz hzr
      · exact ⟨z, notMem_compl_iff.1 hzr, ⟨_, hz'⟩, rfl, rfl⟩
    · rw [Perm.smul_def] at hz'
      have hzr : z ∈ ({r, M.α r}ᶜ : Set D) := by
        simpa using M.mapsTo_α_compl_pair r hz'
      have hα : (M.deleteEdge r).α ⟨z, hzr⟩ = ⟨M.α z, hz'⟩ :=
        Subtype.ext (coe_deleteEdge_α_apply _)
      simpa only [Perm.smul_def, ← hα, componentOf_α] using hz hzr
  exact hT (M.componentOf_eq_componentOf_iff.1 hd) d.property

/-- When the faces differ, surviving darts in the component of the edge stay connected. -/
theorem componentOf_deleteEdge_eq_of_faceOf_ne (hr : M.faceOf r ≠ M.faceOf (M.α r))
    {d d' : ({r, M.α r}ᶜ : Set D)} (hd : M.componentOf d = M.componentOf r)
    (hd' : M.componentOf d' = M.componentOf r) :
    (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf d' := by
  obtain ⟨a, ha, x, hx, hd⟩ := exists_componentOf_deleteEdge_eq hd
  obtain ⟨a', ha', x', hx', hd'⟩ := exists_componentOf_deleteEdge_eq hd'
  -- The merged face contains the darts after `r` and after `α r`.
  have hface {a : D} (ha : a = r ∨ a = M.α r) :
      M.faceOf (M.σ a) = M.faceOf r ∨ M.faceOf (M.σ a) = M.faceOf (M.α r) := by
    obtain rfl | rfl := ha <;> simp [faceOf_σ]
  rw [hd, hd']
  exact componentOf_eq_of_faceOf_eq _
    ((faceOf_deleteEdge_eq_iff hr).2 (.inr ⟨hx ▸ hface ha, hx' ▸ hface ha'⟩))

/-- **Deleting an edge between two different faces keeps a map connected**, if the map has another
edge. -/
theorem IsConnected.deleteEdge (hM : M.IsConnected) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsConnected := by
  refine (isConnected_iff_componentOf_eq _).2 ⟨inferInstance, fun d d' ↦ ?_⟩
  exact componentOf_deleteEdge_eq_of_faceOf_ne hr (hM.componentOf_eq d r) (hM.componentOf_eq d' r)

/-- **Deleting an edge between two different faces of a planar map gives a planar map**, if the map
has another edge. -/
theorem IsPlanar.deleteEdge (hM : M.IsPlanar) (hr : M.faceOf r ≠ M.faceOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar :=
  (isPlanar_iff _).2 ⟨hM.isConnected.deleteEdge hr,
    (eulerChar_deleteEdge hr (hM.isConnected.exists_vertexOf_eq_of_faceOf_ne hr)).trans
      hM.eulerChar_eq_two⟩

variable {x y : ({r, M.α r}ᶜ : Set D)}

/-- Deletion never joins distinct components. -/
theorem componentOf_eq_of_componentOf_deleteEdge_eq
    (h : (M.deleteEdge r).componentOf x = (M.deleteEdge r).componentOf y) :
    M.componentOf x = M.componentOf y := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := (M.deleteEdge r).componentOf_eq_componentOf_iff.mp h
  rw [← closure_pair_eq_cartographicGroup] at hg
  refine apply_eq_of_mem_closure (f := fun z : ({r, M.α r}ᶜ : Set D) ↦ M.componentOf z) ?_ hg y
  rintro _ (rfl | rfl) z
  · exact M.componentOf_eq_of_vertexOf_eq
      (vertexOf_deleteEdge_eq_iff.mp ((M.deleteEdge r).vertexOf_σ z))
  · simp only [Perm.smul_def, coe_deleteEdge_α_apply, componentOf_α]

/-- Components away from the deleted edge stay intact. -/
theorem componentOf_deleteEdge_eq_iff_of_ne (hx : M.componentOf x ≠ M.componentOf r) :
    (M.deleteEdge r).componentOf x = (M.deleteEdge r).componentOf y ↔
      M.componentOf x = M.componentOf y := by
  refine ⟨componentOf_eq_of_componentOf_deleteEdge_eq, fun h ↦ ?_⟩
  let T : Set D := {z | ∃ w : ({r, M.α r}ᶜ : Set D), (w : D) = z ∧
    (M.deleteEdge r).componentOf w = (M.deleteEdge r).componentOf x}
  have horb : MulAction.orbit M.cartographicGroup (x : D) ⊆ T := by
    rw [← closure_pair_eq_cartographicGroup]
    refine MulAction.orbit_closure_subset_of_finite (toFinite _) ⟨x, rfl, rfl⟩ ?_
    rintro g (rfl | rfl) _ ⟨w, rfl, hw⟩
    · have hσ : M.σ w ∈ ({r, M.α r}ᶜ : Set D) := by
        apply mem_compl_pair_of_componentOf_ne
        rw [componentOf_σ, componentOf_eq_of_componentOf_deleteEdge_eq hw]
        exact hx
      exact ⟨_, coe_deleteEdge_σ_of_mem (d := w) hσ,
        ((M.deleteEdge r).componentOf_σ w).trans hw⟩
    · exact ⟨_, coe_deleteEdge_α_apply w, ((M.deleteEdge r).componentOf_α w).trans hw⟩
  obtain ⟨w, hw, he⟩ := horb (M.componentOf_eq_componentOf_iff.mp h.symm)
  exact he.symm.trans (congrArg _ (Subtype.ext hw))

private def pieces (M : CombinatorialMap D) (r : D) : Set (M.deleteEdge r).ConnectedComponent :=
  {c | M.componentOf c.out = M.componentOf r}

private theorem mem_pieces_iff :
    (M.deleteEdge r).componentOf x ∈ pieces M r ↔ M.componentOf x = M.componentOf r := by
  simp only [pieces, mem_ofPred_eq, componentOf_eq_of_componentOf_deleteEdge_eq
    ((M.deleteEdge r).componentOf_out ((M.deleteEdge r).componentOf x))]

private theorem card_components_deleteEdge (M : CombinatorialMap D) (r : D) :
    Nat.card (M.deleteEdge r).ConnectedComponent + 1 =
      Nat.card M.ConnectedComponent + (pieces M r).ncard := by
  have hb : (pieces M r)ᶜ.ncard = ({M.componentOf r}ᶜ : Set M.ConnectedComponent).ncard := by
    refine ncard_congr (fun c _ ↦ M.componentOf c.out) (fun _ h ↦ h) ?_ ?_
    · intro a b ha _ hab
      simpa using (componentOf_deleteEdge_eq_iff_of_ne (x := a.out) (y := b.out) ha).mpr hab
    · intro c hc
      have hd : c.out ∈ ({r, M.α r}ᶜ : Set D) := by
        apply mem_compl_pair_of_componentOf_ne
        rw [componentOf_out]
        exact hc
      let d : ({r, M.α r}ᶜ : Set D) := ⟨c.out, hd⟩
      have he : M.componentOf ((M.deleteEdge r).componentOf d).out = c :=
        (componentOf_eq_of_componentOf_deleteEdge_eq
          ((M.deleteEdge r).componentOf_out _)).trans (M.componentOf_out c)
      exact ⟨_, fun h ↦ hc (he.symm.trans h), he⟩
  have h := ncard_add_ncard_compl (pieces M r)
  have h' := ncard_add_ncard_compl {M.componentOf r}
  rw [ncard_singleton] at h'
  omega

/-- The components left at an end of the edge, a singleton or the empty set. -/
private noncomputable def atEnd (M : CombinatorialMap D) (r a : D) :
    Set (M.deleteEdge r).ConnectedComponent :=
  (M.deleteEdge r).componentOf '' (Subtype.val ⁻¹' {M.σ a})

private theorem pieces_eq_union (M : CombinatorialMap D) (r : D) :
    pieces M r = atEnd M r r ∪ atEnd M r (M.α r) := by
  ext c
  obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
  rw [mem_pieces_iff]
  constructor
  · intro hd
    obtain ⟨_, rfl | rfl, x, hx, he⟩ := exists_componentOf_deleteEdge_eq hd
    · exact .inl ⟨x, hx, he.symm⟩
    · exact .inr ⟨x, hx, he.symm⟩
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩) <;>
      rw [componentOf_eq_of_componentOf_deleteEdge_eq he.symm,
        mem_singleton_iff.mp (mem_preimage.mp hx)] <;> simp

private theorem ncard_atEnd_add [DecidableEq D] (hr : M.faceOf r = M.faceOf (M.α r))
    {a : D} (ha : a = r ∨ a = M.α r) :
    (atEnd M r a).ncard + (if M.σ a = a then 1 else 0) = 1 := by
  unfold atEnd
  split
  next h =>
    rw [h, preimage_singleton_eq_empty.mpr (by
      rw [Subtype.range_val]
      exact notMem_compl_iff.mpr ha)]
    simp
  next h =>
    let x : ({r, M.α r}ᶜ : Set D) := ⟨M.σ a, σ_mem_compl_pair_of_faceOf_eq hr ha h⟩
    have hf := preimage_image_eq {x} Subtype.val_injective
    rw [image_singleton] at hf
    rw [hf, image_singleton, ncard_singleton, add_zero]

/-- If both sides lie in one face, deletion changes the number of components by zero
or one after counting each lost degree-one vertex as an isolated component.
It increases by one under this convention whenever an end has degree one. -/
theorem card_connectedComponent_deleteEdge_bounds [DecidableEq D]
    (hr : M.faceOf r = M.faceOf (M.α r)) :
    let n := Nat.card (M.deleteEdge r).ConnectedComponent +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0)
    Nat.card M.ConnectedComponent ≤ n ∧ n ≤ Nat.card M.ConnectedComponent + 1 ∧
      (M.σ r = r ∨ M.σ (M.α r) = M.α r → n = Nat.card M.ConnectedComponent + 1) := by
  have hc := card_components_deleteEdge M r
  rw [pieces_eq_union] at hc
  have hx := ncard_atEnd_add hr (a := r) (.inl rfl)
  have hy := ncard_atEnd_add hr (a := M.α r) (.inr rfl)
  have hu := ncard_union_le (atEnd M r r) (atEnd M r (M.α r))
  have hl := ncard_mono (subset_union_left (s := atEnd M r r) (t := atEnd M r (M.α r)))
  have hr' := ncard_mono (subset_union_right (s := atEnd M r r) (t := atEnd M r (M.α r)))
  dsimp only
  split_ifs at hx hy ⊢ <;> simp_all only [or_self, false_implies, and_true] <;> omega

/-- If the faces are distinct and the vertex of `r` survives, exactly one component
replaces the component of the deleted edge. -/
theorem card_connectedComponent_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    Nat.card (M.deleteEdge r).ConnectedComponent = Nat.card M.ConnectedComponent := by
  obtain ⟨d, hd⟩ := hv
  have hp : (pieces M r).ncard = 1 := by
    have hd' := M.componentOf_eq_of_vertexOf_eq hd
    rw [ncard_eq_one]
    refine ⟨(M.deleteEdge r).componentOf d, eq_singleton_iff_unique_mem.mpr
      ⟨mem_pieces_iff.mpr hd', ?_⟩⟩
    intro c hc
    obtain ⟨y, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    exact componentOf_deleteEdge_eq_of_faceOf_ne hr (mem_pieces_iff.mp hc) hd'
  have := card_components_deleteEdge M r
  omega

end Counts

/-! ### Deleting a bridge

In a planar map, the edges with the same face on both sides are the bridges
(`TauCeti.CombinatorialMap.IsPlanar.isBridge_edgeOf_iff`). Deleting a bridge separates the two
vertices of the edge, and both components are planar. A component is missing if it would have no
dart, that is, if `r` or `α r` is the only dart at its vertex. -/

section Bridge

variable [Finite D]

/-- Deleting the edge of `r` from a connected map leaves at most two components, and at most one
fewer for each of the darts `r` and `α r` that is the only dart at its vertex. -/
private theorem IsConnected.card_connectedComponent_deleteEdge_add_le [DecidableEq D]
    (hM : M.IsConnected) :
    Nat.card (M.deleteEdge r).ConnectedComponent +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) ≤ 2 := by
  let s : Finset D := {r, M.α r}
  let f (a : s.filter fun a ↦ M.σ a ∉ s) : (M.deleteEdge r).ConnectedComponent :=
    (M.deleteEdge r).componentOf ⟨M.σ a, by simpa [s] using (Finset.mem_filter.1 a.property).2⟩
  have hf : Surjective f := by
    intro c
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    obtain ⟨a, ha, x, hx, h⟩ := exists_componentOf_deleteEdge_eq (hM.componentOf_eq d r)
    have hxs : M.σ a ∉ s := by simpa [s, hx] using x.property
    exact ⟨⟨a, Finset.mem_filter.2 ⟨by simpa [s] using ha, hxs⟩⟩, by simp only [f, h, ← hx]⟩
  have hle := Nat.card_le_card_of_surjective f hf
  -- An end that is alone at its vertex is sent to itself, so it does not count.
  have hsub : (s.filter fun a ↦ M.σ a ∉ s).card ≤ (s.filter fun a ↦ M.σ a ≠ a).card :=
    Finset.card_le_card fun a ha ↦ by grind
  have hsum := s.card_filter_add_card_filter_not fun a ↦ M.σ a = a
  simp only [← ne_eq] at hsum
  rw [Finset.card_pair (M.α_free r).symm, Finset.card_filter (fun a ↦ M.σ a = a),
    Finset.sum_pair (M.α_free r).symm] at hsum
  rw [Nat.card_eq_fintype_card (α := s.filter _), Fintype.card_coe] at hle
  omega

/-- **Deleting a bridge of a planar map leaves two components**, one fewer for each of the darts `r`
and `α r` that is the only dart at its vertex. -/
theorem IsPlanar.card_connectedComponent_deleteEdge_add [DecidableEq D] (hM : M.IsPlanar)
    (hr : M.faceOf r = M.faceOf (M.α r)) :
    Nat.card (M.deleteEdge r).ConnectedComponent +
      ((if M.σ r = r then 1 else 0) + if M.σ (M.α r) = M.α r then 1 else 0) = 2 := by
  have hle := hM.isConnected.card_connectedComponent_deleteEdge_add_le (r := r)
  have hχ := eulerChar_deleteEdge_add hr
  have hχ' := (M.deleteEdge r).eulerChar_le_two_mul_card_connectedComponent
  rw [hM.eulerChar_eq_two] at hχ
  split_ifs at hle hχ ⊢ <;> omega

/-- **Every component left by deleting an edge of a planar map is planar.** -/
theorem IsPlanar.isPlanar_component_deleteEdge (hM : M.IsPlanar)
    (c : (M.deleteEdge r).ConnectedComponent) : ((M.deleteEdge r).component c).IsPlanar := by
  classical
  refine (eulerChar_eq_two_mul_card_connectedComponent_iff _).1 ?_ c
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · have hχ := eulerChar_deleteEdge_add hr
    have hc := hM.card_connectedComponent_deleteEdge_add hr
    rw [hM.eulerChar_eq_two] at hχ
    split_ifs at hc hχ <;> omega
  · obtain ⟨d, -⟩ := (M.deleteEdge r).componentOf_surjective c
    have : Nonempty ({r, M.α r}ᶜ : Set D) := ⟨d⟩
    have hN := hM.deleteEdge hr
    rw [hN.eulerChar_eq_two, (isConnected_iff_card_connectedComponent_eq_one _).1 hN.isConnected]
    simp

/-- **Deleting a pendant edge keeps a map connected**, if the map has another edge. -/
theorem IsConnected.deleteEdge_of_σ_eq (hM : M.IsConnected) {a : D} (ha : a = r ∨ a = M.α r)
    (h : M.σ a = a) [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsConnected := by
  classical
  have hle := hM.card_connectedComponent_deleteEdge_add_le (r := r)
  have : Nonempty (M.deleteEdge r).ConnectedComponent :=
    .map (M.deleteEdge r).componentOf inferInstance
  have hpos := Nat.card_pos (α := (M.deleteEdge r).ConnectedComponent)
  rw [isConnected_iff_card_connectedComponent_eq_one]
  obtain rfl | rfl := ha <;> rw [ite_eq_left h] at hle <;> omega

/-- **Deleting a pendant edge of a planar map gives a planar map**, if the map has another edge. -/
theorem IsPlanar.deleteEdge_of_σ_eq (hM : M.IsPlanar) {a : D} (ha : a = r ∨ a = M.α r)
    (h : M.σ a = a) [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar := by
  have hN := hM.isConnected.deleteEdge_of_σ_eq ha h
  refine (isPlanar_iff _).2 ⟨hN, ?_⟩
  rw [(eulerChar_eq_two_mul_card_connectedComponent_iff _).2 hM.isPlanar_component_deleteEdge,
    (isConnected_iff_card_connectedComponent_eq_one _).1 hN]
  simp

section Separation

variable {x y : ({r, M.α r}ᶜ : Set D)}

/-- Let `σ r` and `σ (α r)` be remaining darts, and let `d` be a remaining dart in the component of
`r`. After deleting the edge of `r`, the component of `d` is that of `σ r` or that of `σ (α r)`. -/
theorem componentOf_deleteEdge_eq_or_eq {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.componentOf d = M.componentOf r) (hx : (x : D) = M.σ r)
    (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf x ∨
      (M.deleteEdge r).componentOf d = (M.deleteEdge r).componentOf y := by
  obtain ⟨_, rfl | rfl, z, hz, hd⟩ := exists_componentOf_deleteEdge_eq hd
  · exact .inl (hd.trans (congrArg _ (Subtype.ext (hz.trans hx.symm))))
  · exact .inr (hd.trans (congrArg _ (Subtype.ext (hz.trans hy.symm))))

/-- **Deleting a bridge of a planar map separates its two ends.** If neither `r` nor `α r` is the
only dart at its vertex, then the darts `σ r` and `σ (α r)` at the two vertices lie in different
components. -/
theorem IsPlanar.componentOf_deleteEdge_ne (hM : M.IsPlanar) (hr : M.faceOf r = M.faceOf (M.α r))
    (hx : (x : D) = M.σ r) (hy : (y : D) = M.σ (M.α r)) :
    (M.deleteEdge r).componentOf x ≠ (M.deleteEdge r).componentOf y := by
  classical
  intro h
  have hxr : M.σ r ≠ r := fun h ↦ x.property (.inl (hx.trans h))
  have hyr : M.σ (M.α r) ≠ M.α r := fun h ↦ y.property (.inr (hy.trans h))
  have hc := hM.card_connectedComponent_deleteEdge_add hr
  simp only [hxr, hyr, ite_false, add_zero] at hc
  -- Otherwise there is only one component.
  have hall (c : (M.deleteEdge r).ConnectedComponent) : c = (M.deleteEdge r).componentOf x := by
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    exact (componentOf_deleteEdge_eq_or_eq (hM.isConnected.componentOf_eq d r) hx hy).elim id
      (·.trans h.symm)
  have := Nat.card_eq_one_iff_unique.2
    ⟨⟨fun c c' ↦ (hall c).trans (hall c').symm⟩, ⟨(M.deleteEdge r).componentOf x⟩⟩
  omega

/-- If neither `r` nor `α r` is the only dart at its vertex, then the numbers of edges of the two
components left by deleting the bridge of `r` from a planar map add up to the number of edges of the
map minus `1`. -/
theorem IsPlanar.edgeCount_component_deleteEdge_add (hM : M.IsPlanar)
    (hr : M.faceOf r = M.faceOf (M.α r)) (hx : (x : D) = M.σ r) (hy : (y : D) = M.σ (M.α r)) :
    ((M.deleteEdge r).component ((M.deleteEdge r).componentOf x)).edgeCount +
      ((M.deleteEdge r).component ((M.deleteEdge r).componentOf y)).edgeCount + 1 =
        M.edgeCount := by
  classical
  have := Fintype.ofFinite (M.deleteEdge r).ConnectedComponent
  have huniv : (Finset.univ : Finset (M.deleteEdge r).ConnectedComponent) =
      {(M.deleteEdge r).componentOf x, (M.deleteEdge r).componentOf y} := by
    refine (Finset.eq_univ_of_forall fun c ↦ ?_).symm
    obtain ⟨d, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
    simpa using componentOf_deleteEdge_eq_or_eq (hM.isConnected.componentOf_eq d r) hx hy
  rw [← M.edgeCount_deleteEdge_add_one r, (M.deleteEdge r).edgeCount_eq_sum_component, huniv,
    Finset.sum_pair (hM.componentOf_deleteEdge_ne hr hx hy)]

end Separation

end Bridge

end CombinatorialMap

end TauCeti
