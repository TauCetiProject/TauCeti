/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.TotalGenus
public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Orbit.Closure

/-!
# Total genus after edge deletion

Only the component containing the deleted edge can split or vanish. Its surviving
components are represented by the next darts at the two ends of the edge, when present.
Counting these components accounts for the disappearance of degree-one vertices in
Euler's formula, including when a whole single-edge component is lost.

* `totalGenus_deleteEdge_bounds` bounds the drop in total genus by one for a non-loop.
* `totalGenus_deleteEdge` gives equality between different faces when the initial vertex
  survives. The argument for the merged face follows that of
  `TauCeti.CombinatorialMap.IsConnected.deleteEdge` on the component of the edge.
-/

public section

open Set Equiv

namespace TauCeti.CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D} {r : D}
  {x y : ({r, M.α r}ᶜ : Set D)}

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

omit [Finite D] in
private theorem mem_compl_pair_of_componentOf_ne {d : D}
    (h : M.componentOf d ≠ M.componentOf r) : d ∈ ({r, M.α r}ᶜ : Set D) := by
  rintro (he | he)
  · exact h (congrArg _ he)
  · exact h ((congrArg M.componentOf he).trans (M.componentOf_α r))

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
  (M.deleteEdge r).componentOf '' {x | (x : D) = M.σ a}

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
      rw [componentOf_eq_of_componentOf_deleteEdge_eq he.symm, mem_ofPred_eq.mp hx] <;> simp

private theorem ncard_atEnd_add [DecidableEq D] (hr : M.faceOf r = M.faceOf (M.α r))
    {a : D} (ha : a = r ∨ a = M.α r) :
    (atEnd M r a).ncard + (if M.σ a = a then 1 else 0) = 1 := by
  split
  next h =>
    have he : atEnd M r a = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨x, hx, rfl⟩
      exact x.property ((mem_ofPred_eq.mp hx).trans h ▸ ha)
    simp [he]
  next h =>
    let x : ({r, M.α r}ᶜ : Set D) := ⟨M.σ a, σ_mem_compl_pair_of_faceOf_eq hr ha h⟩
    rw [add_zero, ncard_eq_one]
    refine ⟨(M.deleteEdge r).componentOf x, eq_singleton_iff_unique_mem.mpr
      ⟨⟨x, rfl, rfl⟩, ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg _ (Subtype.ext hy)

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
    -- All surviving successors lie on the merged face.
    obtain ⟨a, ha, x, hx, _⟩ :=
      exists_componentOf_deleteEdge_eq (r := r) (d := d) (M.componentOf_eq_of_vertexOf_eq hd)
    have hface {b : D} (hb : b = r ∨ b = M.α r) :
        M.faceOf (M.σ b) = M.faceOf r ∨ M.faceOf (M.σ b) = M.faceOf (M.α r) := by
      obtain rfl | rfl := hb <;> simp [faceOf_σ]
    rw [ncard_eq_one]
    refine ⟨(M.deleteEdge r).componentOf x, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [mem_pieces_iff, hx, componentOf_σ]
      obtain rfl | rfl := ha <;> simp
    · intro c hc
      obtain ⟨y, rfl⟩ := (M.deleteEdge r).componentOf_surjective c
      obtain ⟨b, hb, z, hz, he⟩ := exists_componentOf_deleteEdge_eq (mem_pieces_iff.mp hc)
      rw [he]
      exact componentOf_eq_of_faceOf_eq _
        ((faceOf_deleteEdge_eq_iff hr).mpr (.inr ⟨hz ▸ hface hb, hx ▸ hface ha⟩))
  have := card_components_deleteEdge M r
  omega

/-- Deleting an edge between different faces preserves total genus if the vertex
of the chosen dart survives. This includes every non-loop between different faces. -/
theorem totalGenus_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).totalGenus = M.totalGenus := by
  have h := (M.deleteEdge r).two_mul_totalGenus
  rw [card_connectedComponent_deleteEdge hr hv, eulerChar_deleteEdge hr hv] at h
  have := M.two_mul_totalGenus
  omega

/-- Deletion within a single face preserves total genus or lowers it by one. -/
theorem totalGenus_deleteEdge_bounds_of_faceOf_eq (hr : M.faceOf r = M.faceOf (M.α r)) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  classical
  have hc := card_connectedComponent_deleteEdge_bounds hr
  have he := eulerChar_deleteEdge_add hr
  have := M.two_mul_totalGenus
  have := (M.deleteEdge r).two_mul_totalGenus
  split_ifs at hc he <;> omega

omit [Finite D] in
/-- At a non-loop between distinct faces, the next dart at the initial vertex survives.
It witnesses the vertex hypothesis of `totalGenus_deleteEdge` and `eulerChar_deleteEdge`. -/
theorem σ_mem_compl_pair_of_faceOf_ne (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : M.vertexOf r ≠ M.vertexOf (M.α r)) : M.σ r ∈ ({r, M.α r}ᶜ : Set D) := by
  rintro (he | he)
  · exact hr ((congrArg M.faceOf he.symm).trans (M.faceOf_σ r))
  · exact hv ((M.vertexOf_σ r).symm.trans (congrArg _ he))

/-- Deleting a non-loop lowers the total genus by at most one and never raises it. -/
theorem totalGenus_deleteEdge_bounds (hv : M.vertexOf r ≠ M.vertexOf (M.α r)) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · exact totalGenus_deleteEdge_bounds_of_faceOf_eq hr
  have hs := σ_mem_compl_pair_of_faceOf_ne hr hv
  rw [totalGenus_deleteEdge hr ⟨⟨_, hs⟩, M.vertexOf_σ r⟩]
  omega

end TauCeti.CombinatorialMap
