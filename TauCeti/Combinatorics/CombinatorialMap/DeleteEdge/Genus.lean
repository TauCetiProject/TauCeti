/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Component

/-!
# Total genus after edge deletion

Only the component containing the deleted edge can split or vanish. Its surviving
components are represented by the next darts at the two ends of the edge, when present.
Counting these components accounts for the disappearance of degree-one vertices in
Euler's formula, including when a whole single-edge component is lost.

* `totalGenus_deleteEdge_bounds` bounds the drop in total genus by one for every edge.
* `totalGenus_deleteEdge` gives equality between different faces.
* `isPlanar_component_deleteEdge` shows that deletion preserves componentwise planarity.
* `IsPlanar.deleteEdge_of_σ_eq` gives planarity after deleting a pendant edge when another
  edge remains.
* `IsSubmapOn.totalGenus_le` extends monotonicity to arbitrary submaps by deleting the
  omitted edges one at a time. In particular, connected submaps of planar maps are planar
  (`IsSubmapOn.isPlanar`).
-/

public section

namespace TauCeti.CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D} {r : D}

/-- Deleting an edge between different faces preserves total genus. -/
theorem totalGenus_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r)) :
    (M.deleteEdge r).totalGenus = M.totalGenus := by
  have h := (M.deleteEdge r).two_mul_totalGenus
  have := M.two_mul_totalGenus
  by_cases hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r
  · rw [card_connectedComponent_deleteEdge hr hv, eulerChar_deleteEdge hr hv] at h
    omega
  obtain ⟨ha, hb⟩ := σ_eq_α_and_σ_α_eq_of_not_exists_vertexOf_eq hr hv
  have hc := card_connectedComponent_deleteEdge_add_one_of_σ_mem (M := M) (r := r)
    (.inr ha) (.inl hb)
  have he := eulerChar_deleteEdge_add_two_of_σ_eq_α_of_σ_α_eq ha hb
  omega

/-- Deleting an edge lowers the total genus by at most one and never raises it. -/
theorem totalGenus_deleteEdge_bounds (M : CombinatorialMap D) (r : D) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  classical
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · have hc := card_connectedComponent_deleteEdge_bounds hr
    have he := eulerChar_deleteEdge_add hr
    have := M.two_mul_totalGenus
    have := (M.deleteEdge r).two_mul_totalGenus
    split_ifs at hc he <;> omega
  rw [totalGenus_deleteEdge hr]
  omega

/-- If every component is planar, this remains true after deleting any edge. -/
theorem isPlanar_component_deleteEdge (hM : ∀ c, (M.component c).IsPlanar) :
    ∀ c, ((M.deleteEdge r).component c).IsPlanar := by
  apply (M.deleteEdge r).totalGenus_eq_zero_iff.mp
  exact Nat.eq_zero_of_le_zero ((M.totalGenus_deleteEdge_bounds r).1.trans_eq
    (M.totalGenus_eq_zero_iff.mpr hM))

/-- Every component left by deleting an edge of a planar map is planar. -/
theorem IsPlanar.isPlanar_component_deleteEdge (hM : M.IsPlanar)
    (c : (M.deleteEdge r).ConnectedComponent) : ((M.deleteEdge r).component c).IsPlanar :=
  CombinatorialMap.isPlanar_component_deleteEdge
    (M.totalGenus_eq_zero_iff.mp (hM.isConnected.totalGenus_eq_genus.trans hM.genus_eq_zero)) c

/-- **Deleting a pendant edge of a planar map gives a planar map**, if the map has another edge. -/
theorem IsPlanar.deleteEdge_of_σ_eq (hM : M.IsPlanar) {a : D} (ha : a = r ∨ a = M.α r)
    (h : M.σ a = a) [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.deleteEdge r).IsPlanar := by
  have hN := hM.isConnected.deleteEdge_of_σ_eq ha h
  refine (isPlanar_iff _).2 ⟨hN, ?_⟩
  rw [(eulerChar_eq_two_mul_card_connectedComponent_iff _).2 hM.isPlanar_component_deleteEdge,
    (isConnected_iff_card_connectedComponent_eq_one _).1 hN]
  simp

namespace IsSubmapOn

open Set

variable {E : Type*} [Finite E] {N : CombinatorialMap E} {S : Set D} {e : E → D}

/-- **A submap has at most the total genus of the ambient map.** Both maps may be
disconnected, as may the intermediate maps obtained by deleting the omitted edges. -/
theorem totalGenus_le (h : M.IsSubmapOn S N e) : N.totalGenus ≤ M.totalGenus := by
  induction hn : M.edgeCount using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases hS : S = univ
    · subst S
      obtain ⟨g, -, hg⟩ := h.exists_equiv M.isSubmapOn_univ
      rw [← transport_eq_iff.2 hg, totalGenus_transport]
    obtain ⟨d, hd⟩ := (ne_univ_iff_exists_notMem S).1 hS
    -- Since S is closed under reversal, both darts of the chosen edge can be deleted.
    have hsub : S ⊆ ({d, M.α d} : Set D)ᶜ := by
      rintro x hx (rfl | rfl)
      · exact hd hx
      · exact hd (M.α_α d ▸ h.mapsTo_α hx)
    have hrange : range e ⊆ range (Subtype.val : ({d, M.α d}ᶜ : Set D) → D) := by
      rwa [h.range_eq, Subtype.range_val]
    obtain ⟨f, rfl⟩ := range_subset_range_iff_exists_comp.1 hrange
    have hf : (M.deleteEdge d).IsSubmapOn (range f) N f := by
      rw [← (M.isSubmapOn_deleteEdge d).isSubmapOn_image_comp_iff, ← range_comp, h.range_eq]
      exact h
    have hlt : (M.deleteEdge d).edgeCount < n := by
      rw [← hn, ← M.edgeCount_deleteEdge_add_one d]
      exact Nat.lt_succ_self _
    exact (ih _ hlt hf rfl).trans (M.totalGenus_deleteEdge_bounds d).1

/-- **Every connected submap of a finite planar map is planar.** -/
theorem isPlanar (h : M.IsSubmapOn S N e) (hM : M.IsPlanar) (hN : N.IsConnected) :
    N.IsPlanar := by
  refine isPlanar_iff_genus_eq_zero.2 ⟨hN, ?_⟩
  rw [← hN.totalGenus_eq_genus]
  exact Nat.eq_zero_of_le_zero (h.totalGenus_le.trans_eq
    (hM.isConnected.totalGenus_eq_genus.trans hM.genus_eq_zero))

end IsSubmapOn

end TauCeti.CombinatorialMap
