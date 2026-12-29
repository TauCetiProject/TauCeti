/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
import TauCeti.Analysis.Complex.UpperHalfPlane.ConvexHull

/-!
# Perfection of Fuchsian limit sets

Every limit point of a subgroup of `PSL(2, ℝ)` is an accumulation point of any invariant
subset of the ideal circle with at least three points. Applied to the limit set itself,
this gives perfection for nonelementary groups. Applied to its complement, it shows that
a group of the second kind has nowhere dense limit set. Neither result needs discreteness.

For a limit point `ξ`, the orbit of `i` stays within bounded distance of the ideal hull of
`S ∖ {ξ}` for any such invariant set `S`. The lemma
`idealBoundary_subset_of_forall_exists_dist_le` then
puts `ξ` on the ideal boundary of that hull, and `idealBoundary_idealConvexHull_subset`
puts it in the closure of `S ∖ {ξ}`.

## References

* Zhipeng Lu, *Geodesic cover of Fuchsian groups*, Ann. Math. Blaise Pascal 30 (2023),
  §3.1, pp. 194–195, for the first and second kind dichotomy.
-/

public section

open MulAction Set UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace Subgroup

variable (Γ : Subgroup PSL(2, ℝ))

/-- Any invariant set of at least three ideal points accumulates at every limit point of
`Γ`. Two points would not suffice, as the fixed pair of a hyperbolic generator shows. -/
theorem limitSet_subset_derivedSet {S : Set (OnePoint ℝ)} (hS : IsInvariantBlock Γ S)
    (hcard : 3 ≤ S.encard) : Γ.limitSet ⊆ derivedSet S := by
  obtain ⟨A, hAS, hA⟩ := exists_subset_encard_eq hcard
  have hfin : A.Finite := finite_of_encard_eq_coe (k := 3) hA
  -- Choose a point in each hull spanned by two or more of the three points.
  have hull (T : Set (OnePoint ℝ)) (hT : T.Nontrivial) : ∃ z, z ∈ idealConvexHull T := by
    apply Set.ne_empty_iff_nonempty.mp
    intro he
    have h := hT.nonempty.mono (subset_idealBoundary_idealConvexHull hT)
    rw [he, idealBoundary_empty] at h
    exact h.ne_empty rfl
  choose! z hz using hull
  obtain ⟨C, hC⟩ := (hfin.powerset.image (fun T ↦ dist UpperHalfPlane.I (z T))).bddAbove
  intro ξ hξ
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  apply idealBoundary_idealConvexHull_subset
  rw [Γ.limitSet_eq_idealBoundary_orbit UpperHalfPlane.I] at hξ
  refine idealBoundary_subset_of_forall_exists_dist_le (C := C) ?_ hξ
  rintro _ ⟨γ, rfl⟩
  -- Discard the only possible preimage of ξ before translating the chosen point.
  let T := A \ {γ⁻¹ • ξ}
  have hT : T.Nontrivial := by
    apply one_lt_encard_iff_nontrivial.mp
    refine lt_of_lt_of_le ?_ (encard_tsub_one_le_encard_sdiff_singleton A (γ⁻¹ • ξ))
    rw [hA, ← not_le, tsub_le_iff_right]
    norm_num
  have hsub : (γ : PSL(2, ℝ)) • T ⊆ S \ {ξ} := by
    rw [← Subgroup.smul_def, smul_set_sdiff, smul_set_singleton, smul_inv_smul]
    exact sdiff_subset_sdiff_left ((smul_set_mono hAS).trans (hS γ))
  refine ⟨(γ : PSL(2, ℝ)) • z T, idealConvexHull_mono hsub ?_, ?_⟩
  · rw [idealConvexHull_smul]
    exact smul_mem_smul_set (hz T hT)
  · simp only [Subgroup.smul_def, dist_smul]
    exact hC ⟨T, sdiff_subset, rfl⟩

/-- A nonelementary group has perfect limit set. -/
theorem perfect_limitSet (hΓ : 3 ≤ Γ.limitSet.encard) : Perfect Γ.limitSet := by
  refine ⟨Γ.isClosed_limitSet, preperfect_iff_subset_derivedSet.mpr
    (Γ.limitSet_subset_derivedSet ?_ hΓ)⟩
  intro γ
  exact smul_set_subset_iff.mpr fun _ h ↦ (Γ.smul_mem_limitSet_iff γ _).mpr h

/-- The limit set is nowhere dense exactly when the group is of the second kind. -/
theorem isNowhereDense_limitSet_iff : IsNowhereDense Γ.limitSet ↔ Γ.limitSet ≠ univ := by
  rw [Γ.isClosed_limitSet.isNowhereDense_iff]
  constructor
  · rintro h he
    rw [he, interior_univ] at h
    exact univ_nonempty.ne_empty h
  intro h
  obtain ⟨ξ, hξ⟩ := (ne_univ_iff_exists_notMem _).mp h
  have hinf := Set.Infinite.of_accPt (Γ.isClosed_limitSet.isOpen_compl.preperfect ξ hξ)
  have hinv : IsInvariantBlock Γ Γ.limitSetᶜ := by
    intro γ
    exact smul_set_subset_iff.mpr fun _ hη ↦ mt (Γ.smul_mem_limitSet_iff γ _).mp hη
  have hsub := Γ.limitSet_subset_derivedSet hinv (by rw [hinf.encard_eq]; exact le_top)
  apply eq_empty_of_forall_notMem
  intro η hη
  have hcl := derivedSet_subset_closure _ (hsub (interior_subset hη))
  rw [closure_compl] at hcl
  exact hcl hη

end Subgroup
