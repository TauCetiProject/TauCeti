/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Completion.Locality

/-!
# Locality of the local Sobolev classes

The planar local Sobolev classes `TauCeti.MemWkpLoc p U k` have the sheaf property:
membership can be checked near each point, and membership on every member of an open cover
gives membership on the union (the corresponding locality results for `TauCeti.MemLpLoc` live in
`TauCeti.MeasureTheory.Function.MemLpLoc`). Concretely, for an arbitrary set `U ⊆ ℂ`, a
function lies in the class on `U` exactly when every point of `U` has a neighbourhood within `U` on
which it lies in the class. The set `U` need not be open: for a set reaching the real axis, such as
a relatively open subset of the closed upper half-plane, the neighbourhoods are relative ones and
the `Lᵖ` bounds reach the boundary, as in the definition.

This is what lets regularity statements be proved one point at a time, for instance in
elliptic bootstrapping, and lets membership in coordinates be assembled from charts.

## Main results

* `TauCeti.memWkpLoc_iff_locally`: membership holds exactly when it holds on a relative
  neighbourhood of each point.
* `TauCeti.memWkpLoc_iff_forall_inter`: membership on `U` is membership on `U ∩ O i` for every
  member of an open cover `O` of `U`.
* `TauCeti.memWkpLoc_iSup_iff`: the sheaf property for open covers of an open set.
* `TauCeti.memWkpLocInCompletion_iff_forall_inter`, `TauCeti.memWkpLocInCompletion_iSup_iff` and
  `TauCeti.memWkpLocInCompletion_iff_locally`: the same statements for the completion-tested class
  `TauCeti.MemWkpLocInCompletion`, for every normed codomain. The weak derivative fields are glued
  in their original normed spaces, with no completeness assumption.

For positive order the codomain is assumed complete: an empty cover carries no weak
derivative to supply the completeness that the weak-derivative predicate demands.

## Implementation notes

The gluing is proved once, for completion-tested derivatives, in
`TauCeti.memWkpLocInCompletion_iff_forall_inter`.
The complete-target results follow from `TauCeti.memWkpLocInCompletion_iff_memWkpLoc`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (local Sobolev spaces).
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {U : Set ℂ} {f : ℂ → F}

section Completion

variable {k : ℕ}

private theorem MemWkpLocInCompletion.indicator_interior (h : MemWkpLocInCompletion p U k f) :
    MemWkpLocInCompletion p U k ((interior U).indicator f) := by
  have hLp : MemLpLoc p U ((interior U).indicator f) := memLpLoc_iff.2 fun K hK hc ↦
    (memLpLoc_iff.1 h.memLpLoc K hK hc).indicator measurableSet_interior.nullMeasurableSet
  cases k with
  | zero => exact memWkpLocInCompletion_zero_iff.2 hLp
  | succ k =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact memWkpLocInCompletion_succ_iff.2 ⟨hLp, D, hD.congr_ae
      (indicator_ae_eq_restrict measurableSet_interior.nullMeasurableSet).symm, hDk⟩

/-- Completion-tested local Sobolev membership is local on the traces of an open cover. -/
theorem memWkpLocInCompletion_iff_forall_inter {ι : Type*} (O : ι → Opens ℂ)
    (hU : U ⊆ ⋃ i, (O i : Set ℂ)) :
    MemWkpLocInCompletion p U k f ↔ ∀ i, MemWkpLocInCompletion p (U ∩ O i) k f := by
  refine ⟨fun h i ↦ h.mono inter_subset_left, fun h ↦ ?_⟩
  induction k generalizing F with
  | zero =>
    exact memWkpLocInCompletion_zero_iff.2
      ((memLpLoc_iff_forall_inter O hU).2 fun i ↦ (h i).memLpLoc)
  | succ k ih =>
    choose D hD hDk using fun i ↦ (h i).exists_weakFDeriv
    obtain ⟨G, hG, hGD⟩ := exists_hasWeakFDerivInCompletionOn_iSup _ D hD
    have hint (i : ι) : interior (U ∩ O i) = interior U ∩ O i := by
      rw [interior_inter, (O i).isOpen.interior_eq]
    have hsup : (⨆ i, Opens.interior (U ∩ O i)) = Opens.interior U := by
      ext z
      simp only [Opens.coe_iSup, Opens.coe_interior, hint, ← inter_iUnion]
      exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, hU (interior_subset hz)⟩⟩
    refine memWkpLocInCompletion_succ_iff.2 ⟨(memLpLoc_iff_forall_inter O hU).2 fun i ↦
      (h i).memLpLoc,
      (interior U).indicator G, ?_, ih fun i ↦ ?_⟩
    · rw [hsup] at hG
      exact hG.congr_ae_deriv
        (indicator_ae_eq_restrict measurableSet_interior.nullMeasurableSet).symm
    · refine (hDk i).indicator_interior.congr_ae ?_
      have hGDi := (ae_restrict_iff' measurableSet_interior).1 (hGD i)
      filter_upwards [ae_restrict_of_ae hGDi, ae_restrict_of_ae_restrict_of_subset
        inter_subset_right (ae_restrict_mem (O i).isOpen.measurableSet)] with z hz hzO
      by_cases hzU : z ∈ interior U
      · have hzi : z ∈ interior (U ∩ O i) := (hint i).symm ▸ ⟨hzU, hzO⟩
        simp only [indicator_of_mem hzi, indicator_of_mem hzU, hz hzi]
      · have hzi : z ∉ interior (U ∩ O i) := fun hzi ↦ hzU ((hint i ▸ hzi).1)
        simp only [indicator_of_notMem hzi, indicator_of_notMem hzU]

/-- Membership on an arbitrary open union is equivalent to membership on every member. -/
theorem memWkpLocInCompletion_iSup_iff {ι : Type*} (O : ι → Opens ℂ) :
    MemWkpLocInCompletion p (⨆ i, O i : Opens ℂ) k f ↔
      ∀ i, MemWkpLocInCompletion p (O i) k f := by
  rw [memWkpLocInCompletion_iff_forall_inter O (by simp)]
  simp only [Opens.coe_iSup, inter_eq_right.2 (subset_iUnion (fun i ↦ (O i : Set ℂ)) _)]

/-- Completion-tested local Sobolev membership is a local property: it holds on `U` exactly when
every point of `U` has a neighbourhood within `U` on which it holds. -/
theorem memWkpLocInCompletion_iff_locally :
    MemWkpLocInCompletion p U k f ↔ ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, MemWkpLocInCompletion p V k f := by
  refine ⟨fun hf _ _ ↦ ⟨U, self_mem_nhdsWithin, hf⟩, fun h ↦ ?_⟩
  have hO (x : U) : ∃ O : Opens ℂ, (x : ℂ) ∈ O ∧ MemWkpLocInCompletion p (U ∩ O) k f := by
    obtain ⟨V, hV, hfV⟩ := h x x.property
    obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 hV
    exact ⟨⟨O, hO⟩, hxO, hfV.mono fun z hz ↦ hOV ⟨hz.2, hz.1⟩⟩
  choose O hxO hfO using hO
  exact (memWkpLocInCompletion_iff_forall_inter O
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩).2 hfO

end Completion

/-- Positive-order local Sobolev membership on `U` can be checked on the traces `U ∩ O i` of an
open cover. The local weak derivatives need not agree; they are glued on the interior of `U`.
Completeness of the codomain is needed for an empty cover. -/
theorem memWkpLoc_iff_forall_inter [CompleteSpace F] {ι : Type*} (O : ι → Opens ℂ)
    (hU : U ⊆ ⋃ i, (O i : Set ℂ)) {k : ℕ} :
    MemWkpLoc p U k f ↔ ∀ i, MemWkpLoc p (U ∩ O i) k f := by
  simpa only [memWkpLocInCompletion_iff_memWkpLoc] using
    (memWkpLocInCompletion_iff_forall_inter (p := p) (k := k) (f := f) O hU)

/-- Local Sobolev membership on the union of open sets is membership on each of them. -/
theorem memWkpLoc_iSup_iff [CompleteSpace F] {ι : Type*} (V : ι → Opens ℂ) {k : ℕ} :
    MemWkpLoc p (⨆ i, V i : Opens ℂ) k f ↔ ∀ i, MemWkpLoc p (V i) k f := by
  simpa only [memWkpLocInCompletion_iff_memWkpLoc] using
    (memWkpLocInCompletion_iSup_iff (p := p) (k := k) (f := f) V)

/-- Local Sobolev membership is a local property: it holds on `U` exactly when every point of
`U` has a neighbourhood within `U` on which it holds. -/
theorem memWkpLoc_iff_locally [CompleteSpace F] {k : ℕ} :
    MemWkpLoc p U k f ↔ ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, MemWkpLoc p V k f := by
  simpa only [memWkpLocInCompletion_iff_memWkpLoc] using
    (memWkpLocInCompletion_iff_locally (p := p) (k := k) (f := f) (U := U))

end TauCeti
