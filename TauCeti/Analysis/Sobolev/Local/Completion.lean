/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Completion.Locality

/-!
# Locality of the completion-tested local Sobolev class

The completion-tested local Sobolev class `MemWkpLocInCompletion` (defined in
`TauCeti.Analysis.Sobolev.Local.Basic`) keeps the original normed-space values of all the
iterated derivative witnesses. Its membership is local: it holds on a set exactly when it holds
on the traces of an open cover (`memWkpLocInCompletion_iff_forall_inter`), on every member of an
open union (`memWkpLocInCompletion_iSup_iff`), or near every point
(`memWkpLocInCompletion_iff_locally`). The weak derivative fields are glued in their original
normed spaces, with no completeness assumption.
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {U : Set ℂ}
  {k : ℕ} {f : ℂ → F}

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

end TauCeti
