/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Completion.Locality

/-!
# Local Sobolev functions with normed-space values

The local Sobolev class `MemWkpLocInCompletion` keeps the original normed-space values of
all the iterated derivative witnesses. Each weak derivative is tested by integration in the
completion of its target. The local `Lᵖ` bounds use the original norms on compact subsets,
including subsets reaching the boundary.

For complete targets this is the ordinary class `MemWkpLoc`. The completion-tested class
has no completeness condition on the target of a continuous linear map, and its locality
uses weak derivative fields glued in their original normed spaces.
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ENNReal} {U V : Set ℂ}
  {k l : ℕ} {f g : ℂ → F}

/-- A local Sobolev map with values in an arbitrary normed space. Each derivative is tested
in the completion of its target, with witnesses valued in the original normed space. -/
def MemWkpLocInCompletion (p : ENNReal) (U : Set ℂ) :
    (k : ℕ) → {F : Type*} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → (ℂ → F) → Prop
  | 0, _, _, _, f => MemLpLoc p U f
  | k + 1, F, _, _, f => MemLpLoc p U f ∧
      ∃ D : ℂ → ℂ →L[ℝ] F, HasWeakFDerivInCompletionOn volume (Opens.interior U) f D ∧
        MemWkpLocInCompletion p U k D

/-- At order zero the local Sobolev class is the local `Lᵖ` class. -/
@[simp]
theorem memWkpLocInCompletion_zero_iff :
    MemWkpLocInCompletion p U 0 f ↔ MemLpLoc p U f :=
  Iff.rfl

/-- At successor order there is a completion-tested weak derivative in the preceding class. -/
theorem memWkpLocInCompletion_succ_iff :
    MemWkpLocInCompletion p U (k + 1) f ↔ MemLpLoc p U f ∧
      ∃ D : ℂ → ℂ →L[ℝ] F, HasWeakFDerivInCompletionOn volume (Opens.interior U) f D ∧
        MemWkpLocInCompletion p U k D :=
  Iff.rfl

/-- For complete targets, completion testing gives the ordinary local Sobolev class. -/
@[simp]
theorem memWkpLocInCompletion_iff_memWkpLoc [CompleteSpace F] :
    MemWkpLocInCompletion p U k f ↔ MemWkpLoc p U k f := by
  induction k generalizing F with
  | zero => rw [memWkpLocInCompletion_zero_iff, memWkpLoc_zero_iff]
  | succ k ih =>
    simp only [memWkpLocInCompletion_succ_iff, memWkpLoc_succ_iff,
      hasWeakFDerivInCompletionOn_iff_hasWeakFDerivOn, ih]

/-- Ordinary local Sobolev membership implies membership in the completion-tested class. -/
theorem MemWkpLoc.memWkpLocInCompletion (h : MemWkpLoc p U k f) :
    MemWkpLocInCompletion p U k f := by
  cases k with
  | zero => exact h.memLpLoc
  | succ k =>
    let := h.completeSpace
    exact memWkpLocInCompletion_iff_memWkpLoc.2 h

/-- Every completion-tested local Sobolev map is locally `Lᵖ`. -/
theorem MemWkpLocInCompletion.memLpLoc (h : MemWkpLocInCompletion p U k f) :
    MemLpLoc p U f := by
  cases k
  · exact h
  · exact h.1

/-- Positive-order membership supplies a weak derivative in the preceding class. -/
theorem MemWkpLocInCompletion.exists_weakFDeriv (h : MemWkpLocInCompletion p U (k + 1) f) :
    ∃ D : ℂ → ℂ →L[ℝ] F, HasWeakFDerivInCompletionOn volume (Opens.interior U) f D ∧
      MemWkpLocInCompletion p U k D :=
  h.2

/-- Restriction preserves completion-tested local Sobolev membership. -/
theorem MemWkpLocInCompletion.mono (h : MemWkpLocInCompletion p U k f) (hVU : V ⊆ U) :
    MemWkpLocInCompletion p V k f := by
  induction k generalizing F with
  | zero => exact h.memLpLoc.mono_set hVU
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc.mono_set hVU, D, hD.mono (interior_mono hVU), ih hDk⟩

/-- An almost-everywhere change on the original set preserves membership. -/
theorem MemWkpLocInCompletion.congr_ae (h : MemWkpLocInCompletion p U k f)
    (hfg : f =ᵐ[volume.restrict U] g) : MemWkpLocInCompletion p U k g := by
  cases k with
  | zero => exact h.memLpLoc.congr_ae hfg
  | succ k =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc.congr_ae hfg, D,
      hD.congr_ae (ae_mono (Measure.restrict_mono_set volume interior_subset) hfg), hDk⟩

/-- Restricting to a subset preserves the class of any function agreeing with the original one
on that subset. -/
theorem MemWkpLocInCompletion.congr_mono (h : MemWkpLocInCompletion p U k f) (hgf : EqOn g f V)
    (hVU : V ⊆ U) : MemWkpLocInCompletion p V k g := by
  cases k with
  | zero => exact MemLpLoc.congr_mono h hgf hVU
  | succ k =>
    obtain ⟨D, hD, hDk⟩ := (h.mono hVU).exists_weakFDeriv
    exact ⟨h.memLpLoc.congr_mono hgf hVU, D, hD.congr_ae <| by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz using
        (hgf (interior_subset hz)).symm, hDk⟩

/-- The completion-tested class only depends on the values on the set. -/
theorem MemWkpLocInCompletion.congr (h : MemWkpLocInCompletion p U k f) (hgf : EqOn g f U) :
    MemWkpLocInCompletion p U k g :=
  h.congr_mono hgf subset_rfl

/-- Decreasing the integrability exponent preserves each completion-tested order. -/
theorem MemWkpLocInCompletion.mono_exponent {q : ENNReal} (h : MemWkpLocInCompletion p U k f)
    (hqp : q ≤ p) : MemWkpLocInCompletion q U k f := by
  induction k generalizing F with
  | zero => exact MemLpLoc.mono_exponent h hqp
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc.mono_exponent hqp, D, hD, ih hDk⟩

/-- One may drop the highest derivative in the completion-tested class. -/
theorem MemWkpLocInCompletion.of_succ (h : MemWkpLocInCompletion p U (k + 1) f) :
    MemWkpLocInCompletion p U k f := by
  induction k generalizing F with
  | zero => exact h.memLpLoc
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc, D, hD, ih hDk⟩

/-- Membership at any smaller order follows from membership at a larger order. -/
theorem MemWkpLocInCompletion.of_le (h : MemWkpLocInCompletion p U k f) (hlk : l ≤ k) :
    MemWkpLocInCompletion p U l f := by
  induction hlk with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- The zero function belongs to every order for any normed target. -/
@[simp]
theorem memWkpLocInCompletion_zero_fun : MemWkpLocInCompletion p U k (0 : ℂ → F) := by
  induction k generalizing F with
  | zero => exact memLpLoc_zero
  | succ k ih => exact ⟨memLpLoc_zero, 0, hasWeakFDerivInCompletionOn_zero, ih⟩

/-- Constant functions into any real normed space are locally Sobolev at every order. -/
@[simp]
theorem memWkpLocInCompletion_const (c : F) :
    MemWkpLocInCompletion p U k (fun _ ↦ c) := by
  cases k with
  | zero => exact memLpLoc_const c
  | succ k =>
    exact ⟨memLpLoc_const c, 0, hasWeakFDerivInCompletionOn_const c, memWkpLocInCompletion_zero_fun⟩

/-- A continuous linear map belongs to the completion-tested class at every order. -/
theorem memWkpLocInCompletion_continuousLinearMap (A : ℂ →L[ℝ] F) :
    MemWkpLocInCompletion p U k (A : ℂ → F) := by
  cases k with
  | zero => exact A.continuous.memLpLoc
  | succ k =>
    exact ⟨A.continuous.memLpLoc, fun _ ↦ A, hasWeakFDerivInCompletionOn_continuousLinearMap A,
      memWkpLocInCompletion_const A⟩

/-- Addition preserves the completion-tested local Sobolev class. -/
theorem MemWkpLocInCompletion.add (h : MemWkpLocInCompletion p U k f)
    (h' : MemWkpLocInCompletion p U k g) : MemWkpLocInCompletion p U k (f + g) := by
  induction k generalizing F with
  | zero => exact h.memLpLoc.add h'.memLpLoc
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    obtain ⟨D', hD', hD'k⟩ := h'.exists_weakFDeriv
    exact ⟨h.memLpLoc.add h'.memLpLoc, D + D', hD.add hD', ih hDk hD'k⟩

/-- Real scalar multiplication preserves the completion-tested local Sobolev class. -/
theorem MemWkpLocInCompletion.const_smul (h : MemWkpLocInCompletion p U k f) (c : ℝ) :
    MemWkpLocInCompletion p U k (c • f) := by
  induction k generalizing F with
  | zero => exact h.memLpLoc.const_smul c
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc.const_smul c, c • D, hD.const_smul c, ih hDk⟩

/-- Negation preserves the completion-tested local Sobolev class. -/
theorem MemWkpLocInCompletion.neg (h : MemWkpLocInCompletion p U k f) :
    MemWkpLocInCompletion p U k (-f) := by
  simpa only [neg_one_smul] using h.const_smul (-1)

/-- Subtraction preserves the completion-tested local Sobolev class. -/
theorem MemWkpLocInCompletion.sub (h : MemWkpLocInCompletion p U k f)
    (h' : MemWkpLocInCompletion p U k g) : MemWkpLocInCompletion p U k (f - g) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Continuous linear maps preserve all orders of the local Sobolev class for arbitrary
normed-space targets. -/
theorem MemWkpLocInCompletion.clm_comp (h : MemWkpLocInCompletion p U k f) (A : F →L[ℝ] G) :
    MemWkpLocInCompletion p U k (A ∘ f) := by
  induction k generalizing F G with
  | zero => exact h.memLpLoc.clm_comp A
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨h.memLpLoc.clm_comp A, fun z ↦ A.comp (D z), hD.clm_comp A,
      ih hDk (ContinuousLinearMap.compL ℝ ℂ F G A)⟩

private theorem MemWkpLocInCompletion.indicator_interior (h : MemWkpLocInCompletion p U k f) :
    MemWkpLocInCompletion p U k ((interior U).indicator f) := by
  have hLp : MemLpLoc p U ((interior U).indicator f) := memLpLoc_iff.2 fun K hK hc ↦
    (memLpLoc_iff.1 h.memLpLoc K hK hc).indicator measurableSet_interior.nullMeasurableSet
  cases k with
  | zero => exact hLp
  | succ k =>
    obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv
    exact ⟨hLp, D, hD.congr_ae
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
    refine ⟨(memLpLoc_iff_forall_inter O hU).2 fun i ↦ (h i).memLpLoc,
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
