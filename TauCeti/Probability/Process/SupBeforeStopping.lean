/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Topology.Order.DenseSet

/-!
# Suprema of a process over the times before a stopping time

On a second-countable linearly ordered time set `ι` with the order topology, the supremum of a
right-continuous function `f : ι → ℝ≥0∞` over the times `t < s` is its supremum over the times of
the countable set `TauCeti.denseSet ι` before `s`
(`IsRightContinuous.iSup_coe_lt_eq_iSup_denseSet`). For a process with right-continuous paths and
measurable values and a stopping time `τ`, the running supremum `ω ↦ ⨆ t < τ ω, f t ω` strictly
before `τ` is therefore a countable supremum of measurable functions, hence measurable
(`TauCeti.measurable_iSup_lt`), and it is almost everywhere measurable when the paths are only
almost surely right-continuous (`TauCeti.aemeasurable_iSup_lt`). This holds on every such time set,
including `ℕ`, `ℝ≥0`, closed intervals and finite chains, and is used for maximal inequalities and
localization at stopping times.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne, declarations
`iSup_coe_lt_eq_iSup_denseSet`, `measurable_iSup_denseSet_lt`, `measurable_iSup_lt`,
`aemeasurable_iSup_lt`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- For a right-continuous function `f`, the supremum of `f` over the times `t < s` is its
supremum over the times `t < s` of the countable set `denseSet ι`. -/
lemma IsRightContinuous.iSup_coe_lt_eq_iSup_denseSet {f : ι → ℝ≥0∞} (hf : IsRightContinuous f)
    (s : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < s), f t =
      ⨆ (t : ι) (_ : t ∈ TauCeti.denseSet ι) (_ : (t : WithTop ι) < s), f t := by
  refine le_antisymm (iSup₂_le fun t hts ↦ ?_) (iSup_mono fun t ↦ iSup_le fun _ ↦ le_rfl)
  rcases eq_or_neBot (𝓝[>] t) with h | h
  · exact le_iSup₂_of_le t (TauCeti.mem_denseSet_of_nhdsGT_eq_bot h) (le_iSup_of_le hts le_rfl)
  -- `f t` is the limit of `f` along the points of `denseSet ι` in `(t, s)`
  obtain ⟨w, htw, hws⟩ : ∃ w, t < w ∧ (w : WithTop ι) ≤ s := by
    cases s with
    | top =>
      obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
      exact ⟨w, hw, le_top⟩
    | coe s => exact ⟨s, WithTop.coe_lt_coe.1 hts, le_rfl⟩
  have hne : (𝓝[>] t ⊓ 𝓟 {u | u ∈ TauCeti.denseSet ι ∧ (u : WithTop ι) < s}).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU ↦ ?_
    obtain ⟨d, hd, hdU, -⟩ :=
      (TauCeti.denseSet_dense ι).exists_mem_of_mem_nhdsGT (inter_mem hU (Ioo_mem_nhdsGT htw))
    exact ⟨d, hdU.1, hd, (WithTop.coe_lt_coe.2 hdU.2.2).trans_le hws⟩
  have h_tendsto : Tendsto f (𝓝[>] t ⊓ 𝓟 {u | u ∈ TauCeti.denseSet ι ∧ (u : WithTop ι) < s})
      (𝓝 (f t)) := (hf t).mono_left inf_le_left
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
  exact le_iSup₂_of_le u hu.1 (le_iSup_of_le hu.2 le_rfl)

namespace TauCeti

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}

/-- The supremum over the times `t < τ` in the countable set `denseSet ι` of a process with
measurable values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_denseSet_lt {f : ι → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  refine Measurable.biSup _ (denseSet_countable ι) fun t _ ↦ ?_
  have h_eq : (fun ω ↦ ⨆ (_ : (t : WithTop ι) < τ ω), f t ω) =
      {ω | (t : WithTop ι) < τ ω}.indicator (f t) := by
    ext ω
    by_cases h : (t : WithTop ι) < τ ω <;> simp [h]
  rw [h_eq]
  refine (hf t).indicator ?_
  have := (hτ.measurableSet_le t).compl
  simp only [compl_ofPred, not_le] at this
  exact ℱ.le t _ this

/-- The supremum over the times `t < τ` of a process with right-continuous paths and measurable
values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_lt {f : ι → Ω → ℝ≥0∞} (hf_rc : ∀ ω, IsRightContinuous (f · ω))
    (hf : ∀ t, Measurable (f t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  simp_rw [(hf_rc _).iSup_coe_lt_eq_iSup_denseSet]
  exact measurable_iSup_denseSet_lt hf hτ

/-- The supremum over the times `t < τ` of a process with almost surely right-continuous paths and
measurable values is almost everywhere measurable, for a stopping time `τ`. -/
lemma aemeasurable_iSup_lt {P : Measure Ω} {f : ι → Ω → ℝ≥0∞}
    (hf_rc : ∀ᵐ ω ∂P, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω) P :=
  (measurable_iSup_denseSet_lt hf hτ).aemeasurable.congr <| by
    filter_upwards [hf_rc] with ω hω
    exact (hω.iSup_coe_lt_eq_iSup_denseSet _).symm

end TauCeti
