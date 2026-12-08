/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic

/-!
# Checks for lozenge Gibbs measures

The point mass at the empty configuration `emptyConfig` satisfies every cylinder identity of
`TauCeti.IsLozengeGibbs` (`dirac_emptyConfig_cylinder`): for `F ≠ ∅`
the window `E` contains the three edges of a face containing an edge of `F`, on which a plane
tiling has an edge, so neither cylinder contains the empty configuration; for `F = ∅` the two
tilings are equal. But it gives full mass to a configuration that is not a plane tiling
(`not_isTiling_emptyConfig`), so it is not lozenge Gibbs (`not_isLozengeGibbs_dirac_emptyConfig`):
the concentration clause is what excludes it.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Examples.LozengeGibbs

/-- The empty configuration, with no edge. -/
def emptyConfig (_ : TriEdge) : Bool :=
  false

/-- The empty configuration is not a plane tiling: no face has an edge in it. -/
theorem not_isTiling_emptyConfig : ¬ IsTiling univ {e | emptyConfig e = true} := by
  rw [isTiling_univ_iff]
  intro h
  obtain ⟨e, ⟨he, -⟩, -⟩ := h ⟨0, true⟩
  simp [emptyConfig] at he

/-- **The cylinder identities hold for the point mass at the empty configuration.** -/
theorem dirac_emptyConfig_cylinder (F E : Finset TriEdge) (ω ω' : TriEdge → Bool)
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    Measure.dirac emptyConfig {η | ∀ e ∈ E, η e = ω e} =
      Measure.dirac emptyConfig {η | ∀ e ∈ E, η e = ω' e} := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · have : ω = ω' := funext fun e => hF e (Finset.notMem_empty e)
    rw [this]
  -- a plane tiling has an edge on the white face of `e`, and that edge lies in `E`
  have hnot (ω : TriEdge → Bool) (hω : IsTiling univ {e | ω e = true}) :
      emptyConfig ∉ {η | ∀ e ∈ E, η e = ω e} := by
    obtain ⟨e₀, ⟨he₀, hf⟩, -⟩ := isTiling_univ_iff.1 hω e.whiteFace
    intro h
    have := h e₀ (hE e he _ e₀ e.mem_whiteFace_edges hf)
    simp only [mem_ofPred_eq] at he₀
    simp [emptyConfig, he₀] at this
  rw [Measure.dirac_apply, Measure.dirac_apply, indicator_of_notMem (hnot ω hω),
    indicator_of_notMem (hnot ω' hω')]

/-- The point mass at the empty configuration is not lozenge Gibbs. -/
theorem not_isLozengeGibbs_dirac_emptyConfig : ¬ IsLozengeGibbs (Measure.dirac emptyConfig) := by
  intro h
  have h := h.measure_setOf_not_isTiling
  have hmem : emptyConfig ∈ {ω : TriEdge → Bool | ¬ IsTiling univ {e | ω e = true}} :=
    mem_ofPred.2 not_isTiling_emptyConfig
  rw [Measure.dirac_apply, indicator_of_mem hmem] at h
  simp at h

end TauCeti.Examples.LozengeGibbs
