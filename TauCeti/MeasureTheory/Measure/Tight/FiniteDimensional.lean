/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Tightness and finite-dimensional subspaces

In a finite-dimensional normed space a set of measures is tight as soon as the mass of the
complement of a large ball is uniformly small. In a complete normed space `E` one more condition is
needed: for every `r > 0`, up to a uniformly small mass, the measures live within distance `r` of
one finite-dimensional subspace. The two conditions together are equivalent to tightness.

## Main results

* `TauCeti.isTightMeasureSet_iff_forall_exists_finiteDimensional`: a set of measures on a Banach
  space is tight if and only if the mass outside large balls is uniformly small and the measures
  are uniformly concentrated near finite-dimensional subspaces.

## References

* A. de Acosta, *Existence and convergence of probability measures in Banach spaces*, Trans. Amer.
  Math. Soc. **152** (1970), 273–298 (flatly concentrated sets of measures).
* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
  `CKSD/Nonparametric/HighDimensional/HilbertCLT.lean`, from which the criterion is extracted and
  generalized.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]

/-- **Tightness by flat concentration.** A set `S` of measures on a Banach space is tight if and
only if for every `ε > 0` there is a ball around `0` whose complement has mass at most `ε` under
every measure of `S`, and for all `r > 0` and `ε > 0` there is a finite-dimensional subspace `V`
such that the points at distance more than `r` from `V` have mass at most `ε` under every measure
of `S`. -/
theorem isTightMeasureSet_iff_forall_exists_finiteDimensional {S : Set (Measure E)} :
    IsTightMeasureSet S ↔
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ μ ∈ S, μ {x | R < ‖x‖} ≤ ε) ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
        ∀ μ ∈ S, μ {x | r < infDist x (V : Set E)} ≤ ε := by
  constructor
  · intro hS
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS
    refine ⟨fun ε hε ↦ ?_, fun r hr ε hε ↦ ?_⟩ <;> obtain ⟨K, hK, hKS⟩ := hS ε hε
    · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
      have hsub : {x | R < ‖x‖} ⊆ Kᶜ := fun x hx hxK ↦ (hR x hxK).not_gt hx
      exact ⟨R, fun μ hμ ↦ (measure_mono hsub).trans (hKS μ hμ)⟩
    · obtain ⟨t, -, htf, ht⟩ := hK.finite_cover_balls hr
      have hsub : {x | r < infDist x (Submodule.span 𝕜 t : Set E)} ⊆ Kᶜ := fun x hx hxK ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hxK)
        exact ((infDist_le_dist_of_mem (Submodule.subset_span hy)).trans_lt hxy).not_gt hx
      exact ⟨_, .span_of_finite 𝕜 htf, fun μ hμ ↦ (measure_mono hsub).trans (hKS μ hμ)⟩
  · rintro ⟨hb, hV⟩
    refine isTightMeasureSet_of_forall_exists_finset_compl_closedBall_le fun r hr ε hε ↦ ?_
    obtain ⟨R, hR⟩ := hb (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨V, hVf, hVS⟩ := hV (r / 3) (by positivity) (ε / 2) (ENNReal.half_pos hε.ne')
    -- The ball of radius `R + r` of `V` is compact, so finitely many balls of radius `r / 3` cover
    -- it; the balls of radius `r` with the same centres cover all points of norm at most `R` within
    -- distance `r / 3` of `V`.
    have := FiniteDimensional.proper 𝕜 V
    have hK : IsCompact ((↑) '' closedBall (0 : V) (R + r) : Set E) :=
      (isCompact_closedBall _ _).image continuous_subtypeVal
    obtain ⟨t, -, htf, ht⟩ := hK.finite_cover_balls (show 0 < r / 3 by positivity)
    refine ⟨htf.toFinset, fun μ hμ ↦ ?_⟩
    refine (measure_mono (t := {x | R < ‖x‖} ∪ {x | r / 3 < infDist x (V : Set E)}) ?_).trans
      ((measure_union_le _ _).trans
        ((add_le_add (hR μ hμ) (hVS μ hμ)).trans_eq (ENNReal.add_halves ε)))
    rw [compl_subset_comm]
    intro x hx
    simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    obtain ⟨v, hv, hxv⟩ := (infDist_lt_iff ⟨0, V.zero_mem⟩).1
      (hx.2.trans_lt (show r / 3 < 2 * r / 3 by linarith))
    have hvR : ‖v‖ ≤ R + r := by
      have := norm_le_norm_add_norm_sub' v x
      rw [← dist_eq_norm, dist_comm] at this
      linarith [hx.1]
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.1
      (ht ⟨⟨v, hv⟩, mem_closedBall_zero_iff.2 hvR, rfl⟩)
    refine mem_iUnion₂.2 ⟨y, htf.mem_toFinset.2 hy, mem_closedBall.2 ?_⟩
    linarith [dist_triangle x v y, mem_ball.1 hvy]

end TauCeti
