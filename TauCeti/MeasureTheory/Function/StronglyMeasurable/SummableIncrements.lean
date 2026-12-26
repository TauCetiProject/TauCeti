/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Normed.Group.InfiniteSum

/-!
# Limits of sequences of strongly measurable functions with summable increments

For strongly measurable functions `f n : X → E`, the set `N` where the series
`∑ⱼ ‖f (j + 1) x - f j x‖` diverges is measurable. If `E` is complete then, off `N`, the sequence
`f n x` converges and is bounded by `‖f 0 x‖ + ∑ⱼ ‖f (j + 1) x - f j x‖ < ∞`. Setting the
functions to `0` on `N` therefore gives a sequence which converges at every point to a strongly
measurable function, and which is dominated by one finite measurable function. No measure is
involved, so this applies to σ-algebras, such as the predictable one, on which several measures
are considered at once.

## Main statements

* `MeasureTheory.StronglyMeasurable.measurableSet_tsum_eNorm_eq_top`: the divergence set of a
  countable series of norms of strongly measurable functions is measurable.
* `MeasureTheory.StronglyMeasurable.exists_tendsto_indicator_and_norm_le`: the pointwise limit
  and the dominating function.

## Provenance

Adapted from `BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0),
where the argument is carried out for real predictable processes.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.StronglyMeasurable

variable {X E : Type*} {mX : MeasurableSpace X}

/-- The set where a countable series of norms of strongly measurable functions diverges is
measurable. -/
theorem measurableSet_tsum_eNorm_eq_top {ι : Type*} [Countable ι] [TopologicalSpace E]
    [ContinuousENorm E] {f : ι → X → E} (hf : ∀ i, StronglyMeasurable (f i)) :
    MeasurableSet {x | ∑' i, ‖f i x‖ₑ = ∞} :=
  Measurable.tsum (fun i ↦ (hf i).eNorm) (measurableSet_singleton ∞)

/-- **Pointwise limit and domination off the divergence set.** For strongly measurable functions
`f n` with values in a complete seminormed group, let `N` be the set where the series
`∑ⱼ ‖f (j + 1) x - f j x‖` diverges. The functions equal to `f n` off `N` and to `0` on `N` converge
at every point to a strongly measurable function `g`, and are all bounded in norm by one real
strongly measurable function `G`. -/
theorem exists_tendsto_indicator_and_norm_le [SeminormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → X → E} (hf : ∀ n, StronglyMeasurable (f n)) :
    ∃ (g : X → E) (G : X → ℝ), StronglyMeasurable g ∧ StronglyMeasurable G ∧
      (∀ x, Tendsto (fun n ↦ {x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}ᶜ.indicator (f n) x) atTop
        (𝓝 (g x))) ∧
      ∀ n x, ‖{x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}ᶜ.indicator (f n) x‖ ≤ G x := by
  set N : Set X := {x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}
  have hD (j : ℕ) : StronglyMeasurable (fun x ↦ f (j + 1) x - f j x) := (hf _).sub (hf _)
  have hN : MeasurableSet N := measurableSet_tsum_eNorm_eq_top hD
  have hlim (x : X) : ∃ c, Tendsto (fun n ↦ Nᶜ.indicator (f n) x) atTop (𝓝 c) := by
    by_cases hx : x ∈ Nᶜ
    · simp only [indicator_of_mem hx]
      exact cauchySeq_tendsto_of_complete <|
        cauchySeq_of_edist_le_of_tsum_ne_top (fun j ↦ ‖f (j + 1) x - f j x‖ₑ)
          (fun j ↦ by rw [edist_comm, eDist_eq_eNorm_sub]) hx
    · exact ⟨0, by simp only [indicator_of_notMem hx, tendsto_const_nhds]⟩
  choose g hg using hlim
  refine ⟨g, Nᶜ.indicator fun x ↦ (‖f 0 x‖ₑ + ∑' j, ‖f (j + 1) x - f j x‖ₑ).toReal,
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hf n).indicator hN.compl) (tendsto_pi_nhds.2 hg),
    ((hf 0).eNorm.add (Measurable.tsum fun j ↦ (hD j).eNorm)).ennreal_toReal.stronglyMeasurable
      |>.indicator hN.compl, hg, fun n x ↦ ?_⟩
  · by_cases hx : x ∈ Nᶜ
    · simp only [indicator_of_mem hx]
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, hx⟩)
        (TauCeti.eNorm_le_add_tsum_eNorm_sub (f · x) n)
    · simp only [indicator_of_notMem hx, norm_zero, le_refl]

end MeasureTheory.StronglyMeasurable
