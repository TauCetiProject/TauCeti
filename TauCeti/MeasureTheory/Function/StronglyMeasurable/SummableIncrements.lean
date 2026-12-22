/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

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
* `TauCeti.eNorm_le_add_tsum_eNorm_sub`: a sequence is bounded by its first term plus the sum of its
  increments.
* `MeasureTheory.StronglyMeasurable.exists_tendsto_indicator_and_norm_le`: the pointwise limit
  and the dominating function.

## Provenance

Adapted from `BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> (Copyright (c) 2026 Rémy Degenne, Apache 2.0),
where the argument is carried out for real predictable processes.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Every term of a sequence is bounded in norm by the norm of the first term plus the sum of the
norms of the increments. -/
theorem TauCeti.eNorm_le_add_tsum_eNorm_sub {E : Type*} [SeminormedAddCommGroup E] (u : ℕ → E)
    (n : ℕ) :
    ‖u n‖ₑ ≤ ‖u 0‖ₑ + ∑' j, ‖u (j + 1) - u j‖ₑ := by
  calc ‖u n‖ₑ = ‖u 0 + ∑ j ∈ Finset.range n, (u (j + 1) - u j)‖ₑ := by
        rw [Finset.sum_range_sub, add_sub_cancel]
    _ ≤ ‖u 0‖ₑ + ∑' j, ‖u (j + 1) - u j‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl
          ((eNorm_sum_le _ _).trans (sum_le_tsum _)))

namespace MeasureTheory.StronglyMeasurable

variable {X E : Type*} {mX : MeasurableSpace X}

/-- The set where a countable series of norms of strongly measurable functions diverges is
measurable. -/
theorem measurableSet_tsum_eNorm_eq_top {ι : Type*} [Countable ι] [TopologicalSpace E]
    [ContinuousENorm E] {f : ι → X → E} (hf : ∀ i, StronglyMeasurable (f i)) :
    MeasurableSet {x | ∑' i, ‖f i x‖ₑ = ∞} :=
  Measurable.tsum (fun i ↦ (hf i).eNorm) (measurableSet_singleton ∞)

/-- **Pointwise limit and domination off the divergence set.** For strongly measurable functions
`f n` with values in a complete normed group, let `N` be the set where the series
`∑ⱼ ‖f (j + 1) x - f j x‖` diverges. The functions equal to `f n` off `N` and to `0` on `N` converge
at every point to a strongly measurable function `g`, and are all bounded in norm by one real
strongly measurable function `G`. -/
theorem exists_tendsto_indicator_and_norm_le [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → X → E} (hf : ∀ n, StronglyMeasurable (f n)) :
    ∃ (g : X → E) (G : X → ℝ), StronglyMeasurable g ∧ StronglyMeasurable G ∧
      (∀ x, Tendsto (fun n ↦ {x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}ᶜ.indicator (f n) x) atTop
        (𝓝 (g x))) ∧
      ∀ n x, ‖{x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}ᶜ.indicator (f n) x‖ ≤ G x := by
  set N : Set X := {x | ∑' j, ‖f (j + 1) x - f j x‖ₑ = ∞}
  have hD (j : ℕ) : StronglyMeasurable (fun x ↦ f (j + 1) x - f j x) := (hf _).sub (hf _)
  have hN : MeasurableSet N := measurableSet_tsum_eNorm_eq_top hD
  refine ⟨Nᶜ.indicator fun x ↦ limUnder atTop (f · x),
    Nᶜ.indicator fun x ↦ (‖f 0 x‖ₑ + ∑' j, ‖f (j + 1) x - f j x‖ₑ).toReal,
    (StronglyMeasurable.limUnder hf).indicator hN.compl,
    ((hf 0).eNorm.add (Measurable.tsum fun j ↦ (hD j).eNorm)).ennreal_toReal.stronglyMeasurable
      |>.indicator hN.compl, fun x ↦ ?_, fun n x ↦ ?_⟩
  · by_cases hx : x ∈ Nᶜ
    · simp only [indicator_of_mem hx]
      exact (cauchySeq_of_edist_le_of_tsum_ne_top (fun j ↦ ‖f (j + 1) x - f j x‖ₑ)
        (fun j ↦ by rw [edist_comm, eDist_eq_eNorm_sub]) hx).tendsto_limUnder
    · simp only [indicator_of_notMem hx, tendsto_const_nhds]
  · by_cases hx : x ∈ Nᶜ
    · simp only [indicator_of_mem hx]
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, hx⟩)
        (TauCeti.eNorm_le_add_tsum_eNorm_sub (f · x) n)
    · simp only [indicator_of_notMem hx, norm_zero, le_refl]

end MeasureTheory.StronglyMeasurable
