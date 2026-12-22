/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.IntegralLimit
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# Examples: integrals against a process with one jump

Let `s > ⊥` be a time and `ξ` an integrable random variable. The process `X t = 1_{s ≤ t} ξ` jumps
at the time `s` only, and the elementary integral of a simple process `U` against `X` is
`1_{s ≤ t} B (U s) ξ`. For `‖B‖ ≤ 1` its supremum over all times is at most `‖U s‖ ‖ξ‖`, so that
the elementary integral satisfies the maximal inequality of
`TauCeti.SimpleProcess.exists_forall_eLpNorm_iSup_integral_sub_le` with `p = 1`, for the measure `ν`
on `ι × Ω` which is the image of `‖ξ‖ P` by `ω ↦ (s, ω)`. The existence theorem then applies to
every strongly predictable process `V` with `E[‖V s‖ ‖ξ‖] < ∞`, bounded or not.
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti.Examples.SingleJump

/-- The `L¹` seminorm of a process for the image of `‖ξ‖ P` by `ω ↦ (s, ω)`. -/
private theorem eLpNorm_one_map_withDensity {ι Ω E F : Type*} [MeasurableSpace ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω}
    {ξ : Ω → F} {s : ι} (hξ : StronglyMeasurable ξ) {V : ι → Ω → E}
    (hV : StronglyMeasurable (uncurry V)) :
    eLpNorm (uncurry V) 1 ((P.withDensity fun ω ↦ ‖ξ ω‖ₑ).map (Prod.mk s)) =
      ∫⁻ ω, ‖ξ ω‖ₑ * ‖V s ω‖ₑ ∂P := by
  rw [eLpNorm_one_eq_lintegral_eNorm hV.aestronglyMeasurable,
    lintegral_map hV.eNorm measurable_prodMk_left]
  exact lintegral_withDensity_eq_lintegral_mul _ hξ.eNorm
    (hV.comp_measurable measurable_prodMk_left).eNorm

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral against the process `t ↦ 1_{s ≤ t} ξ`, for `⊥ < s`. -/
theorem integral_ite_le_apply (U : SimpleProcess E 𝓕) {s : ι} (hs : ⊥ < s) (ξ : Ω → F) (t : ι)
    (ω : Ω) :
    (U ●[B] fun t ω ↦ if s ≤ t then ξ ω else 0) t ω = if s ≤ t then B (U s ω) (ξ ω) else 0 := by
  rw [SimpleProcess.integral_apply]
  split_ifs with hst
  · rw [U.apply_of_ne_bot hs.ne', map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    -- The increment over `(q.1, q.2]` is `ξ` if this interval contains `s`, and `0` otherwise.
    have hle := U.le_of_mem_support_value q hq
    by_cases h1 : q.1 < s
    · by_cases h2 : s ≤ q.2 <;> simp [h1, h2, hst, h1.not_ge]
    · simp [h1, hst, not_lt.1 h1, (not_lt.1 h1).trans hle]
  · simp [hst]

variable [MeasurableSpace ι] {P : Measure Ω} {ξ : Ω → F} {s : ι}

/-- The elementary integrals against `t ↦ 1_{s ≤ t} ξ` satisfy the maximal inequality over all times
with `p = 1`, for the image of the measure `‖ξ‖ P` by `ω ↦ (s, ω)`. -/
theorem eLpNorm_iSup_integral_ite_le_le [TopologicalSpace ι] [OrderClosedTopology ι]
    [OpensMeasurableSpace ι] (hB : ‖B‖ ≤ 1) (hs : ⊥ < s) (hξ : StronglyMeasurable ξ)
    (U : SimpleProcess E 𝓕) :
    eLpNorm (fun ω ↦ ⨆ t ∈ (univ : Set ι),
        ‖(U ●[B] fun t ω ↦ if s ≤ t then ξ ω else 0) t ω‖ₑ) 1 P ≤
      eLpNorm (uncurry ⇑U) 1 ((P.withDensity fun ω ↦ ‖ξ ω‖ₑ).map (Prod.mk s)) := by
  have hU : StronglyMeasurable (uncurry ⇑U) :=
    U.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  have hUs : StronglyMeasurable (U s) := hU.comp_measurable measurable_prodMk_left
  have hsup (ω : Ω) : ⨆ t ∈ (univ : Set ι),
      ‖(U ●[B] fun t ω ↦ if s ≤ t then ξ ω else 0) t ω‖ₑ = ‖B (U s ω) (ξ ω)‖ₑ := by
    simp only [mem_univ, iSup_pos, integral_ite_le_apply U hs]
    refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le s (by simp))
    split_ifs <;> simp
  simp_rw [hsup]
  have hBU : StronglyMeasurable fun ω ↦ B (U s ω) (ξ ω) :=
    B.continuous₂.comp_stronglyMeasurable (hUs.prodMk hξ)
  rw [eLpNorm_eNorm _ hBU.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hBU.aestronglyMeasurable, eLpNorm_one_map_withDensity hξ hU]
  refine lintegral_mono fun ω ↦ ?_
  rw [mul_comm]
  have h : ‖B (U s ω) (ξ ω)‖ ≤ ‖U s ω‖ * ‖ξ ω‖ :=
    (B.le_opNorm₂ _ _).trans (by
      rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hB)
  simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    using ENNReal.ofReal_le_ofReal h

/-- For a strongly predictable process `V` with `E[‖V s‖ ‖ξ‖] < ∞`, the existence theorem gives a
limit of the elementary integrals against `t ↦ 1_{s ≤ t} ξ`. -/
example [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]
    [(atTop : Filter ι).IsCountablyGenerated] [CompleteSpace G] (hB : ‖B‖ ≤ 1) (hs : ⊥ < s)
    (hξ : StronglyMeasurable ξ) (hξ_int : Integrable ξ P) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hVξ : ∫⁻ ω, ‖ξ ω‖ₑ * ‖V s ω‖ₑ ∂P < ∞) :
    ∃ Y : ι → Ω → G, ∀ U : SimpleProcess E 𝓕,
      eLpNorm (fun ω ↦ ⨆ t ∈ (univ : Set ι),
          ‖(U ●[B] fun t ω ↦ if s ≤ t then ξ ω else 0) t ω - Y t ω‖ₑ) 1 P ≤
        eLpNorm (uncurry ⇑U - uncurry V) 1
          ((P.withDensity fun ω ↦ ‖ξ ω‖ₑ).map (Prod.mk s)) := by
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ‖ξ ω‖ₑ) :=
    isFiniteMeasure_withDensity hξ_int.2.ne
  have hVm : StronglyMeasurable (uncurry V) :=
    hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  have hV_mem : MemLp (uncurry V) 1 ((P.withDensity fun ω ↦ ‖ξ ω‖ₑ).map (Prod.mk s)) := by
    rwa [memLp_iff_eLpNorm_of_isFiniteMeasure, eLpNorm_one_map_withDensity hξ hVm]
  obtain ⟨Y, -, -, hY⟩ := SimpleProcess.exists_forall_eLpNorm_iSup_integral_sub_le (κ := Unit)
    (S := fun _ _ ↦ univ) le_rfl ENNReal.one_ne_top
    (fun _ ↦ eLpNorm_iSup_integral_ite_le_le hB hs hξ) hV fun _ ↦ hV_mem
  exact ⟨Y, hY ()⟩

end TauCeti.Examples.SingleJump
