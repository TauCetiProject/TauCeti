/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableVariation
import TauCeti.Probability.Process.Filtration.TruncTop

/-!
# Examples: finite, locally integrable and integrable variation are different

* The deterministic process `A_t = t` on `ℝ≥0` has locally integrable variation for every finite
  measure, but it does not have integrable variation unless the measure is zero: integrable
  variation bounds the expected total variation over the whole time set, not over each `[0, t]`.
* An adapted process of finite variation need not have locally integrable variation. On `ℕ`, reveal
  at time `1` a random variable `ξ` with `E|ξ| = ∞`, starting from the trivial σ-algebra at time
  `0`, and let `A_0 = 0` and `A_n = ξ` for `n ≥ 1`. A stopping time is either `0` everywhere or
  positive everywhere, so no localization can remove the jump `ξ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.FiniteVariation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The deterministic process `A_t = t` on `ℝ≥0` has finite variation. -/
theorem hasFiniteVariation_time : HasFiniteVariation (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
  hasFiniteVariation_of_monotone (fun _ ↦ NNReal.coe_mono)
    fun _ ↦ NNReal.continuous_coe.isRightContinuous

/-- The deterministic process `A_t = t` on `ℝ≥0` has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_time [IsFiniteMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) :
    HasLocallyIntegrableVariation (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) 𝓕 P := by
  refine hasFiniteVariation_time
    |>.hasLocallyIntegrableVariation_of_lintegral_eVariationOn_Iic_lt_top fun t ↦ ?_
  rw [lintegral_const]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top P univ)
  rw [← Icc_bot, ← univ_inter (Icc ⊥ t),
    (NNReal.coe_mono.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
  exact ENNReal.ofReal_lt_top

/-- The deterministic process `A_t = t` on `ℝ≥0` does not have integrable variation under a nonzero
measure. -/
theorem not_hasIntegrableVariation_time [NeZero P] :
    ¬ HasIntegrableVariation (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) P := by
  have h : eVariationOn ((↑) : ℝ≥0 → ℝ) univ = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    simpa [edist_dist, NNReal.dist_eq] using
      eVariationOn.edist_le ((↑) : ℝ≥0 → ℝ) (mem_univ r) (mem_univ 0)
  intro hA
  have := hA.lintegral_eVariationOn_lt_top
  simp [h, NeZero.ne P] at this

/-- For a random variable `ξ` which is not integrable, there is an adapted process of finite
variation, constant equal to `ξ` from time `1` on, which does not have locally integrable
variation. -/
theorem exists_stronglyAdapted_hasFiniteVariation_not_hasLocallyIntegrableVariation {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable ξ) (hint : ∫⁻ ω, ‖ξ ω‖ₑ ∂P = ∞) :
    ∃ (𝓕 : Filtration ℕ mΩ) (A : ℕ → Ω → ℝ), StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      (∀ n ≠ 0, A n = ξ) ∧ ¬ HasLocallyIntegrableVariation A 𝓕 P := by
  let 𝓕 : Filtration ℕ mΩ := (⊥ : Filtration ℕ mΩ).truncTop 1
  have h𝓕 : 𝓕 0 = ⊥ := Filtration.truncTop_of_lt one_pos
  let A : ℕ → Ω → ℝ := fun n ↦ if n = 0 then 0 else ξ
  have hA : HasFiniteVariation A := hasFiniteVariation_of_locallyFiniteOrder A
  refine ⟨𝓕, A, fun n ↦ ?_, hA, fun n hn ↦ by simp [A, hn], fun hloc ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact stronglyMeasurable_zero
    · have h : 𝓕 n = mΩ := Filtration.truncTop_of_le (Nat.one_le_iff_ne_zero.2 hn)
      rw [h]
      simpa [A, hn] using hξ
  obtain ⟨τ, hτ, h⟩ := hasLocallyIntegrableVariation_iff.1 hloc
  have : NeZero P := ⟨fun hP ↦ by simp [hP] at hint⟩
  obtain ⟨ω₀, hω₀⟩ := hτ.tendsto_top.exists
  obtain ⟨n, hn⟩ := (hω₀.eventually (lt_mem_nhds (WithTop.coe_lt_top 0))).exists
  have hpos := ((hτ.isStoppingTime n).forall_le_or_forall_not_le_of_eq_bot h𝓕).resolve_left
    fun hle ↦ (hle ω₀).not_gt hn
  have hvar := (hA.hasIntegrableVariation_stopIndicator_iff (τ n)).1 (h n)
  refine ((lintegral_mono fun ω ↦ ?_).trans_lt hvar).ne hint
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ τ n ω := (WithTop.coe_covBy_coe.2 (by simp)).ge_of_gt
    (not_le.1 (hpos ω))
  have hedist := eVariationOn.edist_le (A · ω) (s := {t : ℕ | (t : WithTop ℕ) ≤ τ n ω}) h1
    (y := 0) (not_le.1 (hpos ω)).le
  simpa [A] using hedist

end TauCeti.Examples.FiniteVariation
