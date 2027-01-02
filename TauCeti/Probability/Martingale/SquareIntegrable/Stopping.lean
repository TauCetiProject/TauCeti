/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Reflexive
import TauCeti.Probability.Martingale.SquareIntegrable.Complete
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Stopping in the space of square-integrable martingales

This file studies how stopping acts on the space `ℳ²(E)` of square-integrable martingales, for a
finite measure.

A sequence converging in `ℳ²(E)` has a subsequence whose paths converge almost surely, uniformly in
time, and these paths are right-continuous. So the paths can be evaluated along random times which
converge from above, and a relation `X n = (Y n)^(ρ n)` between square-integrable martingales passes
to the limit in `X`, in `Y` and in `ρ` simultaneously. This extends stopping identities from simple
integrands and stopping times with finitely many values.

For values in a Hilbert space, both stopping operations, `X ↦ X^τ` and `X ↦ 1_{τ > ⊥} X^τ` for a
stopping time `τ`, possibly infinite, are self-adjoint for the inner product of `ℳ²(E)`:
`⟪X^τ, Y⟫ = ⟪X, Y^τ⟫`. Indeed the terminal value of `X^τ` is `X_τ`, which is known at time `τ`,
and `E[Y_∞ | 𝓕_τ] = Y_τ`, so both sides are equal to `E⟪X_τ, Y_τ⟫`.

## Main statements

* `Filter.Tendsto.indist_stoppedProcess_of_tendsto`: the relation `X = Y^τ`, up to
  indistinguishability, passes to the limit.
* `TauCeti.SquareIntegrable.inner_mk_stoppedProcess_eq_integral_inner_stoppedValue'`,
  `TauCeti.SquareIntegrable.inner_mk_stopIndicator_eq_integral_indicator_inner_stoppedValue'`:
  the inner product of a stopped martingale with another one, as an integral of values at `τ`.
* `TauCeti.SquareIntegrable.inner_mk_stoppedProcess_left_eq_right`,
  `TauCeti.SquareIntegrable.inner_mk_stopIndicator_left_eq_right`: the two stopping operations are
  self-adjoint.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–17.

## Provenance

The argument for self-adjointness, which moves the stopping from one side of the inner product to
the other through `E[· | 𝓕_τ]`, is the one in the proof of `IsPurelyDiscontinuous.stoppedProcess` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Etienne Marion: file
`BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean` by Etienne Marion. No code was
copied.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped InnerProductSpace

section Limits

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The relation `X = Y^τ`, up to indistinguishability, passes to the limit in `ℳ²(E)`, jointly in
`X`, in `Y` and in the random time, if almost surely, for every time `t`, the times `min t (ρ n)`
converge to `min t τ` from above. The random times need not be stopping times. -/
theorem Filter.Tendsto.indist_stoppedProcess_of_tendsto {X Y : ℕ → SquareIntegrable E P 𝓕}
    {X' Y' : SquareIntegrable E P 𝓕} (hX : Tendsto X atTop (𝓝 X')) (hY : Tendsto Y atTop (𝓝 Y'))
    {ρ : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hρ : ∀ᵐ ω ∂P, ∀ t : ι, Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
      (𝓝[≥] min (t : WithTop ι) (τ ω)))
    (h : ∀ n, X n ≡ᵐ[P] stoppedProcess (Y n) (ρ n)) : X' ≡ᵐ[P] stoppedProcess Y' τ := by
  obtain ⟨φ, hφ, hφX⟩ := hX.exists_subseq_ae_tendstoUniformly
  obtain ⟨ψ, hψ, hψY⟩ := (hY.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformly
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  filter_upwards [hφX, hψY, ae_all_iff.2 h, hρ] with ω hωX hωY hω hωρ t
  refine tendsto_nhds_unique ((hωX.tendsto_at t).comp hψ.tendsto_atTop) ?_
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 (hωρ t)
  -- the paths of `Y'` are right-continuous, and those of `Y` converge uniformly
  have h₁ : Tendsto (fun n ↦ stoppedProcess Y' (ρ (φ (ψ n))) t ω) atTop
      (𝓝 (stoppedProcess Y' τ t ω)) := by
    simp only [stoppedProcess_eq_stoppedValue_apply]
    exact tendsto_stoppedValue_of_tendsto_of_le Y'
      (σ := fun n ω ↦ min (t : WithTop ι) (ρ (φ (ψ n)) ω))
      (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) (hlim.comp hφψ)
      (hφψ.eventually hle)
      (continuousWithinAt_Ioi_iff_Ici.1 ((Y'.isSquareIntegrable.isCadlag ω).isRightContinuous _))
  simp only [stoppedProcess_apply] at h₁
  refine (hωY.tendsto_apply_iff.2 h₁).congr fun n ↦ ?_
  simp only [Function.comp_apply, hω, stoppedProcess_apply]

end Limits

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι}

namespace SquareIntegrable

/-- Let `S` be a stopping operation which preserves indistinguishability, and such that the
terminal value of `S U`, for a square-integrable martingale `U`, is `1_A U_τ` for an event `A` known
at the stopping time `τ`. Then `⟪S X, Y⟫ = E[1_A ⟪X_τ, Y_τ⟫]` in `ℳ²(E)`. -/
private theorem inner_mk_eq_integral_indicator_inner_stoppedValue' [Nonempty ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (S : (ι → Ω → E) → ι → Ω → E)
    (hSc : ∀ {U V}, U ≡ᵐ[P] V → S U ≡ᵐ[P] S V)
    (hlim : ∀ {U}, IsSquareIntegrable U 𝓕 P →
      𝓕.limitProcess (S U) P =ᵐ[P] A.indicator (𝓕.stoppedValue' U τ P))
    (hSX : IsAESquareIntegrable (S X) 𝓕 P) :
    ⟪mk (S X) hSX, mk Y hY⟫_ℝ =
      ∫ ω, A.indicator
        (fun ω ↦ ⟪𝓕.stoppedValue' X τ P ω, 𝓕.stoppedValue' Y τ P ω⟫_ℝ) ω ∂P := by
  borelize ι
  have hE : HasRNP E := .of_innerProductSpace ℝ
  -- Pass to square-integrable martingales indistinguishable from `X` and `Y`.
  obtain ⟨X', hX', hXX'⟩ := isAESquareIntegrable_def.1 hX
  obtain ⟨Y', hY', hYY'⟩ := isAESquareIntegrable_def.1 hY
  have hξ : MemLp (A.indicator (𝓕.stoppedValue' X' τ P)) 2 P :=
    (hX'.memLp_two_stoppedValue' hE hτ).indicator
      (hτ.measurableSpace_le _ hA).nullMeasurableSet
  have hY'2 : MemLp (𝓕.limitProcess Y' P) 2 P := hY'.memLp_limitProcess hE
  have hint : Integrable (fun ω ↦
      ⟪A.indicator (𝓕.stoppedValue' X' τ P) ω, 𝓕.limitProcess Y' P ω⟫_ℝ) P :=
    hξ.integrable_inner (𝕜 := ℝ) hY'2
  -- Pairing with a function known at time `τ`, `Y_∞` can be replaced by `E[Y_∞ | 𝓕_τ] = Y_τ`.
  have h := TauCeti.MeasureTheory.integral_bilin_condExp (innerSL ℝ) hτ.measurableSpace_le
    ((hX'.isStronglyProgressive.stronglyMeasurable_stoppedValue' hτ).indicator
      hA).aestronglyMeasurable hint (hY'2.integrable one_le_two)
  rw [(mk_eq_mk (hY := hSX.congr (hSc hXX'))).2 (hSc hXX'),
    (mk_eq_mk (hY := hY'.isAESquareIntegrable)).2 hYY', inner_mk_eq_integral_inner_limitProcess]
  refine (integral_congr_ae ?_).trans (h.symm.trans (integral_congr_ae ?_))
  · filter_upwards [hlim hX'] with ω hω
    rw [hω, innerSL_apply_apply]
  · filter_upwards [hY'.condExp_limitProcess_ae_eq_stoppedValue' hE hτ,
      𝓕.stoppedValue'_congr (τ := τ) hXX', 𝓕.stoppedValue'_congr (τ := τ) hYY'] with ω hω hXω hYω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, hω, hXω, hYω, innerSL_apply_apply]
    · simp [hA]

/-- The inner product of `X^τ` and `Y` in `ℳ²(E)` is `E⟪X_τ, Y_τ⟫`, for every stopping time
`τ`. -/
theorem inner_mk_stoppedProcess_eq_integral_inner_stoppedValue' [Nonempty ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    ⟪mk (stoppedProcess X τ) (hX.stoppedProcess hτ), mk Y hY⟫_ℝ =
      ∫ ω, ⟪𝓕.stoppedValue' X τ P ω, 𝓕.stoppedValue' Y τ P ω⟫_ℝ ∂P := by
  simpa only [Set.indicator_univ] using
    inner_mk_eq_integral_indicator_inner_stoppedValue' hX hY hτ .univ (stoppedProcess · τ)
      (fun h ↦ h.stoppedProcess τ)
      (fun hU ↦ by
        simpa only [Set.indicator_univ] using
          hU.limitProcess_stoppedProcess (.of_innerProductSpace ℝ) hτ)
      (hX.stoppedProcess hτ)

/-- The inner product of `1_{τ > ⊥} X^τ` and `Y` in `ℳ²(E)` is `E[1_{τ > ⊥} ⟪X_τ, Y_τ⟫]`, for
every stopping time `τ`. -/
theorem inner_mk_stopIndicator_eq_integral_indicator_inner_stoppedValue' [OrderBot ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    ⟪mk (stopIndicator τ X) (hX.stopIndicator hτ), mk Y hY⟫_ℝ =
      ∫ ω, {ω | ⊥ < τ ω}.indicator
        (fun ω ↦ ⟪𝓕.stoppedValue' X τ P ω, 𝓕.stoppedValue' Y τ P ω⟫_ℝ) ω ∂P :=
  inner_mk_eq_integral_indicator_inner_stoppedValue' hX hY hτ (hτ.measurableSet_gt' ⊥)
    (stopIndicator τ) (fun h ↦ h.stopIndicator τ)
    (fun hU ↦ hU.limitProcess_stopIndicator (.of_innerProductSpace ℝ) hτ) _

/-- **Stopping is self-adjoint** on `ℳ²(E)`: `⟪X^τ, Y⟫ = ⟪X, Y^τ⟫` for every stopping time `τ`. -/
theorem inner_mk_stoppedProcess_left_eq_right [Nonempty ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    ⟪mk (stoppedProcess X τ) (hX.stoppedProcess hτ), mk Y hY⟫_ℝ =
      ⟪mk X hX, mk (stoppedProcess Y τ) (hY.stoppedProcess hτ)⟫_ℝ := by
  rw [inner_mk_stoppedProcess_eq_integral_inner_stoppedValue' hX hY hτ, real_inner_comm,
    inner_mk_stoppedProcess_eq_integral_inner_stoppedValue' hY hX hτ]
  simp only [real_inner_comm]

/-- The operation `X ↦ 1_{τ > ⊥} X^τ` is self-adjoint on `ℳ²(E)`, for every stopping time `τ`. -/
theorem inner_mk_stopIndicator_left_eq_right [OrderBot ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    ⟪mk (stopIndicator τ X) (hX.stopIndicator hτ), mk Y hY⟫_ℝ =
      ⟪mk X hX, mk (stopIndicator τ Y) (hY.stopIndicator hτ)⟫_ℝ := by
  rw [inner_mk_stopIndicator_eq_integral_indicator_inner_stoppedValue' hX hY hτ, real_inner_comm,
    inner_mk_stopIndicator_eq_integral_indicator_inner_stoppedValue' hY hX hτ]
  simp only [real_inner_comm]

end SquareIntegrable

end TauCeti
