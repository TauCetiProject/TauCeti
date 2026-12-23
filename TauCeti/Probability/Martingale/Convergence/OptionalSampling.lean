/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
public import TauCeti.Probability.Process.Filtration.StoppedValue
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.Stopping

/-!
# Optional sampling at infinite stopping times

Let `X` be a martingale for a finite measure, with almost surely right-continuous paths and closed
by an integrable variable, that is `X_t = E[Z | 𝓕_t]` almost surely for every `t`. It converges
almost surely to its terminal value `X_∞`, Mathlib's `𝓕.limitProcess X P`, and its value `X_τ` at a
stopping time `τ` makes sense where `τ = ⊤`, with `X_⊤ = X_∞`: this is
`MeasureTheory.Filtration.stoppedValue'`. This file proves the optional sampling theorem for these
values, without any bound on the stopping times: `X_τ = E[X_∞ | 𝓕_τ]`, and
`X_{min τ σ} = E[X_τ | 𝓕_σ]` for two stopping times.

The time set is a linear order whose order topology is second countable, such as `ℕ`, `ℝ≥0` or a
closed interval. The martingale is assumed strongly progressive, which is automatic when all its
paths are right-continuous, by
`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`. Neither the usual
conditions nor any other condition on the filtration is needed.

As in `TauCeti.Probability.Martingale.Convergence.UniformIntegrable`, each result is stated for a
martingale closed by a given `Z`, with values in any Banach space, and then for a uniformly
integrable martingale with values in a space with the Radon–Nikodým property.

## Main results

* `MeasureTheory.Martingale.condExp_limitProcess_ae_eq_stoppedValue'`: `E[X_∞ | 𝓕_τ] = X_τ`.
* `MeasureTheory.Martingale.stoppedValue'_min_ae_eq_condExp`: `X_{min τ σ} = E[X_τ | 𝓕_σ]`.
* `MeasureTheory.Martingale.condExp_stoppedValue'_ae_eq_stoppedProcess`: the stopped process `X^τ`
  is closed by `X_τ`.
* `MeasureTheory.Martingale.integrable_stoppedValue'` and
  `MeasureTheory.Martingale.eLpNorm_stoppedValue'_le`: `X_τ` is integrable, and
  `‖X_τ‖_p ≤ ‖X_∞‖_p` for `p ≥ 1`.

The versions for a martingale closed by a given variable have the suffix `_of_ae_eq_condExp`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter II.

## Provenance

The statements at an infinite stopping time for uniformly integrable martingales correspond to those
of brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Kexing Ying: file
`BrownianMotion/StochasticIntegral/OptionalSampling.lean`, declarations
`Martingale.integrable_stoppedValue'` and `Martingale.condExp_limitProcess_ae_eq'`. The proofs are
different: they compare the σ-algebras on `{τ = ⊤}` and on the events `{τ ≤ t}`.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-! ### Closed martingales -/

section Closed

variable [CompleteSpace E]

/-- **Optional sampling at infinity** for a closed martingale: if `X` is a strongly progressive
martingale with almost surely right-continuous paths, closed by `Z`, then for every stopping time
`τ`, possibly infinite, the conditional expectation of its terminal value given the past of `τ` is
its value at `τ`. -/
theorem condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) :
    P[𝓕.limitProcess X P | hτ.measurableSpace] =ᵐ[P] 𝓕.stoppedValue' X τ P := by
  -- On `{τ = ⊤}` the past of `τ` is the whole of `⨆ t, 𝓕 t`, for which the limit is measurable.
  have htop : ∀ᵐ ω ∂P, τ ω = ⊤ →
      (P[𝓕.limitProcess X P | hτ.measurableSpace]) ω = 𝓕.limitProcess X P ω := by
    have h := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := 𝓕.limitProcess X P)
      (iSup_le 𝓕.le) hτ.measurableSpace_le hτ.measurableSet_eq_top'
      fun s ↦ (hτ.measurableSet_eq_top_inter_iff s).symm
    rw [condExp_of_stronglyMeasurable (iSup_le 𝓕.le) 𝓕.stronglyMeasurable_limitProcess
      (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ)] at h
    exact ((ae_restrict_iff' hτ.measurableSet_eq_top).1 h).mono fun ω hω hτω ↦ (hω hτω).symm
  -- On `{τ ≤ t}` the past of `τ` is that of `min τ t`, a bounded stopping time.
  have hle (t : ι) : ∀ᵐ ω ∂P, τ ω ≤ t →
      (P[𝓕.limitProcess X P | hτ.measurableSpace]) ω = 𝓕.stoppedValue' X τ P ω := by
    have hsamp : stoppedValue X (fun ω ↦ min (τ ω) t) =ᵐ[P]
        P[𝓕.limitProcess X P | (hτ.min_const t).measurableSpace] :=
      (hX.stoppedValue_ae_eq_condExp_of_le_const' hprog hRC (hτ.min_const t)
        fun _ ↦ min_le_right _ _).trans <|
      (condExp_congr_ae (hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ t).symm).trans
        (condExp_condExp_of_le
          ((hτ.min_const t).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _) (𝓕.le t))
    filter_upwards [hsamp, (ae_restrict_iff' (𝓕.le t _ (hτ t))).1
      (condExp_min_stopping_time_ae_eq_restrict_le_const (μ := P) (f := 𝓕.limitProcess X P) hτ t)]
      with ω h₁ h₂ hω
    rw [← h₂ hω, ← h₁, 𝓕.stoppedValue'_eq_stoppedProcess hω, stoppedProcess_eq_stoppedValue]
    simp only [min_comm]
  -- Countably many of the events `{τ ≤ t}` cover `{τ < ⊤}`.
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [htop, ae_all_iff.2 fun n ↦ hle (u n)] with ω h₁ h₂
  cases hω : τ ω with
  | top => rw [h₁ hω, 𝓕.stoppedValue'_of_eq_top hω]
  | coe s =>
    obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop s).exists
    exact h₂ n (hω ▸ WithTop.coe_le_coe.2 hn)

/-- The value at a stopping time, possibly infinite, of a strongly progressive closed martingale
with almost surely right-continuous paths is integrable. -/
theorem integrable_stoppedValue'_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (𝓕.stoppedValue' X τ P) P :=
  integrable_condExp.congr
    (hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ hτ)

/-- For `p ≥ 1`, the `Lᵖ` seminorm of the value at a stopping time, possibly infinite, of a strongly
progressive closed martingale with almost surely right-continuous paths is at most that of the
terminal value. Both may be infinite. -/
theorem eLpNorm_stoppedValue'_le_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕.stoppedValue' X τ P) p P ≤ eLpNorm (𝓕.limitProcess X P) p P :=
  (eLpNorm_congr_ae (hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ
    hτ).symm).trans_le (eLpNorm_condExp_le_eLpNorm _ hp)

/-- **Optional sampling** at two stopping times, both possibly infinite: for a strongly progressive
closed martingale `X` with almost surely right-continuous paths, the conditional expectation of the
value at `τ` given the past of `σ` is the value at `min τ σ`. -/
theorem stoppedValue'_min_ae_eq_condExp_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ) :
    𝓕.stoppedValue' X (fun ω ↦ min (τ ω) (σ ω)) P =ᵐ[P]
      P[𝓕.stoppedValue' X τ P | hσ.measurableSpace] := by
  simp only [min_comm (τ _)]
  have hle : (hσ.min hτ).measurableSpace ≤ hτ.measurableSpace :=
    (hσ.min hτ).measurableSpace_mono hτ fun _ ↦ min_le_right _ _
  calc 𝓕.stoppedValue' X (fun ω ↦ min (σ ω) (τ ω)) P
      =ᵐ[P] P[𝓕.limitProcess X P | (hσ.min hτ).measurableSpace] :=
        (hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ _).symm
    _ =ᵐ[P] P[P[𝓕.limitProcess X P | hτ.measurableSpace] | (hσ.min hτ).measurableSpace] :=
        (condExp_condExp_of_le hle hτ.measurableSpace_le).symm
    _ =ᵐ[P] P[𝓕.stoppedValue' X τ P | (hσ.min hτ).measurableSpace] :=
        condExp_congr_ae
          (hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ hτ)
    _ =ᵐ[P] P[𝓕.stoppedValue' X τ P | hσ.measurableSpace] :=
        condExp_min_stopping_time_ae_eq_of_stronglyMeasurable hσ hτ
          (hprog.stronglyMeasurable_stoppedValue' hτ)

/-- A strongly progressive closed martingale `X` with almost surely right-continuous paths, stopped
at a stopping time `τ`, possibly infinite, is closed by its value at `τ`. -/
theorem condExp_stoppedValue'_ae_eq_stoppedProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    P[𝓕.stoppedValue' X τ P | 𝓕 t] =ᵐ[P] stoppedProcess X τ t := by
  have h := hX.stoppedValue'_min_ae_eq_condExp_of_ae_eq_condExp hprog hRC hZ hτ
    (isStoppingTime_const 𝓕 t)
  simp only [min_comm (τ _), 𝓕.stoppedValue'_const_min, IsStoppingTime.measurableSpace_const] at h
  exact h.symm

end Closed

/-! ### Uniformly integrable martingales

In a space with the Radon–Nikodým property, a uniformly integrable martingale is closed, so the
results above apply to it. -/

/-- **Optional sampling at infinity**: for a strongly progressive uniformly integrable martingale
with almost surely right-continuous paths and values in a space with the Radon–Nikodým property, the
conditional expectation of the terminal value given the past of a stopping time `τ`, possibly
infinite, is the value at `τ`. -/
theorem condExp_limitProcess_ae_eq_stoppedValue' (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hprog : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    P[𝓕.limitProcess X P | hτ.measurableSpace] =ᵐ[P] 𝓕.stoppedValue' X τ P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ hτ

/-- The value at a stopping time, possibly infinite, of a strongly progressive uniformly integrable
martingale with almost surely right-continuous paths and values in a space with the Radon–Nikodým
property is integrable. -/
theorem integrable_stoppedValue' (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hprog : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (𝓕.stoppedValue' X τ P) P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.integrable_stoppedValue'_of_ae_eq_condExp hprog hRC hZ hτ

/-- For `p ≥ 1`, the `Lᵖ` seminorm of the value at a stopping time, possibly infinite, of a strongly
progressive uniformly integrable martingale with almost surely right-continuous paths and values in
a space with the Radon–Nikodým property is at most that of the terminal value. Both may be
infinite. -/
theorem eLpNorm_stoppedValue'_le (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hprog : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕.stoppedValue' X τ P) p P ≤ eLpNorm (𝓕.limitProcess X P) p P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.eLpNorm_stoppedValue'_le_of_ae_eq_condExp hprog hRC hZ hτ hp

/-- **Optional sampling** at two stopping times, both possibly infinite: for a strongly progressive
uniformly integrable martingale with almost surely right-continuous paths and values in a space with
the Radon–Nikodým property, the conditional expectation of the value at `τ` given the past of `σ` is
the value at `min τ σ`. -/
theorem stoppedValue'_min_ae_eq_condExp (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hprog : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ)
    (hσ : IsStoppingTime 𝓕 σ) :
    𝓕.stoppedValue' X (fun ω ↦ min (τ ω) (σ ω)) P =ᵐ[P]
      P[𝓕.stoppedValue' X τ P | hσ.measurableSpace] := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.stoppedValue'_min_ae_eq_condExp_of_ae_eq_condExp hprog hRC hZ hτ hσ

/-- A strongly progressive uniformly integrable martingale with almost surely right-continuous paths
and values in a space with the Radon–Nikodým property, stopped at a stopping time `τ`, possibly
infinite, is closed by its value at `τ`. -/
theorem condExp_stoppedValue'_ae_eq_stoppedProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hprog : IsStronglyProgressive 𝓕 X)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    P[𝓕.stoppedValue' X τ P | 𝓕 t] =ᵐ[P] stoppedProcess X τ t := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.condExp_stoppedValue'_ae_eq_stoppedProcess_of_ae_eq_condExp hprog hRC hZ hτ t

end MeasureTheory.Martingale
