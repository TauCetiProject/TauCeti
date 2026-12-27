/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
public import TauCeti.Probability.Process.StoppedValue.Limit
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.Cadlag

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
closed interval. The integrability of `X_τ`, the bound on its `Lᵖ` norm and the identity
`E[X_τ | 𝓕_t] = X^τ_t` do not need `X_τ` to be measurable for the past of `τ`. The conditional
expectations given the past of a stopping time do, and there the martingale is assumed strongly
progressive, which is automatic when all its paths are right-continuous, by
`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`. Neither the usual
conditions nor any other condition on the filtration is needed.

As in `TauCeti.Probability.Martingale.Convergence.UniformIntegrable`, each result is stated for a
martingale closed by a given `Z`, with values in any Banach space, and then for a uniformly
integrable martingale with values in a space with the Radon–Nikodým property.

## Main results

* `MeasureTheory.Martingale.integrable_stoppedValue'` and
  `MeasureTheory.Martingale.eLpNorm_stoppedValue'_le`: `X_τ` is integrable, and
  `‖X_τ‖_p ≤ ‖X_∞‖_p` for `p ≥ 1`.
* `MeasureTheory.Martingale.condExp_stoppedValue'_ae_eq_stoppedProcess`: the stopped process `X^τ`
  is closed by `X_τ`.
* `MeasureTheory.Martingale.condExp_limitProcess_ae_eq_stoppedValue'`: `E[X_∞ | 𝓕_τ] = X_τ`, for a
  strongly progressive martingale.
* `MeasureTheory.Martingale.stoppedValue'_min_ae_eq_condExp`: `X_{min τ σ} = E[X_τ | 𝓕_σ]`, for a
  strongly progressive martingale.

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
different: integrability passes to the limit in the bounds for the stopped process, and the
conditional expectation compares the σ-algebras on `{τ = ⊤}` and on the events `{τ ≤ t}`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-! ### Closed martingales -/

section Closed

variable [CompleteSpace E]

/-- For `p ≥ 1`, the `Lᵖ` seminorm of the value at a stopping time, possibly infinite, of a closed
martingale with almost surely right-continuous paths is at most that of the terminal value. Both may
be infinite. No progressivity is needed. -/
theorem eLpNorm_stoppedValue'_le_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    (hτ : IsStoppingTime 𝓕 τ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕.stoppedValue' X τ P) p P ≤ eLpNorm (𝓕.limitProcess X P) p P := by
  have hlim := (hX.hasLimitProcess_of_ae_eq_condExp hRC hZ).ae_tendsto_stoppedProcess τ
  have hmeas (t : ι) := (hX.integrable_stoppedProcess hRC hτ t).aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun t ↦ ?_) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) hlim
  rw [← hX.iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp hRC hZ hp]
  exact (hX.eLpNorm_stoppedProcess_le hRC hτ hp t).trans (le_iSup (fun t ↦ eLpNorm (X t) p P) t)

/-- The value at a stopping time, possibly infinite, of a closed martingale with almost surely
right-continuous paths is integrable. No progressivity is needed. -/
theorem integrable_stoppedValue'_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    (hτ : IsStoppingTime 𝓕 τ) : Integrable (𝓕.stoppedValue' X τ P) P :=
  memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
    (hX.eLpNorm_stoppedValue'_le_of_ae_eq_condExp hRC hZ hτ le_rfl).trans_lt
      (memLp_one_iff_integrable.2
        (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ)).eLpNorm_lt_top

/-- For `p ≥ 1`, stopping a closed martingale `X` with almost surely right-continuous paths does not
increase the `Lᵖ` distance between its value at time `s` and its terminal value. -/
private theorem eLpNorm_stoppedProcess_sub_stoppedValue'_le (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    (hτ : IsStoppingTime 𝓕 τ) {p : ℝ≥0∞} (hp : 1 ≤ p) (s : ι) :
    eLpNorm (stoppedProcess X τ s - 𝓕.stoppedValue' X τ P) p P ≤
      eLpNorm (X s - 𝓕.limitProcess X P) p P := by
  have hmeas (t : ι) := (hX.integrable_stoppedProcess hRC hτ t).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ (stoppedProcess X τ s - stoppedProcess X τ u) ω) atTop
      (𝓝 ((stoppedProcess X τ s - 𝓕.stoppedValue' X τ P) ω)) :=
    ((hX.hasLimitProcess_of_ae_eq_condExp hRC hZ).ae_tendsto_stoppedProcess τ).mono
      fun ω hω ↦ tendsto_const_nhds.sub hω
  refine Lp.eLpNorm_le_of_ae_tendsto ((eventually_ge_atTop s).mono fun u hu ↦ ?_)
    (fun u ↦ (hmeas s).sub (hmeas u))
    (aestronglyMeasurable_of_tendsto_ae atTop (fun u ↦ (hmeas s).sub (hmeas u)) hlim) hlim
  -- `X^τ_s - X^τ_u` is the value at time `u` of the martingale `X_{min s ·} - X`, stopped at `τ`.
  have hY := (hX.const_min s).sub hX
  have hYRC : ∀ᵐ ω ∂P, IsRightContinuous (((fun t ↦ X (min s t)) - X) · ω) := hRC.mono fun ω hω ↦ by
    simpa only [min_comm s, Pi.sub_def] using (hω.comp_min_const s).sub hω
  have hstop : stoppedProcess X τ s - stoppedProcess X τ u =
      stoppedProcess ((fun t ↦ X (min s t)) - X) τ u := by
    ext ω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (u : WithTop ι) (τ ω)))
    have hsr : min (s : WithTop ι) (τ ω) = (min s r : ι) := by
      rw [WithTop.coe_min, hr, ← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hu)]
    have hval (Y : ι → Ω → E) {t q : ι} (h : min (t : WithTop ι) (τ ω) = q) :
        stoppedProcess Y τ t ω = Y q ω := by simp [stoppedProcess, h]
    simp only [Pi.sub_apply, hval _ hsr, hval _ hr.symm]
  calc eLpNorm (stoppedProcess X τ s - stoppedProcess X τ u) p P
      ≤ eLpNorm (X s - X u) p P := by
        simpa only [hstop, Pi.sub_apply, min_eq_left hu] using
          hY.eLpNorm_stoppedProcess_le hYRC hτ hp u
    _ = eLpNorm (P[X s - 𝓕.limitProcess X P | 𝓕 u]) p P := by
        refine eLpNorm_congr_ae (.trans (.sub ?_ ?_) (condExp_sub (hX.integrable s)
          (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ) (𝓕 u)).symm)
        · rw [condExp_of_stronglyMeasurable (𝓕.le u) (hX.stronglyAdapted.stronglyMeasurable_le hu)
            (hX.integrable s)]
        · exact (hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ u).symm
    _ ≤ eLpNorm (X s - 𝓕.limitProcess X P) p P := eLpNorm_condExp_le_eLpNorm _ hp

/-- A closed martingale `X` with almost surely right-continuous paths, stopped at a stopping time
`τ`, possibly infinite, is closed by its value at `τ`. No progressivity is needed. -/
theorem condExp_stoppedValue'_ae_eq_stoppedProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    P[𝓕.stoppedValue' X τ P | 𝓕 t] =ᵐ[P] stoppedProcess X τ t := by
  have hint := hX.integrable_stoppedValue'_of_ae_eq_condExp hRC hZ hτ
  -- `X^τ_t = E[X^τ_s | 𝓕 t]` for `s ≥ t`, and `X^τ_s` tends to `X_τ` in `L¹`.
  have hle : ∀ᶠ s in atTop, eLpNorm (stoppedProcess X τ t - P[𝓕.stoppedValue' X τ P | 𝓕 t]) 1 P ≤
      eLpNorm (X s - 𝓕.limitProcess X P) 1 P := by
    filter_upwards [eventually_ge_atTop t] with s hts
    have hs : P[stoppedProcess X τ s | 𝓕 t] =ᵐ[P] stoppedProcess X τ t := by
      have h := hX.condExp_stoppedValue_ae_eq_stoppedProcess hRC
        ((isStoppingTime_const 𝓕 s).min hτ) (fun _ ↦ min_le_left _ _) t
      rw [stoppedProcess_eq_stoppedValue] at h ⊢
      simpa only [← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hts)] using h
    calc eLpNorm (stoppedProcess X τ t - P[𝓕.stoppedValue' X τ P | 𝓕 t]) 1 P
        = eLpNorm (P[stoppedProcess X τ s - 𝓕.stoppedValue' X τ P | 𝓕 t]) 1 P :=
          eLpNorm_congr_ae ((hs.symm.sub .rfl).trans
            (condExp_sub (hX.integrable_stoppedProcess hRC hτ s) hint (𝓕 t)).symm)
      _ ≤ eLpNorm (stoppedProcess X τ s - 𝓕.stoppedValue' X τ P) 1 P :=
          eLpNorm_condExp_le_eLpNorm _ le_rfl
      _ ≤ eLpNorm (X s - 𝓕.limitProcess X P) 1 P :=
          hX.eLpNorm_stoppedProcess_sub_stoppedValue'_le hRC hZ hτ le_rfl s
  have hzero := ge_of_tendsto (hX.tendsto_eLpNorm_limitProcess_of_ae_eq_condExp hRC hZ
    ENNReal.one_ne_top (memLp_one_iff_integrable.2
      (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ))) hle
  exact ((sub_ae_eq_zero _ _).1
    ((eLpNorm_eq_zero_iff one_ne_zero).1 (nonpos_iff_eq_zero.1 hzero))).symm

variable [MeasurableSpace ι] [BorelSpace ι]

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
      fun s ↦ by simp only [inter_comm _ s, hτ.measurableSet_inter_eq_top_iff]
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

/-- **Optional sampling** at two stopping times, both possibly infinite: for a strongly progressive
closed martingale `X` with almost surely right-continuous paths, the conditional expectation of the
value at `τ` given the past of `σ` is the value at `min τ σ`. -/
theorem stoppedValue'_min_ae_eq_condExp_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hprog : IsStronglyProgressive 𝓕 X) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ) :
    𝓕.stoppedValue' X (fun ω ↦ min (τ ω) (σ ω)) P =ᵐ[P]
      P[𝓕.stoppedValue' X τ P | hσ.measurableSpace] := by
  simp only [min_comm (τ _)]
  have hsamp {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) :=
    hX.condExp_limitProcess_ae_eq_stoppedValue'_of_ae_eq_condExp hprog hRC hZ hρ
  exact (hsamp (hσ.min hτ)).symm.trans <|
    (condExp_condExp_stopping_time_ae_eq hσ hτ).symm.trans (condExp_congr_ae (hsamp hτ))

end Closed

/-! ### Uniformly integrable martingales

In a space with the Radon–Nikodým property, a uniformly integrable martingale is closed, so the
results above apply to it. -/

/-- For `p ≥ 1`, the `Lᵖ` seminorm of the value at a stopping time, possibly infinite, of a
uniformly integrable martingale with almost surely right-continuous paths and values in a space with
the Radon–Nikodým property is at most that of the terminal value. Both may be infinite. No
progressivity is needed. -/
theorem eLpNorm_stoppedValue'_le (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕.stoppedValue' X τ P) p P ≤ eLpNorm (𝓕.limitProcess X P) p P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.eLpNorm_stoppedValue'_le_of_ae_eq_condExp hRC hZ hτ hp

/-- The value at a stopping time, possibly infinite, of a uniformly integrable martingale with
almost surely right-continuous paths and values in a space with the Radon–Nikodým property is
integrable. No progressivity is needed. -/
theorem integrable_stoppedValue' (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) : Integrable (𝓕.stoppedValue' X τ P) P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.integrable_stoppedValue'_of_ae_eq_condExp hRC hZ hτ

/-- A uniformly integrable martingale with almost surely right-continuous paths and values in a
space with the Radon–Nikodým property, stopped at a stopping time `τ`, possibly infinite, is closed
by its value at `τ`. No progressivity is needed. -/
theorem condExp_stoppedValue'_ae_eq_stoppedProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    P[𝓕.stoppedValue' X τ P | 𝓕 t] =ᵐ[P] stoppedProcess X τ t := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.condExp_stoppedValue'_ae_eq_stoppedProcess_of_ae_eq_condExp hRC hZ hτ t

variable [MeasurableSpace ι] [BorelSpace ι]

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

end MeasureTheory.Martingale
