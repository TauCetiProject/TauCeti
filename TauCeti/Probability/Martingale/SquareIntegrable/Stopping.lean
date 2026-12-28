/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import TauCeti.Probability.Martingale.SquareIntegrable.Complete
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Stopping and limits of square-integrable martingales

A sequence converging in the space `ℳ²(E)` of square-integrable martingales has a subsequence whose
paths converge almost surely, uniformly in time, and these paths are right-continuous. So the paths
can be evaluated along random times which converge from above, and a relation `X n = (Y n)^(ρ n)`
between square-integrable martingales passes to the limit in `X`, in `Y` and in `ρ` simultaneously.
This extends stopping identities from simple integrands and stopping times with finitely many
values.

## Main statements

* `TauCeti.SquareIntegrable.indist_stoppedProcess_of_tendsto`: the relation `X = Y^τ`, up to
  indistinguishability, passes to the limit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The relation `X = Y^τ`, up to indistinguishability, passes to the limit in `ℳ²(E)`, jointly in
`X`, in `Y` and in the random time, if for every time `t` the times `min t (ρ n)` converge to
`min t τ` from above. The random times need not be stopping times. -/
theorem indist_stoppedProcess_of_tendsto {X Y : ℕ → SquareIntegrable E P 𝓕}
    {X' Y' : SquareIntegrable E P 𝓕} (hX : Tendsto X atTop (𝓝 X')) (hY : Tendsto Y atTop (𝓝 Y'))
    {ρ : ℕ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hρ : ∀ (t : ι) ω, Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
      (𝓝[≥] min (t : WithTop ι) (τ ω)))
    (h : ∀ n, X n ≡ᵐ[P] stoppedProcess (Y n) (ρ n)) : X' ≡ᵐ[P] stoppedProcess Y' τ := by
  obtain ⟨φ, hφ, hφX⟩ := hX.exists_subseq_ae_tendstoUniformly
  obtain ⟨ψ, hψ, hψY⟩ := (hY.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformly
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  filter_upwards [hφX, hψY, ae_all_iff.2 h] with ω hωX hωY hω t
  refine tendsto_nhds_unique ((hωX.tendsto_at t).comp hψ.tendsto_atTop) ?_
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 (hρ t ω)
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
  refine (tendsto_of_tendsto_of_dist h₁ ?_).congr fun n ↦ (hω (φ (ψ n)) t).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hωY ε hε)
  exact ⟨n₀, fun n hn ↦ by simpa [stoppedProcess_apply] using hn₀ n hn _⟩

end TauCeti.SquareIntegrable
