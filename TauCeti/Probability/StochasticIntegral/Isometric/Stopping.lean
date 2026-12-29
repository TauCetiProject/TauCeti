/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.StochasticInterval
public import TauCeti.Probability.StochasticIntegral.Isometric.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Probability.Martingale.SquareIntegrable.Stopping
import TauCeti.Probability.Process.SimpleProcess.Stopping
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Order.OrderClosed

/-!
# Stopping the isometric stochastic integral

Let `N = ∫ B(V, dM)` be the isometric stochastic integral of `V ∈ L²(ν)` against a square-integrable
martingale `M`, where `ν` is a finite measure which dominates the squared increments of `M` on the
predictable rectangles: `E[1_A ‖M v - M u‖²] ≤ ν((u, v] × A)` for `u ≤ v` and `A ∈ 𝓕 u`. Let `τ` be
a stopping time. This file proves that stopping `N` at `τ` amounts to stopping the integrand:
`N^τ = ∫ B(1_{⟦⊥, τ⟧} V, dM)`.

The equality holds up to indistinguishability. In particular `N^τ` is again a square-integrable
martingale, up to indistinguishability, and its distance to `N` in `ℳ²(G)` is at most
`‖B‖ ‖1_{⟧τ, ∞⟦} V‖_{L²(ν)}`.

The stopping time may take the value `⊤`, and the filtration is not assumed to be right-continuous.
The equality is an explicit computation for a simple process `V` and a stopping time with finitely
many values
(`MeasureTheory.IsStoppingTime.exists_simpleProcess_integral_eq_stoppedProcess`). It passes to the
limit simultaneously in `V` and in `τ`
(`Filter.Tendsto.indist_stoppedProcess_of_tendsto`): along a subsequence, the paths of a
convergent sequence of `ℳ²(G)` converge almost surely, uniformly in time; the paths are
right-continuous; and `τ` is the decreasing limit of stopping times `ρ n` with finitely many values,
so that, for each time `t`, `t ∧ ρ n` tends to `t ∧ τ` from above.

## Main statements

* `TauCeti.stoppedProcess_stochasticIntegralL2_indist_indicatorCLM`: stopping the integral is
  multiplying the integrand by the indicator of `⟦⊥, τ⟧`.
* `TauCeti.isAESquareIntegrable_stoppedProcess_stochasticIntegralL2`: the stopped integral has a
  class in `ℳ²(G)`.
* `TauCeti.stochasticIntegralL2_indicatorCLM`: in `ℳ²(G)`, the integral of `1_{⟦⊥, τ⟧} V` is the
  class of the stopped integral of `V`.
* `TauCeti.norm_stochasticIntegralL2_sub_stoppedProcess_le`: the distance in `ℳ²(G)` between the
  integral and the stopped integral.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§20–22.

## Provenance

The main statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/IntegralStopping.lean` by Rémy Degenne. There `ν` is the Doléans
measure of the predictable quadratic variation of `M`. No code was copied; the proofs were written
for this file from the mathematics.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsComplete P] {M : ι → Ω → F} {B : E →L[ℝ] F →L[ℝ] G}
  (hM : IsSquareIntegrable M 𝓕 P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))

include hν

/-- **Stopping the integral is stopping the integrand**: `(∫ B(V, dM))^τ` is indistinguishable from
`∫ B(1_{⟦⊥, τ⟧} V, dM)`. -/
theorem stoppedProcess_stochasticIntegralL2_indist_indicatorCLM (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν) :
    stoppedProcess (stochasticIntegralL2 B hM ν V) τ ≡ᵐ[P]
      stochasticIntegralL2 B hM ν
        (L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V) := by
  obtain ⟨ρ, hρ, hfin, -, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  have hρτ (t : ι) (ω : Ω) : Tendsto (fun n ↦ min (t : WithTop ι) (ρ n ω)) atTop
      (𝓝[≥] min (t : WithTop ι) (τ ω)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.min (hlim ω), .of_forall fun n ↦ min_le_min_left _ (hle n ω)⟩
  obtain ⟨x, hx, hxV⟩ := mem_closure_iff_seq_limit.1
    (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕) (ν := ν) V)
  choose U hU using hx
  obtain rfl : (fun n ↦ SimpleProcess.toL2Predictable E 𝓕 ν (U n)) = x := funext hU
  choose W hW hW_int using fun n ↦
    (hρ n).exists_simpleProcess_integral_eq_stoppedProcess (hfin n) B M (U n)
  have h_lim : Tendsto (fun n ↦ L2Predictable.indicatorCLM (hρ n).measurableSet_predictable_ge
      (SimpleProcess.toL2Predictable E 𝓕 ν (U n))) atTop
      (𝓝 (L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V)) :=
    ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (.of_forall fun n ↦ by
        let := 𝓕.predictable
        exact Lp.norm_indicatorMultiplication_le _)
      (L2Predictable.tendsto_indicatorCLM (fun n ↦ (hρ n).measurableSet_predictable_ge)
        hτ.measurableSet_predictable_ge
        (.of_forall fun q ↦ (hρτ q.1 q.2).eventually_le_iff_le_of_min) V) hxV
  have hI := (stochasticIntegralL2 (E := E) B hM ν).continuous
  refine (((hI.tendsto _).comp h_lim).indist_stoppedProcess_of_tendsto
    ((hI.tendsto _).comp hxV) (.of_forall fun ω t ↦ hρτ t ω) fun n ↦ ?_).symm
  have h_class : L2Predictable.indicatorCLM (hρ n).measurableSet_predictable_ge
      (SimpleProcess.toL2Predictable E 𝓕 ν (U n)) = SimpleProcess.toL2Predictable E 𝓕 ν (W n) := by
    rw [SimpleProcess.toL2Predictable_apply, SimpleProcess.toL2Predictable_apply]
    exact L2Predictable.indicatorCLM_toL2Predictable _ _ _ _ _ (.of_eq (hW n))
  simp only [comp_apply, h_class, stochasticIntegralL2_toL2Predictable hM hν]
  refine (SimpleProcess.coeFn_integralL2ₗ hM (W n)).trans ?_
  rw [hW_int n]
  exact (SimpleProcess.coeFn_integralL2ₗ hM (U n)).symm.stoppedProcess (ρ n)

/-- The stopped isometric stochastic integral is, up to indistinguishability, a square-integrable
martingale. -/
theorem isAESquareIntegrable_stoppedProcess_stochasticIntegralL2 (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν) :
    IsAESquareIntegrable (stoppedProcess (stochasticIntegralL2 B hM ν V) τ) 𝓕 P :=
  (SquareIntegrable.isSquareIntegrable _).isAESquareIntegrable.congr
    (stoppedProcess_stochasticIntegralL2_indist_indicatorCLM hM hν hτ V).symm

/-- **Stopping the integral is stopping the integrand**, as an equality in `ℳ²(G)`: the integral of
`1_{⟦⊥, τ⟧} V` is the class of the stopped integral of `V`. -/
theorem stochasticIntegralL2_indicatorCLM (hτ : IsStoppingTime 𝓕 τ) (V : L2Predictable E 𝓕 ν) :
    stochasticIntegralL2 B hM ν (L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V) =
      .mk (stoppedProcess (stochasticIntegralL2 B hM ν V) τ)
        (isAESquareIntegrable_stoppedProcess_stochasticIntegralL2 hM hν hτ V) :=
  SquareIntegrable.ext <|
    (stoppedProcess_stochasticIntegralL2_indist_indicatorCLM hM hν hτ V).symm.trans
      (SquareIntegrable.coeFn_mk _ _).symm

/-- **The distance between the integral and the stopped integral**: in `ℳ²(G)`, it is at most
`‖B‖ ‖1_{⟧τ, ∞⟦} V‖`, where the norm of the integrand is that of `L²(ν)`. -/
theorem norm_stochasticIntegralL2_sub_stoppedProcess_le (hτ : IsStoppingTime 𝓕 τ)
    (V : L2Predictable E 𝓕 ν) :
    ‖stochasticIntegralL2 B hM ν V - .mk (stoppedProcess (stochasticIntegralL2 B hM ν V) τ)
        (isAESquareIntegrable_stoppedProcess_stochasticIntegralL2 hM hν hτ V)‖ ≤
      ‖B‖ * ‖L2Predictable.indicatorCLM hτ.measurableSet_predictable_lt V‖ := by
  have h_add : L2Predictable.indicatorCLM hτ.measurableSet_predictable_lt V +
      L2Predictable.indicatorCLM hτ.measurableSet_predictable_ge V = V := by
    simpa only [compl_ofPred, not_lt] using
      L2Predictable.indicatorCLM_add_compl hτ.measurableSet_predictable_lt V
  rw [← stochasticIntegralL2_indicatorCLM hM hν hτ V, ← map_sub, sub_eq_of_eq_add h_add.symm]
  exact (stochasticIntegralL2 B hM ν).le_of_opNorm_le (norm_stochasticIntegralL2_le hM hν) _

end TauCeti
