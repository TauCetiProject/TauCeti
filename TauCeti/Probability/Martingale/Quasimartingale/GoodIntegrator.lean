/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.GoodIntegrator.Basic
public import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Probability.Martingale.Quasimartingale.MeanVariation
import TauCeti.Probability.Process.GoodIntegrator.Stopping
import TauCeti.Probability.Process.HittingTime.LevelCrossing

/-!
# Good integrators are locally quasimartingales, up to one jump

Let `X` be a strongly adapted càdlàg process with values in a real Hilbert space `H`, for a time
index which is a second countable, conditionally complete linear order with a least element and its
order topology, a right-continuous filtration and a finite measure, and suppose that `X` is a good
integrator for the integrands with values in the dual of `H`, paired by evaluation
(`ContinuousLinearMap.IsGoodIntegrator`). This file shows that, up to an event of small probability,
`X - X ⊥` is on `[⊥, T]` a quasimartingale plus a process with a single jump.

More precisely, there is a stopping time `τ`, with `τ ≤ T` on an event of arbitrarily small measure,
before which the norm of `X - X ⊥` is at most some large level. The process `Y = (X - X ⊥)^{τ-}`,
stopped strictly before `τ`, is bounded, whatever the size of the jump of `X` at `τ`, and it is
still a good integrator. A bounded good integrator is a quasimartingale once stopped at `ρ ∧ T`, for
a stopping time `ρ` such that the event `ρ ≤ T` has arbitrarily small measure: this is Theorem 2.1
of Beiglböck and Siorpaes. This reduces the Bichteler–Dellacherie theorem, that good integrators are
semimartingales, to the fact that càdlàg quasimartingales are semimartingales.

## Main statements

Time is a second countable, conditionally complete linear order with a least element and its order
topology, the filtration is right-continuous and the measure is finite.

* `ContinuousLinearMap.IsGoodIntegrator.exists_isStoppingTime_isQuasimartingale`: a strongly adapted
  good integrator with right-continuous paths, almost surely bounded on `[⊥, T]` by a constant, is
  locally a quasimartingale.
* `IsGoodIntegrator.exists_isStoppingTime_isQuasimartingale_stoppedProcessBefore`: the
  statement for strongly adapted càdlàg good integrators, not necessarily bounded.

For a real process, the integrands with values in the dual of `ℝ` may be replaced by real integrands
paired by multiplication, by `ContinuousLinearMap.isGoodIntegrator_id_iff_mul`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

The reduction to a bounded process, stopped strictly before the first passage above a level, is also
formalized in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Theorem.lean` by Rémy Degenne, inside the proof that good
integrators are semimartingales. The statements and proofs here were written for this file.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace ContinuousLinearMap.IsGoodIntegrator

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ε : ℝ≥0∞}

/-- **Bounded good integrators are locally quasimartingales** (Beiglböck–Siorpaes, Theorem 2.1). Let
time be a second countable, conditionally complete linear order with a least element and its order
topology, and let the measure be finite. Let `Y` be a process with right-continuous paths in a real
Hilbert space, strongly adapted to a right-continuous filtration, almost surely bounded on `[⊥, T]`
by a constant, and a good integrator for the integrands with values in the dual. For every `ε > 0`
there is a stopping time `ρ`, with `ρ ≤ T` on a set of measure at most `ε`, such that `Y` stopped at
`ρ ∧ T` is a quasimartingale. -/
theorem exists_isStoppingTime_isQuasimartingale {Y : ι → Ω → H} {T : ι} {K : ℝ}
    (hY : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) Y 𝓕 P) (hYa : StronglyAdapted 𝓕 Y)
    (hYK : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Y t ω‖ ≤ K) (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) (hε : 0 < ε) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ ε ∧
      IsQuasimartingale 𝓕 (stoppedProcess Y fun ω ↦ min (ρ ω) T) P := by
  obtain ⟨C, hC⟩ := isGoodIntegrator_iff.1 hY T (ε / 5) (ENNReal.div_pos hε.ne' (by finiteness))
  obtain ⟨ρ, hρ, hρT, hρY⟩ := hYa.exists_isStoppingTime_isQuasimartingale hYK hY_rc hC
  exact ⟨ρ, hρ, hρT.trans (ENNReal.mul_div_cancel (by simp) (by finiteness)).le, hρY⟩

/-- **Good integrators are locally quasimartingales, up to one jump.** Let time be a second
countable, conditionally complete linear order with a least element and its order topology, and let
the measure be finite. Let `X` be a càdlàg process with values in a real Hilbert space, strongly
adapted to a right-continuous filtration, and a good integrator for the integrands with values in
the dual. For every time `T` and every `ε > 0` there are stopping times `τ` and `ρ`, each of them at
most `T` on a set of measure at most `ε`, such that the process `(X - X ⊥)^{τ-}`, stopped strictly
before `τ`, is bounded, and is a quasimartingale once stopped at `ρ ∧ T`. -/
theorem exists_isStoppingTime_isQuasimartingale_stoppedProcessBefore {X : ι → Ω → H}
    (hX : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hcad : ∀ ω, IsCadlag (X · ω)) (T : ι) (hε : 0 < ε) :
    ∃ τ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 τ ∧ IsStoppingTime 𝓕 ρ ∧
      P {ω | τ ω ≤ T} ≤ ε ∧ P {ω | ρ ω ≤ T} ≤ ε ∧
      (∃ K, ∀ t ω, ‖stoppedProcessBefore (fun t ω ↦ X t ω - X ⊥ ω) τ t ω‖ ≤ K) ∧
      IsQuasimartingale 𝓕 (stoppedProcess (stoppedProcessBefore (fun t ω ↦ X t ω - X ⊥ ω) τ)
        fun ω ↦ min (ρ ω) T) P := by
  set Z : ι → Ω → H := fun t ω ↦ X t ω - X ⊥ ω
  have hZa : StronglyAdapted 𝓕 Z := fun t ↦ (hXa t).sub ((hXa ⊥).mono (𝓕.mono bot_le))
  have hZcad (ω : Ω) : IsCadlag (Z · ω) := (hcad ω).sub .const
  -- before `τ`, `‖Z‖` is at most `K + 1`, a level reached by time `T` with small probability
  obtain ⟨K, hK₀, hK⟩ := exists_measure_exists_lt_norm_le T
    (fun t _ ↦ ((hZa t).mono (𝓕.le t)).aestronglyMeasurable.eNorm) (ae_of_all P hZcad) hε
  obtain ⟨τ, hτ, hreach, hlt⟩ :=
    hZa.exists_isStoppingTime_norm_le_of_lt (fun ω ↦ (hZcad ω).isRightContinuous) (K + 1)
  have hbdd (t : ι) (ω : Ω) : ‖stoppedProcessBefore Z τ t ω‖ ≤ K + 1 :=
    norm_stoppedProcessBefore_le (hZcad ω).tendsto_nhdsLT (by simpa [Z] using by positivity)
      (hlt ω) t
  have hgood : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) (stoppedProcessBefore Z τ) 𝓕 P :=
    ((isGoodIntegrator_sub_const_iff (X ⊥)).2 hX).stoppedProcessBefore_of_norm_le hZa
      fun _ ↦ ⟨K + 1, ae_of_all _ fun ω s _ ↦ hbdd s ω⟩
  obtain ⟨ρ, hρ, hρT, hρZ⟩ := hgood.exists_isStoppingTime_isQuasimartingale (T := T)
    (hZa.stoppedProcessBefore (fun ω ↦ (hZcad ω).tendsto_nhdsLT) hτ)
    (ae_of_all _ fun ω t _ ↦ hbdd t ω)
    (fun ω ↦ (hZcad ω).stoppedProcessBefore.isRightContinuous) hε
  refine ⟨τ, ρ, hτ, hρ, (measure_mono fun ω hω ↦ ?_).trans hK, hρT, ⟨K + 1, hbdd⟩, hρZ⟩
  obtain ⟨s, hs, hKs⟩ := hreach ω T hω
  exact ⟨s, hs, (lt_add_one K).trans_le hKs⟩

end ContinuousLinearMap.IsGoodIntegrator
