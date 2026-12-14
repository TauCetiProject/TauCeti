/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.StoppingNorm
import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Two-sided stopping for martingales on a cover

Consider a martingale on a cover indexed by a countable discrete linear order with no first
time, such as `ℤ`, on a σ-finite filtration. A two-sided stopping time may equal `−∞`. On this
event the stopped process is constant in time, so any tail-measurable value gives a martingale
on a cover. Indeed the event belongs to every level, and on its complement
`TauCeti.MartingaleOnCover.stoppedProcess` applies after replacing `−∞` by `+∞`. This needs no
global integrability of the levels or of the tail value.

For norm estimates the value at `−∞` must be tied to the original process. Given an a.e.
backward limit on the events where either time equals `−∞`, `TauCeti.MartingaleOnCover.stop_start`
gives strongly adapted martingale versions of the stopped, started and started stopped processes
with simultaneous bounds for all `1 ≤ p ≤ ∞`. The supplied limit need not itself be measurable:
we use the tail-measurable representative from
`MeasureTheory.StronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §3.1, in particular Proposition 3.1.14.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MartingaleOnCover

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [Countable ι] [Nonempty ι] [NoMinOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]
  {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E} {u : Ω → E}
  {τ σ : Ω → WithBot (WithTop ι)}

/-- On a σ-finite discrete filtration with no first time, stopping a martingale on a cover at a
two-sided stopping time preserves the martingale property for any tail-measurable value at `−∞`.
No convergence at `−∞` is required. -/
protected theorem stoppedPath (hf : MartingaleOnCover f ℱ μ) (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : StronglyMeasurable[⨅ i, ℱ i] u) : MartingaleOnCover (stoppedPath τ u f) ℱ μ := by
  let A := {ω | τ ω = ⊥}
  have hA (i : ι) : MeasurableSet[ℱ i] A := hτ.measurableSet_eq_bot (to_countable _) i
  let g := MeasureTheory.stoppedProcess f (fun ω ↦ (τ ω).unbotD ⊤)
  have hg : MartingaleOnCover g ℱ μ :=
    hf.stoppedProcess (hτ.isStoppingTime_unbotD_top (to_countable _))
  have heq (j : ι) : stoppedPath τ u f j = A.indicator u + Aᶜ.indicator (g j) := by
    ext ω
    by_cases h : τ ω = ⊥
    · simp [A, h]
    · simp [A, h, stoppedPath_of_ne_bot h, g]
  -- The constant part is σ-integrable at every level, even if the tail itself is not σ-finite.
  have hm (i : ι) : AEStronglyMeasurable[ℱ i] (A.indicator u) μ :=
    ((hu.mono (iInf_le _ i)).indicator (hA i)).aestronglyMeasurable
  have hi (i : ι) := (hm i).sigmaIntegrable (ℱ.le i)
  have hj {i j : ι} (hij : i ≤ j) := (hg.sigmaIntegrable hij).indicator (ℱ.le i _ (hA i).compl)
  refine ⟨hf.stronglyAdapted.stoppedPath hτ (to_countable _) hu, fun i j hij ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [heq]
    exact (hi i).add (hj hij)
  · rw [heq j, heq i]
    exact ((hi i).isRelativeCondExp_self (hm i)).add
      ((hg.isRelativeCondExp hij).indicator (hA i).compl) (hi i) (hj hij)

/-- If the supplied value is the a.e. backward limit on `{τ = ⊥}`, the stopped path has a
martingale version on a cover, without a measurability assumption on that value. -/
theorem exists_martingaleOnCover_ae_eq_stoppedPath (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    ∃ g : ι → Ω → E, MartingaleOnCover g ℱ μ ∧ ∀ i, g i =ᵐ[μ] stoppedPath τ u f i :=
  ⟨_, hf.stoppedPath hτ hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot,
    fun i ↦ (stoppedPath_ae_eq_stoppedPath_limUnder_atBot hu i).symm⟩

/-- **Stopping and starting on a cover.** For two stopping times in either order, the stopped
process `f^τ`, the started process `f - f^σ` and the started stopped process `f^τ - f^(τ ∧ σ)`
have martingale versions. At each earlier time their `Lᵖ` seminorms are bounded by the terminal
seminorm with factors `1`, `2` and `2`, respectively. The same versions work for all exponents
and horizons, and the backward limit is required only where at least one time equals `−∞`. -/
theorem stop_start (hf : MartingaleOnCover f ℱ μ) (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    ∃ s t h : ι → Ω → E, MartingaleOnCover s ℱ μ ∧ MartingaleOnCover t ℱ μ ∧
      MartingaleOnCover h ℱ μ ∧
      (∀ i, s i =ᵐ[μ] stoppedPath τ u f i ∧ t i =ᵐ[μ] f i - stoppedPath σ u f i ∧
        h i =ᵐ[μ] stoppedPath τ u f i - stoppedPath (fun ω ↦ min (τ ω) (σ ω)) u f i) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ i j : ι, i ≤ j →
        eLpNorm (s i) p μ ≤ eLpNorm (f j) p μ ∧ eLpNorm (t i) p μ ≤ 2 * eLpNorm (f j) p μ ∧
          eLpNorm (h i) p μ ≤ 2 * eLpNorm (f j) p μ := by
  have hτu := hu.mono fun _ h h' ↦ h (.inl h')
  have hσu := hu.mono fun _ h h' ↦ h (.inr h')
  have hmin := hu.mono fun _ h h' ↦ h (min_eq_bot.1 h')
  obtain ⟨s, hs, es⟩ := hf.exists_martingaleOnCover_ae_eq_stoppedPath hτ hτu
  obtain ⟨t, ht, et⟩ := hf.exists_martingaleOnCover_ae_eq_stoppedPath hσ hσu
  obtain ⟨r, hr, er⟩ := hf.exists_martingaleOnCover_ae_eq_stoppedPath (hτ.min hσ) hmin
  have et' (i : ι) := (EventuallyEq.refl (ae μ) (f i)).sub (et i)
  have er' (i : ι) := (es i).sub (er i)
  refine ⟨s, f - t, s - r, hs, hf.sub ht, hs.sub hr,
    fun i ↦ ⟨es i, et' i, er' i⟩, fun p hp i j hij ↦ ?_⟩
  exact ⟨(eLpNorm_congr_ae (es i)).trans_le (hf.eLpNorm_stoppedPath_le hτ hτu hij hp),
    (eLpNorm_congr_ae (et' i)).trans_le (hf.eLpNorm_sub_stoppedPath_le hσ hσu hij hp),
    (eLpNorm_congr_ae (er' i)).trans_le (hf.eLpNorm_stoppedPath_sub_stoppedPath_le hτ (hτ.min hσ)
      (hu.mono fun _ h h' ↦ h (h'.elim .inl min_eq_bot.mp)) hij hp)⟩

end TauCeti.MartingaleOnCover
