/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.TwoSidedStopping
public import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Martingales stopped at times that may equal `−∞`

Let `f` be a Banach-valued martingale indexed by `ℤ` on a σ-finite filtration, and let `τ` be a
two-sided stopping time, which may take the value `−∞` (`TauCeti.IsTwoSidedStoppingTime`).
Stopping at `τ` needs a value on `{τ = ⊥}`; we use a supplied `u` to which `f j` converges as
`j → −∞`, almost everywhere on `{τ = ⊥}`, and stop as in `TauCeti.stoppedPath`. Under this
condition the stopped, started and started stopped paths obey the `Lᵖ` bounds of
`TauCeti.MartingaleOnCover.eLpNorm_stoppedPath_le` and its corollaries in
`TauCeti.Probability.Martingale.StoppingNorm`, and this file shows that the stopped path is a
martingale when `u` is tail-measurable, and that in general these paths have martingale versions.

* `MeasureTheory.Martingale.stoppedPath`: if `u` is moreover measurable for the tail σ-algebra,
  the stopped path is again a martingale.
* `MeasureTheory.Martingale.exists_martingale_ae_eq_stoppedPath`,
  `MeasureTheory.Martingale.exists_martingale_ae_eq_sub_stoppedPath` and
  `MeasureTheory.Martingale.exists_martingale_ae_eq_stoppedPath_sub_stoppedPath_stoppedPath`:
  when `u` need not be measurable, but is still the a.e. limit of the martingale at `−∞` on the
  events where the relevant stopping times equal `⊥`, the stopped, started and started stopped
  paths have martingale versions. They replace `u` by the tail-measurable backward limit
  `limUnder atBot (f · ω)` (`MeasureTheory.Martingale.stoppedPath_limUnder_atBot`).

`TauCeti.MartingaleOnCover.stoppedPath` gives the relative martingale property. The `L¹` bound
makes every stopped level integrable, so `TauCeti.martingaleOnCover_iff` applies.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §3.1, pp. 170–173, in particular Proposition 3.1.14.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → E} {u : Ω → E}
  {τ σ : Ω → WithBot (WithTop ℤ)}

/-- An integer-indexed martingale stopped at a two-sided stopping time is a martingale, provided
the value used on `{τ = ⊥}` is measurable for the tail σ-algebra and is the a.e. limit of the
martingale at `−∞` there. The measure may be infinite. -/
protected theorem Martingale.stoppedPath (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hum : StronglyMeasurable[⨅ i, ℱ i] u)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    Martingale (stoppedPath τ u f) ℱ μ := by
  have hint (k : ℤ) : Integrable (stoppedPath τ u f k) μ :=
    memLp_one_iff_integrable.1 (hf.martingaleOnCover.memLp_stoppedPath hτ hu le_rfl le_rfl
      (memLp_one_iff_integrable.2 (hf.integrable k)))
  exact (martingaleOnCover_iff hint).1 (hf.martingaleOnCover.stoppedPath hτ hum)

/-- An integer-indexed martingale stopped at a two-sided stopping time, using its backward limit
`limUnder atBot (f · ω)` as the value on `{τ = ⊥}`, is a martingale, provided that limit exists
almost everywhere on `{τ = ⊥}`. The backward limit is measurable for the tail σ-algebra. -/
theorem Martingale.stoppedPath_limUnder_atBot (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    Martingale (stoppedPath τ (fun ω ↦ limUnder atBot (f · ω)) f) ℱ μ :=
  hf.stoppedPath hτ hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot
    (hu.mono fun _ h h' ↦ (h h').limUnder_eq.symm ▸ h h')

/-- An integer-indexed martingale stopped at a two-sided stopping time has a martingale version,
provided the value used on `{τ = ⊥}` is the a.e. limit of the martingale at `−∞` there; no
measurability of that value is needed. The measure may be infinite. -/
theorem Martingale.exists_martingale_ae_eq_stoppedPath (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    ∃ g : ℤ → Ω → E, Martingale g ℱ μ ∧ ∀ k, g k =ᵐ[μ] stoppedPath τ u f k :=
  ⟨_, hf.stoppedPath_limUnder_atBot hτ hu,
    fun k ↦ (stoppedPath_ae_eq_stoppedPath_limUnder_atBot hu k).symm⟩

/-- An integer-indexed martingale started at a two-sided stopping time, `f - f^σ`, has a
martingale version, provided the value used on `{σ = ⊥}` is the a.e. limit of the martingale at
`−∞` there. The measure may be infinite. -/
theorem Martingale.exists_martingale_ae_eq_sub_stoppedPath (hf : Martingale f ℱ μ)
    (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    ∃ g : ℤ → Ω → E, Martingale g ℱ μ ∧ ∀ k, g k =ᵐ[μ] f k - stoppedPath σ u f k :=
  ⟨_, hf.sub (hf.stoppedPath_limUnder_atBot hσ hu), fun k ↦
    (stoppedPath_ae_eq_stoppedPath_limUnder_atBot hu k).mono fun _ h ↦ by simp [h]⟩

/-- A stopped path of an integer-indexed martingale started at a second two-sided stopping time,
`f^τ - (f^τ)^σ`, has a martingale version, provided the value used on `{τ = ⊥} ∪ {σ = ⊥}` is the
a.e. limit of the martingale at `−∞` there. The measure may be infinite. -/
theorem Martingale.exists_martingale_ae_eq_stoppedPath_sub_stoppedPath_stoppedPath
    (hf : Martingale f ℱ μ) (hτ : IsTwoSidedStoppingTime ℱ τ) (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    ∃ g : ℤ → Ω → E, Martingale g ℱ μ ∧
      ∀ k, g k =ᵐ[μ] stoppedPath τ u f k - stoppedPath σ u (stoppedPath τ u f) k := by
  have hτu := hu.mono fun _ h h' ↦ h (.inl h')
  have hστu : ∀ᵐ ω ∂μ, min (σ ω) (τ ω) = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)) :=
    hu.mono fun _ h h' ↦ h ((min_eq_bot.1 h').elim .inr .inl)
  refine ⟨_, (hf.stoppedPath_limUnder_atBot hτ hτu).sub
    (hf.stoppedPath_limUnder_atBot (hσ.min hτ) hστu), fun k ↦ ?_⟩
  rw [stoppedPath_stoppedPath]
  filter_upwards [stoppedPath_ae_eq_stoppedPath_limUnder_atBot hτu k,
    stoppedPath_ae_eq_stoppedPath_limUnder_atBot hστu k] with ω h₁ h₂
  simp [h₁, h₂]

end MeasureTheory
