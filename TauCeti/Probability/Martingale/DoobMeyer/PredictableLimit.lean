/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Probability.Process.Predictable.Limit
import TauCeti.Probability.Process.Progressive

/-!
# The Doob–Meyer decomposition from predictable approximations of the compensator

The compensator in the Doob–Meyer decomposition of a submartingale `S` is obtained as a limit of
integrable step processes `B n`, built from convex combinations of the compensators of
discretizations of `S`, and it has the form `S - M` for a right-continuous martingale `M`. The `B n`
are predictable, and converge to `S - M` at each time of a dense set that contains every time
isolated on the right (a *right-dense* set below). By
`Dense.exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue`, `S - M` has a
predictable version with nondecreasing càdlàg paths as soon as `E[B n_τ] → E[(S - M)_τ]` for every
bounded stopping time `τ`. This file derives the decomposition of `S`.

## Main results

* `MeasureTheory.StronglyAdapted.exists_doob_meyer_of_tendsto_integral_stoppedValue`: the Doob–Meyer
  decomposition of a process whose compensator is approximated by predictable nondecreasing
  processes.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.

## Provenance

The strategy is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declaration `ProbabilityTheory.ClassD.doob_meyer`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- **Doob–Meyer decomposition from predictable approximations of the compensator.** Under the
usual conditions, let `S` be an adapted integrable process with càdlàg paths and `M` a martingale
with right-continuous paths, with `S ⊥ = M ⊥` almost surely. Suppose that strongly predictable
processes `B n` with almost surely nondecreasing paths, integrable at every deterministic time,
converge almost surely to `S - M` at each time of a right-dense set, and that
`E[B n_τ] → E[(S - M)_τ]` for all bounded stopping times `τ`.
Then `S` is the sum of a martingale with càdlàg paths and a strongly predictable process starting at
`0` with nondecreasing càdlàg paths. -/
theorem MeasureTheory.StronglyAdapted.exists_doob_meyer_of_tendsto_integral_stoppedValue
    {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {ℱ : Filtration ι mΩ}
    {B : ℕ → ι → Ω → ℝ} {D : Set ι} [ℱ.IsRightContinuous] [ℱ.IsComplete P] {S M : ι → Ω → ℝ}
    (hS : StronglyAdapted ℱ S) (hSint : ∀ t, Integrable (S t) P) (hSc : ∀ ω, IsCadlag (S · ω))
    (hM : Martingale M ℱ P) (hMc : ∀ ω, IsRightContinuous (M · ω)) (hSM : S ⊥ =ᵐ[P] M ⊥)
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyPredictable ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hBA : ∀ d ∈ D, ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (S d ω - M d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop
        (𝓝 (∫ ω, stoppedValue (S - M) τ ω ∂P))) :
    ∃ M' A' : ι → Ω → ℝ, S = M' + A' ∧ Martingale M' ℱ P ∧ (∀ ω, IsCadlag (M' · ω)) ∧
      IsStronglyPredictable ℱ A' ∧ (∀ ω, IsCadlag (A' · ω)) ∧ (∀ ω, Monotone (A' · ω)) ∧
      A' ⊥ = 0 := by
  have hrc (ω : Ω) : IsRightContinuous ((S - M) · ω) :=
    (hSc ω).isRightContinuous.sub (hMc ω)
  obtain ⟨A', hpred, hmono, hcad, hbot, hind⟩ :=
    hD.exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue hDi hB hBint hBmono
      ((hS.sub hM.stronglyAdapted).isStronglyProgressive_of_isRightContinuous hrc)
      (fun t ↦ (hSint t).sub (hM.integrable t)) (.of_forall hrc)
      (hSM.mono fun ω hω ↦ sub_eq_zero.2 hω) hBA hlim
  refine ⟨S - A', A', (sub_add_cancel S A').symm,
    hM.congr (hS.sub hpred.stronglyAdapted) fun t ↦ ?_, fun ω ↦ (hSc ω).sub (hcad ω), hpred, hcad,
    hmono, hbot⟩
  filter_upwards [hind] with ω hω
  simp [← hω t]
