/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Predictability of limits of predictable nondecreasing processes

A set of times is called *right-dense* below if it is dense and contains every time isolated on the
right, that is, every `t` with `𝓝[>] t = ⊥`; a last element is such a time.

Let `B n` be predictable processes with nondecreasing paths that converge almost surely, at each
time of a right-dense set, to a progressive process `A` with right-continuous paths, all of them
integrable at every deterministic time. Off this set the values `B n t` need not converge to `A t`:
they are only asymptotically trapped between `A s`, for every `s < t`, and `A t`. So convergence on
a right-dense set alone does not make `A` predictable. This file proves that `A` is
indistinguishable from the predictable process `limsup B n` as soon as `E[B n_τ] → E[A_τ]` for every
bounded stopping time `τ`, under the usual conditions
(`Dense.indist_limsup_of_tendsto_integral_stoppedValue`).

The time index is a conditionally complete linear order with a bottom element and a second countable
order topology, with its Borel σ-algebra. Such an order topology is Polish, so the σ-algebra is
standard Borel, as the début theorem requires.

## Main results

* `Dense.limsup_stoppedValue_ae_eq_of_tendsto_integral`: `limsup B n_τ = A_τ` almost surely for a
  stopping time `τ` almost surely between deterministic times `r` and `d` at which the processes are
  integrable, with `d` in the right-dense set, under convergence of expectations at `τ` and at `d`.
* `Dense.indist_limsup_of_tendsto_integral_stoppedValue`: `A` is indistinguishable from
  `limsup B n`.
* `Dense.exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue`: `A` is
  indistinguishable from a predictable process whose paths are all nondecreasing and càdlàg.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.

## Provenance

The strategy is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declarations `IsStronglyPredictable.limsup`,
`limsup_stoppedValue_predictableConvexStep_ae_eq_stoppedValue_predictablePartLim`,
`limsup_predictableConvexStep_eq_predictablePartLim` and `ProbabilityTheory.ClassD.doob_meyer`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

namespace Dense

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Stopping

variable [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {ℱ : Filtration ι mΩ}
  {B : ℕ → ι → Ω → ℝ} {A : ι → Ω → ℝ} {D : Set ι}

/-- Let `B n` be progressive processes with almost surely nondecreasing paths, converging almost
surely at each time of a right-dense set `D` to a progressive process `A` with almost surely
right-continuous paths. Let `τ` be a stopping time which is almost surely between a time `r` and a
time `d ∈ D`, and let `A` and the `B n` be integrable at `r` and at `d`. If `E[B n_τ] → E[A_τ]` and
`E[B n_d] → E[A_d]`, then `limsup B n_τ = A_τ` almost surely. -/
theorem limsup_stoppedValue_ae_eq_of_tendsto_integral
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyProgressive ℱ (B n)) (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hBA : ∀ d ∈ D, ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {r d : ι} (hd : d ∈ D)
    (hrτ : ∀ᵐ ω ∂P, r ≤ τ ω) (hτd : ∀ᵐ ω ∂P, τ ω ≤ d)
    (hBr : ∀ n, Integrable (B n r) P) (hBd : ∀ n, Integrable (B n d) P)
    (hAr : Integrable (A r) P) (hAd : Integrable (A d) P)
    (hlimτ : Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue A τ ω ∂P)))
    (hlimd : Tendsto (fun n ↦ ∫ ω, B n d ω ∂P) atTop (𝓝 (∫ ω, A d ω ∂P))) :
    (fun ω ↦ limsup (fun n ↦ stoppedValue (B n) τ ω) atTop) =ᵐ[P] stoppedValue A τ := by
  -- Almost surely, convergence holds simultaneously on a right-dense subset of `D`.
  obtain ⟨E, -, hE, hEi, hBE⟩ := hD.exists_dense_subset_ae_forall_mem hDi hBA
  have hAmono : ∀ᵐ ω ∂P, Monotone (A · ω) :=
    hD.ae_monotone_of_tendsto_of_isRightContinuous hDi
      ((ae_all_iff.2 hBmono).mono fun ω h ↦ .of_forall fun n ↦ (h n).monotoneOn D) hArc hBA
  -- Compare with the values at the time `d`.
  refine ae_limsup_eq_of_tendsto_integral (v := fun n ↦ B n d) (g := A d)
    (.of_forall fun n ↦
      (hB n).integrable_stoppedValue_of_ae_monotone (hBmono n) hτ hrτ hτd (hBr n) (hBd n))
    (.of_forall hBd) (hA.integrable_stoppedValue_of_ae_monotone hAmono hτ hrτ hτd hAr hAd) hAd
    (.of_forall fun n ↦ ?_) (hBA d hd) ?_ hlimτ hlimd
  · filter_upwards [hBmono n, hτd] with ω hω h using hω (WithTop.untopA_le h)
  · filter_upwards [ae_all_iff.2 hBmono, hArc, hBE] with ω h1 h2 h3 c hc
    exact hE.eventually_lt_of_tendsto_of_monotone (hEi _) (.of_forall h1) (h2 _) h3 hc

end Stopping

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ℱ : Filtration ι mΩ} {B : ℕ → ι → Ω → ℝ} {A : ι → Ω → ℝ} {D : Set ι}

/-- **Identification of a limit of monotone processes.** For a right-continuous
filtration with complete trims, let `B n` be progressive processes with almost surely nondecreasing
paths, converging almost surely at each time of a right-dense set to a progressive process `A` with
almost surely right-continuous paths. Suppose that `A` and the `B n` are integrable at every
deterministic time. If `E[B n_τ] → E[A_τ]` for all bounded stopping times `τ`,
then `A` is indistinguishable from the pointwise upper limit of `B n`. -/
theorem indist_limsup_of_tendsto_integral_stoppedValue [SFinite P] [ℱ.IsRightContinuous]
    [∀ t, (P.trim (ℱ.le t)).IsComplete] (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyProgressive ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hAint : ∀ t, Integrable (A t) P)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hBA : ∀ d ∈ D, ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop (𝓝 (∫ ω, stoppedValue A τ ω ∂P))) :
    (fun t ω ↦ limsup (fun n ↦ B n t ω) atTop) ≡ᵐ[P] A := by
  have := polishSpace_of_compactIccSpace ι
  refine IsStronglyProgressive.indist_of_stoppedValue_ae_eq_of_mem_Icc (.limsup hB) hA ?_
    fun T τ hτ hτT ↦ ?_
  · obtain ⟨E, -, hE, hEi, hBE⟩ := hD.exists_dense_subset_ae_forall_mem hDi hBA
    filter_upwards [ae_all_iff.2 hBmono, hArc, hBE] with ω h1 h2 h3 s t hst
    exact hE.limsup_mem_Icc_of_tendsto_of_monotone (hEi s) (hEi t) (.of_forall h1) (h2 s) (h2 t) h3
      hst
  · obtain ⟨d, hdD, hTd⟩ := closure_nonempty_iff.1 ⟨T, hD.mem_closure_inter_Ici_iff.2 (hDi T)⟩
    exact hD.limsup_stoppedValue_ae_eq_of_tendsto_integral hDi hB hBmono hA hArc hBA hτ hdD
      (.of_forall fun _ ↦ bot_le) (.of_forall fun ω ↦ (hτT ω).trans (WithTop.coe_le_coe.2 hTd))
      (hBint · ⊥) (hBint · d) (hAint ⊥) (hAint d)
      (hlim T τ hτ hτT)
      (by simpa only [stoppedValue_const] using hlim d _ (isStoppingTime_const ℱ d) fun _ ↦ le_rfl)

/-- **A limit of predictable nondecreasing processes admits an indistinguishable predictable
version.** Under the usual conditions, let `B n` be strongly predictable processes with almost
surely nondecreasing paths, converging almost surely at each time of a right-dense set to a
progressive process `A` with almost surely right-continuous paths and `A ⊥ = 0` almost surely.
Suppose that `A` and the `B n` are integrable at every deterministic time. If
`E[B n_τ] → E[A_τ]` for all bounded stopping times `τ`, then `A` is indistinguishable from a
strongly predictable process starting at `0`, all of whose paths are nondecreasing and càdlàg. -/
theorem exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyPredictable ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hAint : ∀ t, Integrable (A t) P)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA0 : A ⊥ =ᵐ[P] 0)
    (hBA : ∀ d ∈ D, ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop (𝓝 (∫ ω, stoppedValue A τ ω ∂P))) :
    ∃ A' : ι → Ω → ℝ, IsStronglyPredictable ℱ A' ∧ (∀ ω, Monotone (A' · ω)) ∧
      (∀ ω, IsCadlag (A' · ω)) ∧ A' ⊥ = 0 ∧ A ≡ᵐ[P] A' := by
  set L : ι → Ω → ℝ := fun t ω ↦ limsup (fun n ↦ B n t ω) atTop
  have hLA : L ≡ᵐ[P] A := hD.indist_limsup_of_tendsto_integral_stoppedValue hDi
    (fun n ↦ (hB n).isStronglyProgressive) hBint hBmono hA hAint hArc hBA hlim
  -- Almost every path of the upper limit is regular; replace the other ones by `0`.
  have hreg : ∀ᵐ ω ∂P, Monotone (L · ω) ∧ IsRightContinuous (L · ω) ∧ L ⊥ ω = 0 := by
    filter_upwards [hLA, hD.ae_monotone_of_tendsto_of_isRightContinuous hDi
      ((ae_all_iff.2 hBmono).mono fun ω h ↦ .of_forall fun n ↦ (h n).monotoneOn D) hArc hBA,
      hArc, hA0] with ω h1 h2 h3 h4
    exact ⟨(funext h1 : (L · ω) = (A · ω)) ▸ h2, (funext h1 : (L · ω) = (A · ω)) ▸ h3,
      (h1 ⊥).trans h4⟩
  obtain ⟨A', hpred, hp, hind⟩ := (IsStronglyPredictable.limsup hB).exists_indist_forall_of_ae
    (p := fun f ↦ Monotone f ∧ IsRightContinuous f ∧ f ⊥ = 0)
    ⟨fun _ ↦ 0, isStronglyPredictable_const ℱ 0, monotone_const, .const, rfl⟩ hreg
  exact ⟨A', hpred, fun ω ↦ (hp ω).1, fun ω ↦ (hp ω).1.isCadlag (hp ω).2.1,
    funext fun ω ↦ (hp ω).2.2, hLA.symm.trans hind⟩

end Dense
