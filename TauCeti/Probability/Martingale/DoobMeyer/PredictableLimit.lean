/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Predictability of limits of predictable nondecreasing processes

Let `B n` be predictable processes with nondecreasing paths that converge almost surely, on a dense
set of times, to a process `A` with right-continuous paths. Off this dense set the values `B n t`
need not converge to `A t`: they are only asymptotically trapped between the left limits of `A` and
`A t`. So convergence on a dense set alone does not make `A` predictable. This file proves that `A`
is indistinguishable from the predictable process `limsup B n` as soon as `E[B n_τ] → E[A_τ]` for
every bounded stopping time `τ`, under the usual conditions
(`TauCeti.indist_limsup_of_tendsto_integral_stoppedValue`).

This is how the compensator in the Doob–Meyer decomposition is shown to be predictable. There the
`B n` are step processes built from convex combinations of the compensators of discretizations of a
submartingale `S`, and `A = S - M` for a càdlàg martingale `M`. The last theorem of the file,
`TauCeti.exists_doob_meyer_of_tendsto_integral_stoppedValue`, derives the decomposition of `S` from
such approximations.

The time index is a conditionally complete linear order with a bottom element whose order topology
is Polish. A set of times is called *right-dense* below if it is dense and contains every time
isolated on the right, that is, every `t` with `𝓝[>] t = ⊥`; a last element is such a time.

## Main results

* `MeasureTheory.IsStronglyProgressive.integrable_stoppedValue_of_ae_monotone`: an integrable
  process with nondecreasing paths is integrable at bounded stopping times.
* `TauCeti.limsup_stoppedValue_ae_eq_of_tendsto_integral`: under convergence of expectations at
  bounded stopping times, `limsup B n_τ = A_τ` almost surely for each bounded stopping time `τ`.
* `TauCeti.indist_of_stoppedValue_ae_eq_of_mem_Icc`: two progressive processes with
  `A s ≤ L t ≤ A t` for `s < t` which agree at bounded stopping times are indistinguishable.
* `TauCeti.indist_limsup_of_tendsto_integral_stoppedValue`: `A` is indistinguishable from
  `limsup B n`.
* `TauCeti.exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue`: `A` is
  indistinguishable from a predictable process whose paths are all nondecreasing and càdlàg.
* `TauCeti.exists_doob_meyer_of_tendsto_integral_stoppedValue`: the Doob–Meyer decomposition of a
  process whose compensator is approximated by predictable nondecreasing processes.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.

## Provenance

The strategy, and the definition of the regular version through the event where the upper limit is
regular, are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declarations `IsStronglyPredictable.limsup`,
`limsup_stoppedValue_predictableConvexStep_ae_eq_stoppedValue_predictablePartLim`,
`limsup_predictableConvexStep_eq_predictablePartLim` and `ProbabilityTheory.ClassD.doob_meyer`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory
open scoped Topology

namespace TauCeti

section Paths

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {b : ℕ → ι → ℝ} {f : ι → ℝ} {D : Set ι}

/-- Monotone functions converging on a right-dense set to a right-continuous function are
eventually below every number above the limit function, at every point. -/
private theorem eventually_lt_of_tendsto_on_dense (hD : Dense D)
    (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) (hb : ∀ n, Monotone (b n)) (hf : IsRightContinuous f)
    (hbf : ∀ d ∈ D, Tendsto (fun n ↦ b n d) atTop (𝓝 (f d))) (t : ι) {c : ℝ} (hc : f t < c) :
    ∀ᶠ n in atTop, b n t < c := by
  obtain ⟨d, hdD, hdc, htd⟩ := ((hD.frequently_mem_nhdsGE (hDi t)).and_eventually
    (((continuousWithinAt_Ioi_iff_Ici.1 (hf t)).eventually_lt_const hc).and
      self_mem_nhdsWithin)).exists
  exact ((hbf d hdD).eventually_lt_const hdc).mono fun n hn ↦ (hb n htd).trans_lt hn

/-- Monotone functions converging on a right-dense set to a right-continuous function are, at a
point `t`, eventually above every number below the value of the limit function at some `s < t`. -/
private theorem eventually_gt_of_tendsto_on_dense (hD : Dense D)
    (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) (hb : ∀ n, Monotone (b n)) (hf : IsRightContinuous f)
    (hbf : ∀ d ∈ D, Tendsto (fun n ↦ b n d) atTop (𝓝 (f d))) {s t : ι} (hst : s < t) {c : ℝ}
    (hc : c < f s) : ∀ᶠ n in atTop, c < b n t := by
  obtain ⟨d, hdD, hdc, hdt⟩ := ((hD.frequently_mem_nhdsGE (hDi s)).and_eventually
    (((continuousWithinAt_Ioi_iff_Ici.1 (hf s)).eventually_const_lt hc).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)))).exists
  exact ((hbf d hdD).eventually_const_lt hdc).mono fun n hn ↦ hn.trans_le (hb n (le_of_lt hdt))

/-- The upper limit of monotone functions converging on a right-dense set to a right-continuous
function `f` lies at `t` between `f s` and `f t`, for every `s < t`. -/
private theorem limsup_mem_Icc_of_tendsto_on_dense (hD : Dense D)
    (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) (hb : ∀ n, Monotone (b n)) (hf : IsRightContinuous f)
    (hbf : ∀ d ∈ D, Tendsto (fun n ↦ b n d) atTop (𝓝 (f d))) {s t : ι} (hst : s < t) :
    limsup (fun n ↦ b n t) atTop ∈ Icc (f s) (f t) := by
  have hle (c : ℝ) (hc : f t < c) := eventually_lt_of_tendsto_on_dense hD hDi hb hf hbf t hc
  have hge (c : ℝ) (hc : c < f s) := eventually_gt_of_tendsto_on_dense hD hDi hb hf hbf hst hc
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun n ↦ b n t :=
    ⟨f t + 1, (hle _ (lt_add_one _)).mono fun _ ↦ le_of_lt⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop fun n ↦ b n t :=
    .of_frequently_ge ((hge _ (sub_one_lt _)).mono fun _ ↦ le_of_lt).frequently
  exact ⟨le_of_forall_lt_imp_le_of_dense fun c hc ↦
      le_limsup_of_frequently_le ((hge c hc).mono fun _ ↦ le_of_lt).frequently hbdd,
    le_of_forall_gt_imp_ge_of_dense fun c hc ↦
      limsup_le_of_le hcob ((hle c hc).mono fun _ ↦ le_of_lt)⟩

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- If `f s ≤ l t` whenever `s < t`, then between two points where `f` exceeds `l` by more than
`ε > 0`, the function `f` increases by more than `ε`. So if `f` is bounded below, the set of these
points has a least element as soon as it is nonempty. -/
private theorem exists_isLeast_of_add_lt {l : ι → ℝ} (hf : BddBelow (range f))
    (h : ∀ s t, s < t → f s ≤ l t) {ε : ℝ} (hε : 0 < ε) (hne : {t | l t + ε < f t}.Nonempty) :
    ∃ a, IsLeast {t | l t + ε < f t} a := by
  obtain ⟨c, hc⟩ := hf
  have hc (t : ι) : c ≤ f t := hc (mem_range_self t)
  obtain ⟨a, ha, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (· ∈ {t | l t + ε < f t}) (fun t ↦ ⌊(f t - c) / ε⌋₊) hne
  refine ⟨a, ha, fun s hs ↦ le_of_not_gt fun hsa ↦ ?_⟩
  have hsa' : f s + ε < f a := (add_le_add_left (h s a hsa) ε).trans_lt ha
  have hfloor : ⌊(f s - c) / ε⌋₊ + 1 ≤ ⌊(f a - c) / ε⌋₊ := by
    rw [← Nat.floor_add_one (div_nonneg (sub_nonneg.2 (hc s)) hε.le)]
    refine Nat.floor_le_floor ?_
    rw [div_add_one hε.ne']
    gcongr
    linarith
  have := hmin hs (by lia)
  lia

end Paths

section Process

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Stopping

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {ℱ : Filtration ι mΩ}
  {B : ℕ → ι → Ω → ℝ} {A : ι → Ω → ℝ} {D : Set ι}

/-- A progressive process with almost surely nondecreasing paths and integrable values is integrable
at every bounded stopping time. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.integrable_stoppedValue_of_ae_monotone
    {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X) (hint : ∀ t, Integrable (X t) P)
    (hmono : ∀ᵐ ω ∂P, Monotone (X · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {T : ι}
    (hτT : ∀ ω, τ ω ≤ T) : Integrable (stoppedValue X τ) P := by
  refine integrable_of_le_of_le
    ((stronglyMeasurable_stoppedValue_of_le hX hτ hτT).mono (ℱ.le T)).aestronglyMeasurable
    (g₁ := X ⊥) (g₂ := X T) ?_ ?_ (hint ⊥) (hint T)
  · filter_upwards [hmono] with ω hω using hω bot_le
  · filter_upwards [hmono] with ω hω using hω (WithTop.untopA_le (hτT ω))

/-- Let `B n` be progressive processes with almost surely nondecreasing paths, converging almost
surely on a right-dense set of times to a process `A` with right-continuous paths. If
`E[B n_τ] → E[A_τ]` for all bounded stopping times `τ`, then `limsup B n_τ = A_τ` almost surely for
each of them. -/
theorem limsup_stoppedValue_ae_eq_of_tendsto_integral
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyProgressive ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hAint : ∀ t, Integrable (A t) P)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hBA : ∀ᵐ ω ∂P, ∀ d ∈ D, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop (𝓝 (∫ ω, stoppedValue A τ ω ∂P)))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {T : ι} (hτT : ∀ ω, τ ω ≤ T) :
    (fun ω ↦ limsup (fun n ↦ stoppedValue (B n) τ ω) atTop) =ᵐ[P] stoppedValue A τ := by
  have hAmono : ∀ᵐ ω ∂P, Monotone (A · ω) := by
    filter_upwards [ae_all_iff.2 hBmono, hArc, hBA] with ω h1 h2 h3
    exact monotone_iff_forall_lt.2 fun s t hst ↦
      have h := limsup_mem_Icc_of_tendsto_on_dense hD hDi h1 h2 h3 hst
      h.1.trans h.2
  -- Compare with the values at a time of `D` after `T`.
  obtain ⟨d, hdD, hTd⟩ :=
    ((hD.frequently_mem_nhdsGE (hDi T)).and_eventually self_mem_nhdsWithin).exists
  refine ae_limsup_eq_of_tendsto_integral (v := fun n ↦ B n d) (g := A d)
    (fun n ↦ (hB n).integrable_stoppedValue_of_ae_monotone (hBint n) (hBmono n) hτ hτT)
    (hBint · d) (hA.integrable_stoppedValue_of_ae_monotone hAint hAmono hτ hτT) (hAint d)
    (fun n ↦ ?_) (hBA.mono fun ω h ↦ h d hdD) ?_ (hlim T τ hτ hτT)
    (hlim d _ (isStoppingTime_const ℱ d) fun _ ↦ le_rfl)
  · filter_upwards [hBmono n] with ω hω using hω ((WithTop.untopA_le (hτT ω)).trans hTd)
  · filter_upwards [ae_all_iff.2 hBmono, hArc, hBA] with ω h1 h2 h3 c hc
    exact eventually_lt_of_tendsto_on_dense hD hDi h1 h2 h3 _ hc

end Stopping

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι] {ℱ : Filtration ι mΩ}
  {B : ℕ → ι → Ω → ℝ} {A : ι → Ω → ℝ} {D : Set ι}

/-- Under the usual conditions, let `L` and `A` be progressive processes such that almost surely
`A s ≤ L t ≤ A t` whenever `s < t`. If `L` and `A` agree almost surely at every bounded stopping
time, then they are indistinguishable. -/
theorem indist_of_stoppedValue_ae_eq_of_mem_Icc [SFinite P] [ℱ.IsRightContinuous]
    [ℱ.IsComplete P] {L : ι → Ω → ℝ} (hL : IsStronglyProgressive ℱ L)
    (hA : IsStronglyProgressive ℱ A) (hLA : ∀ᵐ ω ∂P, ∀ s t, s < t → L t ω ∈ Icc (A s ω) (A t ω))
    (heq : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      stoppedValue L τ =ᵐ[P] stoppedValue A τ) : L ≡ᵐ[P] A := by
  -- The sets where `A` exceeds `L` by a fixed amount have débuts which are stopping times.
  let J (k : ℕ) : Set (ι × Ω) := {p | L p.1 p.2 + 1 / ((k : ℝ) + 1) < A p.1 p.2}
  have hJ (k : ℕ) : IsStoppingTime ℱ (debut (J k)) := by
    have hmeas {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X) :
        Measurable[ℱ.progressive] (Function.uncurry X) :=
      ℱ.measurable_progressive_iff.2 hX.isProgressive
    exact (measurableSet_lt ((hmeas hL).add_const _) (hmeas hA)).isStoppingTime_debut P
  obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [hLA, heq ⊥ _ (isStoppingTime_const ℱ ⊥) fun _ ↦ le_rfl,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun m ↦
      heq (T m) _ ((hJ k).min_const (T m)) fun _ ↦ min_le_right _ _] with ω hω hbot hstop t
  rcases eq_bot_or_bot_lt t with rfl | ht
  · simpa only [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using hbot
  refine le_antisymm (hω ⊥ t ht).2 (le_of_not_gt fun hlt ↦ ?_)
  -- Otherwise the section of some `J k` is nonempty. Its least element is the début, where `L = A`.
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  have hbdd : BddBelow (range (A · ω)) := ⟨A ⊥ ω, by
    rintro _ ⟨s, rfl⟩
    rcases eq_bot_or_bot_lt s with rfl | hs
    · exact le_rfl
    · exact (hω ⊥ s hs).1.trans (hω ⊥ s hs).2⟩
  obtain ⟨a, ha, hmin⟩ := exists_isLeast_of_add_lt (l := (L · ω)) hbdd
    (fun s t hst ↦ (hω s t hst).1) Nat.one_div_pos_of_nat ⟨t, (lt_sub_iff_add_lt'.1 hk :)⟩
  have hdebut : debut (J k) ω = a :=
    le_antisymm (debut_le_of_mem ha) (le_debut_iff.2 fun s hs ↦ WithTop.coe_le_coe.2 (hmin hs))
  obtain ⟨m, hm⟩ := (hT.eventually_ge_atTop a).exists
  have hLa : L a ω = A a ω := by
    simpa only [stoppedValue, hdebut, min_eq_left (WithTop.coe_le_coe.2 hm), WithTop.untopA,
      WithTop.untopD_coe] using hstop k m
  have hJa : L a ω + 1 / ((k : ℝ) + 1) < A a ω := ha
  exact (lt_add_of_pos_right (A a ω) Nat.one_div_pos_of_nat).not_gt (hLa ▸ hJa)

/-- **Identification of a limit of monotone processes.** Under the usual conditions, let `B n` be
progressive processes with almost surely nondecreasing paths, converging almost surely on a
right-dense set of times to a progressive process `A` with almost surely right-continuous paths. If
`E[B n_τ] → E[A_τ]` for all bounded stopping times `τ`, then `A` is indistinguishable from the
pointwise upper limit of `B n`. -/
theorem indist_limsup_of_tendsto_integral_stoppedValue [SFinite P] [ℱ.IsRightContinuous]
    [ℱ.IsComplete P] (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyProgressive ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hAint : ∀ t, Integrable (A t) P)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω))
    (hBA : ∀ᵐ ω ∂P, ∀ d ∈ D, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop (𝓝 (∫ ω, stoppedValue A τ ω ∂P))) :
    (fun t ω ↦ limsup (fun n ↦ B n t ω) atTop) ≡ᵐ[P] A := by
  refine indist_of_stoppedValue_ae_eq_of_mem_Icc (.limsup hB) hA ?_ fun T τ hτ hτT ↦
    limsup_stoppedValue_ae_eq_of_tendsto_integral hD hDi hB hBint hBmono hA hAint hArc hBA hlim
      hτ hτT
  filter_upwards [ae_all_iff.2 hBmono, hArc, hBA] with ω h1 h2 h3 s t hst
  exact limsup_mem_Icc_of_tendsto_on_dense hD hDi h1 h2 h3 hst

/-- **A limit of predictable nondecreasing processes is predictable.** Under the usual conditions,
let `B n` be strongly predictable processes with almost surely nondecreasing paths, converging
almost surely on a right-dense set of times to a progressive process `A` with almost surely
right-continuous paths and `A ⊥ = 0` almost surely. If `E[B n_τ] → E[A_τ]` for all bounded stopping
times `τ`, then `A` is indistinguishable from a strongly predictable process starting at `0`, all of
whose paths are nondecreasing and càdlàg. -/
theorem exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyPredictable ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hA : IsStronglyProgressive ℱ A) (hAint : ∀ t, Integrable (A t) P)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA0 : A ⊥ =ᵐ[P] 0)
    (hBA : ∀ᵐ ω ∂P, ∀ d ∈ D, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (A d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop (𝓝 (∫ ω, stoppedValue A τ ω ∂P))) :
    ∃ A' : ι → Ω → ℝ, IsStronglyPredictable ℱ A' ∧ (∀ ω, Monotone (A' · ω)) ∧
      (∀ ω, IsCadlag (A' · ω)) ∧ A' ⊥ = 0 ∧ A ≡ᵐ[P] A' := by
  set L : ι → Ω → ℝ := fun t ω ↦ limsup (fun n ↦ B n t ω) atTop
  have hLA : L ≡ᵐ[P] A := indist_limsup_of_tendsto_integral_stoppedValue hD hDi
    (fun n ↦ (hB n).isStronglyProgressive) hBint hBmono hA hAint hArc hBA hlim
  -- Keep the upper limit on the almost sure event where it is a regular path, and `0` elsewhere.
  let G : Set Ω := {ω | (∀ t, L t ω = A t ω) ∧ Monotone (A · ω) ∧ IsRightContinuous (A · ω) ∧
    A ⊥ ω = 0}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hLA, hArc, hA0, ae_all_iff.2 hBmono, hBA] with ω h1 h2 h3 h4 h5
    exact ⟨h1, monotone_iff_forall_lt.2 fun s t hst ↦
      have h := limsup_mem_Icc_of_tendsto_on_dense hD hDi h4 h2 h5 hst
      h.1.trans h.2, h2, h3⟩
  have hGm : MeasurableSet[ℱ ⊥] G :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P) (mem_ae_iff.1 hG) ⊥).of_compl
  have hpath (ω : Ω) : (ω ∈ G ∧ (fun t ↦ G.indicator (L t) ω) = (A · ω)) ∨
      (fun t ↦ G.indicator (L t) ω) = fun _ ↦ 0 := by
    by_cases hω : ω ∈ G
    · exact .inl ⟨hω, funext fun t ↦ by rw [indicator_of_mem hω, hω.1 t]⟩
    · exact .inr (funext fun t ↦ indicator_of_notMem hω _)
  have hmono (ω : Ω) : Monotone fun t ↦ G.indicator (L t) ω := by
    obtain ⟨hω, h⟩ | h := hpath ω
    · exact h ▸ hω.2.1
    · exact h ▸ monotone_const
  refine ⟨fun t ↦ G.indicator (L t), (IsStronglyPredictable.limsup hB).indicator_of_bot hGm, hmono,
    fun ω ↦ (hmono ω).isCadlag ?_, ?_, ?_⟩
  · obtain ⟨hω, h⟩ | h := hpath ω
    · exact h ▸ hω.2.2.1
    · exact h ▸ .const
  · ext ω
    obtain ⟨hω, h⟩ | h := hpath ω
    · exact (congrFun h ⊥).trans hω.2.2.2
    · exact congrFun h ⊥
  · filter_upwards [hG] with ω hω t
    rw [indicator_of_mem hω, hω.1 t]

/-- **Doob–Meyer decomposition from predictable approximations of the compensator.** Under the
usual conditions, let `S` be an adapted integrable process and `M` a martingale, both with càdlàg
paths, with `S ⊥ = M ⊥` almost surely. Suppose that strongly predictable processes `B n` with almost
surely nondecreasing paths converge almost surely to `S - M` on a right-dense set of times, and that
`E[B n_τ] → E[(S - M)_τ]` for all bounded stopping times `τ`. Then `S` is the sum of a martingale
with càdlàg paths and a strongly predictable process starting at `0` with nondecreasing càdlàg
paths. -/
theorem exists_doob_meyer_of_tendsto_integral_stoppedValue [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] {S M : ι → Ω → ℝ}
    (hS : StronglyAdapted ℱ S) (hSint : ∀ t, Integrable (S t) P) (hSc : ∀ ω, IsCadlag (S · ω))
    (hM : Martingale M ℱ P) (hMc : ∀ ω, IsCadlag (M · ω)) (hSM : S ⊥ =ᵐ[P] M ⊥)
    (hD : Dense D) (hDi : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hB : ∀ n, IsStronglyPredictable ℱ (B n)) (hBint : ∀ n t, Integrable (B n t) P)
    (hBmono : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (hBA : ∀ᵐ ω ∂P, ∀ d ∈ D, Tendsto (fun n ↦ B n d ω) atTop (𝓝 (S d ω - M d ω)))
    (hlim : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      Tendsto (fun n ↦ ∫ ω, stoppedValue (B n) τ ω ∂P) atTop
        (𝓝 (∫ ω, stoppedValue (S - M) τ ω ∂P))) :
    ∃ M' A' : ι → Ω → ℝ, S = M' + A' ∧ Martingale M' ℱ P ∧ (∀ ω, IsCadlag (M' · ω)) ∧
      IsStronglyPredictable ℱ A' ∧ (∀ ω, IsCadlag (A' · ω)) ∧ (∀ ω, Monotone (A' · ω)) ∧
      A' ⊥ = 0 := by
  have hrc (ω : Ω) : IsRightContinuous ((S - M) · ω) :=
    (hSc ω).isRightContinuous.sub (hMc ω).isRightContinuous
  obtain ⟨A', hpred, hmono, hcad, hbot, hind⟩ :=
    exists_isStronglyPredictable_indist_of_tendsto_integral_stoppedValue hD hDi hB hBint hBmono
      ((hS.sub hM.stronglyAdapted).isStronglyProgressive_of_isRightContinuous hrc)
      (fun t ↦ (hSint t).sub (hM.integrable t)) (.of_forall hrc)
      (hSM.mono fun ω hω ↦ sub_eq_zero.2 hω) hBA hlim
  refine ⟨S - A', A', (sub_add_cancel S A').symm,
    hM.congr (hS.sub hpred.stronglyAdapted) fun t ↦ ?_, fun ω ↦ (hSc ω).sub (hcad ω), hpred, hcad,
    hmono, hbot⟩
  filter_upwards [hind] with ω hω
  simp [← hω t]

end Process

end TauCeti
