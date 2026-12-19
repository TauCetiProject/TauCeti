/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# The occupation measure of a process before a random time

Let `X : ℕ → Ω → α` be a process in discrete time on a measure space `(Ω, μ)` and let
`τ : Ω → WithTop ℕ` be a random time. The *occupation measure of `X` before `τ`* is the measure
on the state space

`μ.occupationMeasure X τ = ∑ n, law of X n on the event {n < τ}`,

so that its mass on a measurable set `s` is the expected number of times `n < τ` at which `X n`
lies in `s`, the time `n = 0` included and the time `τ` itself excluded:

`μ.occupationMeasure X τ s = ∑ n, μ {X n ∈ s, n < τ} = 𝔼 #{n < τ | X n ∈ s}`.

The first equality holds when every `X n` is almost everywhere measurable on the event `{n < τ}`,
the only event on which it is counted, and the second when moreover the events `{n < τ}` are
null-measurable.

For a Markov chain started at `a` this is the Green function `G_τ(a, ·)` of the chain stopped at
`τ` (Levin and Peres, (9.16)), and for `τ` the first return time to `a` it is the occupation
measure `ProbabilityTheory.Kernel.cycleOccupation` of one return cycle, which is invariant when
`a` is recurrent and the singletons of the state space are measurable (Norris, Theorem 1.7.5).
When every `X n` is almost everywhere measurable on `{n < τ}` and the events `{n < τ}` are
null-measurable, its total mass is the mean `𝔼 τ` of the time; when only the former holds,
`𝔼 τ ≤` the total mass (`MeasureTheory.Measure.lintegral_le_occupationMeasure_univ`). This is how
identities for occupation measures turn into identities for expected hitting, return
and commute times: an occupation measure that is a multiple of a stationary probability `π` must
be `𝔼 τ • π` (Levin and Peres, Lemma 10.5).

The definition asks nothing of `τ`: it need not be a stopping time, nor measurable. The value
`⊤` is allowed and means that every time is counted. A time `n` at which `X n` is not almost
everywhere measurable on `{n < τ}` contributes the junk value of `MeasureTheory.Measure.map`.
So the results below that evaluate or integrate the occupation measure, compute its total mass,
compare occupation measures or transport them along maps assume that every `X n` is almost
everywhere measurable on `{n < τ}`; each result states the further hypotheses it needs. The
results on the time `0`, `⊤` or a constant, on the zero measure, on almost sure modifications and
under a point mass on a space with measurable singletons (where every map is almost everywhere
measurable) assume no measurability.

## Main definitions

* `MeasureTheory.Measure.occupationMeasure`: the occupation measure of a process before a
  random time.

## Main results

* `MeasureTheory.Measure.occupationMeasure_apply` and
  `MeasureTheory.Measure.occupationMeasure_apply_singleton`: when every `X n` is almost everywhere
  measurable on `{n < τ}`, the mass of a measurable set, or of a state in a space with measurable
  singletons, is the sum over `n` of the measures of the events `{X n ∈ s, n < τ}`.
* `MeasureTheory.Measure.occupationMeasure_apply_eq_lintegral_encard`: when moreover the events
  `{n < τ}` are null-measurable, that mass is the expected number of visits before `τ`.
* `MeasureTheory.Measure.lintegral_occupationMeasure`: when every `X n` is almost everywhere
  measurable on `{n < τ}` and `f` is almost everywhere measurable for the occupation measure, the
  integral of `f` against the occupation measure is the sum over `n` of the integrals of `f (X n)`
  over the events `{n < τ}`.
* `MeasureTheory.Measure.lintegral_occupationMeasure_eq_lintegral_tsum`: when moreover the events
  `{n < τ}` are null-measurable, that integral is the expectation of the pathwise sum of `f (X n)`
  over the times `n < τ`.
* `MeasureTheory.Measure.occupationMeasure_univ`: when every `X n` is almost everywhere measurable
  on `{n < τ}` and the events `{n < τ}` are null-measurable, the total mass is the mean of `τ`.
* `MeasureTheory.Measure.occupationMeasure_const_natCast` and
  `MeasureTheory.Measure.occupationMeasure_top`: before a deterministic time `N` the occupation
  measure is the sum of the first `N` marginal laws, and before `⊤` the sum of all of them.
* `MeasureTheory.Measure.occupationMeasure_dirac_apply`: under a point mass on a space with
  measurable singletons, with no condition on `X` or `τ`, the occupation measure counts the visits
  of one path.
* `MeasureTheory.Measure.occupationMeasure_congr_ae`: the occupation measure is unchanged when
  each `X n` is modified on a null subset of `{n < τ}` and `τ` on a null set; no measurability is
  assumed.
* `MeasureTheory.Measure.occupationMeasure_mono` and
  `MeasureTheory.Measure.occupationMeasure_mono_measure`: monotonicity in the time and in the
  measure, for `X n` almost everywhere measurable on `{n < σ}` for the larger time `σ`, or for
  the larger measure.
* `MeasureTheory.Measure.map_occupationMeasure` and
  `MeasureTheory.Measure.occupationMeasure_map`: compatibility with maps of the state space and of
  the sample space, for `X n` almost everywhere measurable on `{n < τ}`; for the state space also
  a map `g` almost everywhere measurable for the occupation measure, and for the sample space also
  an almost everywhere measurable map and null-measurable events `{n < τ}`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Chapter 9, (9.16) and Lemma 9.6, and
  Chapter 10, Lemma 10.5.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.7, Theorem 1.7.5.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
  {μ ν : Measure Ω} {X Y : ℕ → Ω → α} {τ σ : Ω → WithTop ℕ}

/-- **The occupation measure of the process `X` before the random time `τ`**, under `μ`: the sum
over the times `n` of the law of `X n` on the event `{n < τ}`. Its mass on a measurable set `s` is
the expected number of times `n < τ` with `X n ∈ s`, counting time `0` and not the time `τ`
itself, when each `X n` is almost everywhere measurable on `{n < τ}` and the events `{n < τ}` are
null-measurable (`MeasureTheory.Measure.occupationMeasure_apply_eq_lintegral_encard`); with the
first condition alone it is `∑' n, μ {X n ∈ s, n < τ}`
(`MeasureTheory.Measure.occupationMeasure_apply`).

No measurability is assumed. A time `n` at which `X n` is not almost everywhere measurable on
`{n < τ}` contributes the junk value of `MeasureTheory.Measure.map`. -/
noncomputable def occupationMeasure (μ : Measure Ω) (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ) :
    Measure α :=
  Measure.sum fun n : ℕ => (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n)

/-- The occupation measure before `τ` is the sum over the times `n` of the law of `X n` on the
event `{n < τ}`. -/
theorem occupationMeasure_def (μ : Measure Ω) (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ) :
    μ.occupationMeasure X τ =
      Measure.sum fun n : ℕ => (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n) := (rfl)

/-- The law of `X n` on the event `{n < τ}` is dominated by the occupation measure before `τ`. -/
theorem map_restrict_le_occupationMeasure (μ : Measure Ω) (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ)
    (n : ℕ) :
    (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n) ≤ μ.occupationMeasure X τ := by
  rw [occupationMeasure_def]
  exact le_sum (fun n : ℕ => (μ.restrict {ω | (n : WithTop ℕ) < τ ω}).map (X n)) n

/-- The occupation measure of an s-finite measure is s-finite. -/
instance instSFiniteOccupationMeasure [SFinite μ] : SFinite (μ.occupationMeasure X τ) := by
  rw [occupationMeasure_def]
  infer_instance

/-! ### Evaluation on sets -/

/-- The mass that the occupation measure before `τ` gives to a measurable set `s` is the sum over
the times `n` of the measure of the event that `X n ∈ s` and `n < τ`, when every `X n` is almost
everywhere measurable on the event `{n < τ}`. -/
theorem occupationMeasure_apply
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) {s : Set α}
    (hs : MeasurableSet s) :
    μ.occupationMeasure X τ s = ∑' n : ℕ, μ {ω | X n ω ∈ s ∧ (n : WithTop ℕ) < τ ω} := by
  rw [occupationMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  rw [map_apply_of_aemeasurable (hX n) hs, restrict_apply₀ ((hX n).nullMeasurable hs)]
  rfl

/-- The mass that the occupation measure before `τ` gives to a state `x` is the sum over the
times `n` of the measure of the event that `X n = x` and `n < τ`, when every `X n` is almost
everywhere measurable on the event `{n < τ}` and singletons are measurable. -/
theorem occupationMeasure_apply_singleton [MeasurableSingletonClass α]
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) (x : α) :
    μ.occupationMeasure X τ {x} = ∑' n : ℕ, μ {ω | X n ω = x ∧ (n : WithTop ℕ) < τ ω} := by
  simpa using occupationMeasure_apply hX (measurableSet_singleton x)

/-- The total mass of the occupation measure before `τ` is the sum of the tails `μ {n < τ}`, when
every `X n` is almost everywhere measurable on the event `{n < τ}`. -/
theorem occupationMeasure_univ_eq_tsum
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) :
    μ.occupationMeasure X τ Set.univ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < τ ω} := by
  simp [occupationMeasure_apply hX MeasurableSet.univ]

/-- **The total mass of the occupation measure before `τ` is the mean of `τ`**, read in `ℝ≥0∞`,
when every `X n` is almost everywhere measurable on the event `{n < τ}` and these events are
null-measurable. -/
theorem occupationMeasure_univ
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ) :
    μ.occupationMeasure X τ Set.univ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
  rw [occupationMeasure_univ_eq_tsum hX]
  -- `ℕ∞` is `WithTop ℕ` by definition, so the tails `{(n : ℕ∞) < τ}` of the tail-sum formula are
  -- the events `{n < τ}`.
  exact (lintegral_enat_eq_tsum₀ μ hτ).symm

/-- The mean of `τ` is at most the total mass of the occupation measure before `τ`, when every
`X n` is almost everywhere measurable on the event `{n < τ}`, even if these events are not
null-measurable. -/
theorem lintegral_le_occupationMeasure_univ
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≤ μ.occupationMeasure X τ Set.univ := by
  rw [occupationMeasure_univ_eq_tsum hX]
  -- `ℕ∞` is `WithTop ℕ` by definition, so the tails `{(n : ℕ∞) < τ}` of the tail-sum bound are
  -- the events `{n < τ}`.
  exact lintegral_enat_le_tsum μ τ

/-- The occupation measure before a time of finite mean is a finite measure, when every `X n` is
almost everywhere measurable on the event `{n < τ}` and these events are null-measurable. -/
theorem isFiniteMeasure_occupationMeasure
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ)
    (h : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ∞) : IsFiniteMeasure (μ.occupationMeasure X τ) :=
  ⟨(occupationMeasure_univ hX hτ).trans_lt h.lt_top⟩

/-! ### Integration -/

/-- Integrating `f` against the occupation measure before `τ` sums, over the times `n`, the
integral of `f (X n)` over the event `{n < τ}`, when every `X n` is almost everywhere measurable on
that event and `f` is almost everywhere measurable for the occupation measure. -/
theorem lintegral_occupationMeasure
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.occupationMeasure X τ)) :
    ∫⁻ y, f y ∂μ.occupationMeasure X τ =
      ∑' n : ℕ, ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, f (X n ω) ∂μ := by
  rw [occupationMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun n =>
    lintegral_map' (hf.mono_measure (map_restrict_le_occupationMeasure μ X τ n)) (hX n)

/-- Integrating `f` against the occupation measure before `τ` computes the expected sum of
`f (X n)` over the times `n < τ`, when every `X n` is almost everywhere measurable on the event
`{n < τ}`, these events are null-measurable and `f` is almost everywhere measurable for the
occupation measure. -/
theorem lintegral_occupationMeasure_eq_lintegral_tsum
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.occupationMeasure X τ)) :
    ∫⁻ y, f y ∂μ.occupationMeasure X τ =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < τ ω}.indicator (fun ω => f (X n ω)) ω ∂μ := by
  have hfX (n : ℕ) : AEMeasurable (fun ω => f (X n ω)) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}) :=
    (hf.mono_measure (map_restrict_le_occupationMeasure μ X τ n)).comp_aemeasurable (hX n)
  rw [lintegral_occupationMeasure hX hf,
    lintegral_tsum fun n => (aemeasurable_indicator_iff₀ (hτ n)).2 (hfX n)]
  exact tsum_congr fun n => (lintegral_indicator₀ (hτ n) _).symm

/-- **The occupation measure counts visits.** The mass that the occupation measure before `τ`
gives to a measurable set `s` is the expected number of times `n < τ` at which `X n` lies in `s`,
when every `X n` is almost everywhere measurable on the event `{n < τ}` and these events are
null-measurable. -/
theorem occupationMeasure_apply_eq_lintegral_encard
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} μ) {s : Set α}
    (hs : MeasurableSet s) :
    μ.occupationMeasure X τ s =
      ∫⁻ ω, ({n : ℕ | X n ω ∈ s ∧ (n : WithTop ℕ) < τ ω}.encard : ℝ≥0∞) ∂μ := by
  rw [occupationMeasure_apply hX hs]
  exact (lintegral_encard_setOf_eq_tsum₀ μ fun n =>
    ((nullMeasurableSet_restrict (hτ n)).1 ((hX n).nullMeasurable hs))).symm

/-- **Under a point mass the occupation measure counts the visits of one path**: on a space with
measurable singletons, its mass on a measurable set `s` is the number of times `n < τ ω` at which
`X n ω` lies in `s`. -/
theorem occupationMeasure_dirac_apply [MeasurableSingletonClass Ω] (X : ℕ → Ω → α)
    (τ : Ω → WithTop ℕ) (ω : Ω) {s : Set α} (hs : MeasurableSet s) :
    (dirac ω).occupationMeasure X τ s =
      ({n : ℕ | X n ω ∈ s ∧ (n : WithTop ℕ) < τ ω}.encard : ℝ≥0∞) := by
  rw [occupationMeasure_apply_eq_lintegral_encard
    (fun _ => aemeasurable_dirac.mono_measure restrict_le_self) (fun _ => nullMeasurableSet_dirac)
    hs, lintegral_dirac]

/-! ### Dependence on the measure and on the time -/

/-- The occupation measure under the zero measure is zero. -/
@[simp]
theorem occupationMeasure_zero_measure (X : ℕ → Ω → α) (τ : Ω → WithTop ℕ) :
    (0 : Measure Ω).occupationMeasure X τ = 0 := by
  simp [occupationMeasure_def]

/-- The occupation measure is homogeneous in the underlying measure, when every `X n` is almost
everywhere measurable on the event `{n < τ}`. -/
theorem occupationMeasure_smul_measure
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) (c : ℝ≥0∞) :
    (c • μ).occupationMeasure X τ = c • μ.occupationMeasure X τ := by
  ext s hs
  simp only [occupationMeasure_def, restrict_smul, Measure.map_smul c (hX _),
    Measure.sum_apply _ hs, smul_apply, smul_eq_mul, ENNReal.tsum_mul_left]

/-- The occupation measure is additive in the underlying measure, when every `X n` is almost
everywhere measurable on the event `{n < τ}` for both measures. -/
theorem occupationMeasure_add_measure
    (hμ : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hν : ∀ n : ℕ, AEMeasurable (X n) (ν.restrict {ω | (n : WithTop ℕ) < τ ω})) :
    (μ + ν).occupationMeasure X τ = μ.occupationMeasure X τ + ν.occupationMeasure X τ := by
  simp only [occupationMeasure_def, Measure.sum_add_sum, restrict_add,
    AEMeasurable.map_add₀ (hμ _) (hν _)]

/-- Before the time `0` no time is counted, so the occupation measure is zero. -/
@[simp]
theorem occupationMeasure_zero (μ : Measure Ω) (X : ℕ → Ω → α) :
    μ.occupationMeasure X 0 = 0 := by
  simp [occupationMeasure_def]

/-- Before the time `⊤` every time is counted: the occupation measure is the sum of all the
marginal laws of the process. -/
theorem occupationMeasure_top (μ : Measure Ω) (X : ℕ → Ω → α) :
    μ.occupationMeasure X ⊤ = Measure.sum fun n : ℕ => μ.map (X n) := by
  simp [occupationMeasure_def]

/-- Before a deterministic time `N`, the occupation measure is the sum of the first `N` marginal
laws of the process. -/
theorem occupationMeasure_const_natCast (μ : Measure Ω) (X : ℕ → Ω → α) (N : ℕ) :
    μ.occupationMeasure X (fun _ => (N : WithTop ℕ)) = ∑ n ∈ Finset.range N, μ.map (X n) := by
  ext s hs
  rw [occupationMeasure_def, Measure.sum_apply _ hs, FunLike.coe_sum, Finset.sum_apply,
    tsum_eq_sum (s := Finset.range N) fun n hn => by simp [Finset.mem_range.not.1 hn]]
  exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.1 hn]

/-- The occupation measure is monotone in the random time, when every `X n` is almost everywhere
measurable on the event `{n < σ}` of the larger time. -/
theorem occupationMeasure_mono
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < σ ω})) (h : τ ≤ σ) :
    μ.occupationMeasure X τ ≤ μ.occupationMeasure X σ := by
  have hsub (n : ℕ) : {ω | (n : WithTop ℕ) < τ ω} ⊆ {ω | (n : WithTop ℕ) < σ ω} :=
    fun ω hω => lt_of_lt_of_le hω (h ω)
  refine Measure.le_iff.2 fun s hs => ?_
  rw [occupationMeasure_apply (fun n => (hX n).mono_measure (restrict_mono_set _ (hsub n))) hs,
    occupationMeasure_apply hX hs]
  exact tsum_le_tsum fun n => measure_mono fun ω hω => ⟨hω.1, hsub n hω.2⟩

/-- The occupation measure is monotone in the underlying measure, when every `X n` is almost
everywhere measurable on the event `{n < τ}` for the larger measure. -/
theorem occupationMeasure_mono_measure
    (hX : ∀ n : ℕ, AEMeasurable (X n) (ν.restrict {ω | (n : WithTop ℕ) < τ ω})) (h : μ ≤ ν) :
    μ.occupationMeasure X τ ≤ ν.occupationMeasure X τ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [occupationMeasure_apply (fun n => (hX n).mono_measure (restrict_mono le_rfl h)) hs,
    occupationMeasure_apply hX hs]
  exact tsum_le_tsum fun n => h _

/-- The occupation measure only depends on the process at the times it counts and on the random
time up to almost sure equality: it is unchanged when each `X n` is modified on a null subset of
the event `{n < τ}` and `τ` on a null set. -/
theorem occupationMeasure_congr_ae
    (hX : ∀ n : ℕ, X n =ᵐ[μ.restrict {ω | (n : WithTop ℕ) < τ ω}] Y n) (hτ : τ =ᵐ[μ] σ) :
    μ.occupationMeasure X τ = μ.occupationMeasure Y σ := by
  simp only [occupationMeasure_def]
  refine congrArg Measure.sum (funext fun n => ?_)
  have hset : {ω | (n : WithTop ℕ) < τ ω} =ᵐ[μ] {ω | (n : WithTop ℕ) < σ ω} := by
    filter_upwards [hτ] with ω hω
    simp [hω]
  rw [map_congr (hX n), restrict_congr_set hset]

/-! ### Compatibility with maps -/

/-- The image of the occupation measure under a map `g` of the state space that is almost
everywhere measurable for it is the occupation measure of the image process `g ∘ X n`, when every
`X n` is almost everywhere measurable on the event `{n < τ}`. -/
theorem map_occupationMeasure {β : Type*} [MeasurableSpace β]
    (hX : ∀ n : ℕ, AEMeasurable (X n) (μ.restrict {ω | (n : WithTop ℕ) < τ ω})) {g : α → β}
    (hg : AEMeasurable g (μ.occupationMeasure X τ)) :
    (μ.occupationMeasure X τ).map g = μ.occupationMeasure (fun n => g ∘ X n) τ := by
  rw [occupationMeasure_def, Measure.map_sum (by rwa [← occupationMeasure_def])]
  exact congrArg Measure.sum (funext fun n =>
    AEMeasurable.map_map_of_aemeasurable
      (hg.mono_measure (map_restrict_le_occupationMeasure μ X τ n)) (hX n))

/-- The occupation measure under an image measure `μ.map φ` is the occupation measure under `μ`
of the process and of the random time composed with `φ`, when `φ` is almost everywhere measurable,
every `X n` is almost everywhere measurable on the event `{n < τ}` under `μ.map φ` and these
events are null-measurable for `μ.map φ`. -/
theorem occupationMeasure_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω'}
    {φ : Ω' → Ω} (hφ : AEMeasurable φ μ)
    (hX : ∀ n : ℕ, AEMeasurable (X n) ((μ.map φ).restrict {ω | (n : WithTop ℕ) < τ ω}))
    (hτ : ∀ n : ℕ, NullMeasurableSet {ω | (n : WithTop ℕ) < τ ω} (μ.map φ)) :
    (μ.map φ).occupationMeasure X τ = μ.occupationMeasure (fun n => X n ∘ φ) (τ ∘ φ) := by
  simp only [occupationMeasure_def]
  refine congrArg Measure.sum (funext fun n => ?_)
  -- Restricting the image measure to `{n < τ}` is the image of the restriction to its preimage.
  have hres : (μ.map φ).restrict {ω | (n : WithTop ℕ) < τ ω} =
      (μ.restrict (φ ⁻¹' {ω | (n : WithTop ℕ) < τ ω})).map φ := by
    ext s hs
    rw [restrict_apply hs, map_apply₀ hφ (hs.nullMeasurableSet.inter (hτ n)),
      map_apply_of_aemeasurable hφ.restrict hs, restrict_apply₀ (hφ.restrict.nullMeasurable hs),
      Set.preimage_inter]
  have hXn := hX n
  rw [hres] at hXn ⊢
  exact AEMeasurable.map_map_of_aemeasurable hXn hφ.restrict

end MeasureTheory.Measure
