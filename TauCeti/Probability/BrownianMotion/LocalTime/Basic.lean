/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Brownian local time: the defining properties

A Brownian local time of a real process `B` is a family `L t a`, indexed by a time `t ≥ 0` and a
level `a ∈ ℝ`, that is almost surely continuous in `(t, a)`, nondecreasing in `t` from `L 0 a = 0`,
and a density of the time spent by `B` at the levels:

`∫_(0,t] f (B s) ds = ∫ f a * L t a da` for every measurable `f ≥ 0`.

The density is relative to Lebesgue measure `da`, without a factor `1/2`. With this normalization
Tanaka's formula reads `|B t - a| = |B 0 - a| + ∫_0^t sgn (B s - a) dB s + L t a`.

Since a continuous density of a measure is unique, two local times of the same process agree
almost surely at all times and levels simultaneously
(`TauCeti.Probability.IsBrownianLocalTime.ae_eq`). Every property of a local time that is invariant
under indistinguishability is therefore a property of the process.

## Main definitions

* `TauCeti.Probability.IsBrownianLocalTime`: `L` is a local time of `B`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VI, §1.
* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Chapter 6.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B B' : ℝ≥0 → Ω → ℝ}
  {L L' : ℝ≥0 → ℝ → Ω → ℝ}

/-- `L` is a **Brownian local time** of the process `B`: almost surely, `(t, a) ↦ L t a` is
continuous, each `t ↦ L t a` is nondecreasing and vanishes at time zero, and `L t` is the density
with respect to Lebesgue measure of the occupation measure of `B` on `(0, t]`. -/
structure IsBrownianLocalTime (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → ℝ → Ω → ℝ) :
    Prop where
  /-- Almost surely the local time is jointly continuous in the time and the level. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun x : ℝ≥0 × ℝ ↦ L x.1 x.2 ω
  /-- Almost surely the local time at every level is nondecreasing in time. -/
  ae_monotone : ∀ᵐ ω ∂P, ∀ a, Monotone (L · a ω)
  /-- Almost surely the local time vanishes at time zero. -/
  ae_zero : ∀ᵐ ω ∂P, ∀ a, L 0 a ω = 0
  /-- **The occupation formula**, almost surely for all times and all nonnegative
  measurable functions. -/
  ae_lintegral_eq : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
    ∫⁻ s, f (B s ω) ∂timeMeasure t = ∫⁻ a, f a * ENNReal.ofReal (L t a ω)

namespace IsBrownianLocalTime

/-- A local time is almost surely nonnegative. -/
theorem ae_nonneg (hL : IsBrownianLocalTime P B L) : ∀ᵐ ω ∂P, ∀ t a, 0 ≤ L t a ω := by
  filter_upwards [hL.ae_monotone, hL.ae_zero] with ω hmono h0 t a
  exact (h0 a).ge.trans (hmono a bot_le)

/-- Almost surely, a process with a local time spends no time at any fixed level. The paths need not
be measurable. -/
theorem ae_timeMeasure_setOf_eq_zero (hL : IsBrownianLocalTime P B L) :
    ∀ᵐ ω ∂P, ∀ t a, timeMeasure t {s | B s ω = a} = 0 := by
  filter_upwards [hL.ae_lintegral_eq] with ω hω t a
  have hle : ∫⁻ _, 1 ∂timeMeasure t ≤ ∫⁻ s, ({a}ᶜ : Set ℝ).indicator 1 (B s ω) ∂timeMeasure t := by
    rw [hω t _ measurable_const,
      hω t _ (measurable_one.indicator (measurableSet_singleton a).compl)]
    exact lintegral_mono_ae <| (Measure.ae_ne volume a).mono fun x hx ↦ by simp [hx]
  have hae : (fun s ↦ ({a}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (B s ω)) =ᵐ[timeMeasure t] 1 := by
    have hle1 (s : ℝ≥0) : ({a}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (B s ω) ≤ 1 :=
      indicator_le_self _ _ _
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle1) ?_ aemeasurable_const hle
    refine ((lintegral_mono hle1).trans_lt ?_).ne
    simp [timeMeasure_univ]
  refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun s hs hsa ↦ ?_)
  rw [mem_ofPred_eq] at hsa
  simp [hsa] at hs

/-- Let `B` be a process with a local time which is measurable in the time and the outcome together,
up to a null set. Then `B` differs from a fixed level at almost every pair of a time in `(0, T]` and
an outcome. Hence the values of an integrand on the level set `{B = a}` do not affect its stochastic
integrals. -/
theorem ae_prod_ne [SFinite P] (hL : IsBrownianLocalTime P B L) {T : ℝ≥0}
    (hB : AEMeasurable (Function.uncurry B) ((timeMeasure T).prod P)) (a : ℝ) :
    ∀ᵐ z ∂(timeMeasure T).prod P, B z.1 z.2 ≠ a := by
  have hm : MeasurableSet {z | hB.mk _ z ≠ a} :=
    hB.measurable_mk (measurableSet_singleton a).compl
  have hne : ∀ᵐ z ∂(timeMeasure T).prod P, hB.mk _ z ≠ a := by
    rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
    filter_upwards [hL.ae_timeMeasure_setOf_eq_zero, Measure.ae_ae_snd_of_ae_prod _ _ hB.ae_eq_mk]
      with ω hω hmk
    filter_upwards [hmk, measure_eq_zero_iff_ae_notMem.1 (hω T a)] with s hs hsa
    rw [← hs]
    exact hsa
  filter_upwards [hne, hB.ae_eq_mk] with z hz hzB
  exact fun h ↦ hz (hzB.symm.trans h)

/-- Being a local time depends on the process and on the candidate only up to
indistinguishability. -/
theorem congr (hL : IsBrownianLocalTime P B L) (hB : B ≡ᵐ[P] B')
    (hLL' : ∀ᵐ ω ∂P, ∀ t a, L t a ω = L' t a ω) : IsBrownianLocalTime P B' L' where
  ae_continuous := by
    filter_upwards [hL.ae_continuous, hLL'] with ω hω h using hω.congr fun x ↦ h x.1 x.2
  ae_monotone := by
    filter_upwards [hL.ae_monotone, hLL'] with ω hω h a s t hst
    simpa only [h] using hω a hst
  ae_zero := by
    filter_upwards [hL.ae_zero, hLL'] with ω hω h a using (h 0 a).symm.trans (hω a)
  ae_lintegral_eq := by
    filter_upwards [hL.ae_lintegral_eq, hLL', hB] with ω hω h hBω t f hf
    simpa only [h, hBω] using hω t f hf

/-- **Uniqueness of the local time.** Two local times of the same process agree almost surely, at
all times and levels simultaneously. -/
theorem ae_eq (hL : IsBrownianLocalTime P B L) (hL' : IsBrownianLocalTime P B L') :
    ∀ᵐ ω ∂P, ∀ t a, L t a ω = L' t a ω := by
  filter_upwards [hL.ae_continuous, hL'.ae_continuous, hL.ae_nonneg, hL'.ae_nonneg,
    hL.ae_lintegral_eq, hL'.ae_lintegral_eq] with ω hc hc' h0 h0' ho ho' t a
  have hdens : (volume.withDensity fun a ↦ ENNReal.ofReal (L t a ω)) =
      volume.withDensity fun a ↦ ENNReal.ofReal (L' t a ω) := by
    ext s hs
    have hset (ℓ : ℝ → ℝ≥0∞) : ∫⁻ a, s.indicator 1 a * ℓ a = ∫⁻ a in s, ℓ a := by
      rw [← lintegral_indicator hs]
      exact lintegral_congr fun a ↦ by by_cases ha : a ∈ s <;> simp [ha]
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← hset, ← hset,
      ← ho t _ (measurable_one.indicator hs), ho' t _ (measurable_one.indicator hs)]
  have hct : Continuous (L t · ω) := hc.comp (Continuous.prodMk_right t)
  have hct' : Continuous (L' t · ω) := hc'.comp (Continuous.prodMk_right t)
  exact congrFun (continuous_eq_of_withDensity_ofReal_eq hct hct' (h0 t) (h0' t) hdens) a

end IsBrownianLocalTime

end TauCeti.Probability
