/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Completion
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Continuous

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

The occupation formula forces almost every path to be almost everywhere measurable, and it says that
`L t` is the density of the occupation measure `(timeMeasure t).map (B · ω)`. Conversely, for such
paths, a jointly continuous nonnegative family of densities of the occupation measures is a local
time. The local time at `a`
does not grow while a continuous path stays away from `a`.

## Main definitions

* `TauCeti.Probability.IsBrownianLocalTime`: `L` is a local time of `B`.

## Main results

* `TauCeti.Probability.IsBrownianLocalTime.ae_eq`: uniqueness.
* `TauCeti.Probability.IsBrownianLocalTime.ae_map_timeMeasure_eq_withDensity` and
  `TauCeti.Probability.IsBrownianLocalTime.of_map_timeMeasure_eq_withDensity`: a local time is a
  continuous density of the occupation measures, and conversely.
* `TauCeti.Probability.IsBrownianLocalTime.neg` and
  `TauCeti.Probability.IsBrownianLocalTime.smul`: the local times of `-B` and of the Brownian
  scaling `(√c)⁻¹ B (c t)`.
* `TauCeti.Probability.IsBrownianLocalTime.ae_eq_of_forall_mem_Icc_ne`: the local time at `a` is
  constant on every time interval on which a continuous path does not visit `a`.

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

/-- Let `P` be s-finite, and let `B` be a process with a local time which is measurable in the time
and the outcome together, up to a null set. Then `B` differs from a fixed level at almost every pair
of a time in `(0, T]` and an outcome. Hence the values of an integrand on the level set `{B = a}` do
not affect its stochastic integrals. -/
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

/-- The local time of `-B` at the level `a` is the local time of `B` at `-a`. -/
theorem neg (hL : IsBrownianLocalTime P B L) :
    IsBrownianLocalTime P (-B) fun t a ω ↦ L t (-a) ω where
  ae_continuous := by
    filter_upwards [hL.ae_continuous] with ω hω
    exact hω.comp (continuous_fst.prodMk continuous_snd.neg)
  ae_monotone := hL.ae_monotone.mono fun _ hω a ↦ hω (-a)
  ae_zero := hL.ae_zero.mono fun _ hω a ↦ hω (-a)
  ae_lintegral_eq := by
    filter_upwards [hL.ae_lintegral_eq] with ω hω t f hf
    rw [← lintegral_neg_eq_self fun a : ℝ ↦ f a * ENNReal.ofReal (L t (-a) ω)]
    simpa only [Pi.neg_apply, neg_neg] using hω t (fun a ↦ f (-a)) (hf.comp measurable_neg)

/-- **Brownian scaling of the local time.** For `c ≠ 0`, the process `(√c)⁻¹ B (c t)` has the local
time `(√c)⁻¹ L (c t) (√c a)`. -/
theorem smul (hL : IsBrownianLocalTime P B L) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianLocalTime P (fun t ω ↦ (√c)⁻¹ * B (c * t) ω)
      fun t a ω ↦ (√c)⁻¹ * L (c * t) (√c * a) ω where
  ae_continuous := by
    filter_upwards [hL.ae_continuous] with ω hω
    exact continuous_const.mul (hω.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)))
  ae_monotone := by
    filter_upwards [hL.ae_monotone] with ω hω a s t hst
    exact mul_le_mul_of_nonneg_left (hω _ (mul_le_mul_right hst c))
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  ae_zero := by
    filter_upwards [hL.ae_zero] with ω hω a
    rw [mul_zero, hω, mul_zero]
  ae_lintegral_eq := by
    have hc0 : 0 < √(c : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
    filter_upwards [hL.ae_lintegral_eq] with ω hω t f hf
    have hscale (g : ℝ → ℝ≥0∞) : ∫⁻ a, g (√c * a) = ENNReal.ofReal (√c)⁻¹ * ∫⁻ a, g a := by
      rw [← (measurableEmbedding_mulLeft₀ hc0.ne').lintegral_map,
        Real.map_volume_mul_left hc0.ne', lintegral_smul_measure, smul_eq_mul,
        abs_of_pos (inv_pos.2 hc0)]
    have hconst : ENNReal.ofReal (√c)⁻¹ * ENNReal.ofReal (√c)⁻¹ = (c : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ← mul_inv,
        Real.mul_self_sqrt c.coe_nonneg, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.1 hc0),
        ENNReal.ofReal_coe_nnreal]
    calc ∫⁻ s, f ((√c)⁻¹ * B (c * s) ω) ∂timeMeasure t
        = (c : ℝ≥0∞)⁻¹ * ∫⁻ s, f ((√c)⁻¹ * B s ω) ∂timeMeasure (c * t) :=
          lintegral_const_mul_timeMeasure hc t fun s ↦ f ((√c)⁻¹ * B s ω)
      _ = (c : ℝ≥0∞)⁻¹ * ∫⁻ a, f ((√c)⁻¹ * a) * ENNReal.ofReal (L (c * t) a ω) := by
          rw [hω (c * t) (fun a ↦ f ((√c)⁻¹ * a)) (hf.comp (measurable_const_mul _))]
      _ = ENNReal.ofReal (√c)⁻¹ * ∫⁻ a, f a * ENNReal.ofReal (L (c * t) (√c * a) ω) := by
          have h := hscale fun a ↦ f ((√c)⁻¹ * a) * ENNReal.ofReal (L (c * t) a ω)
          simp only [inv_mul_cancel_left₀ hc0.ne'] at h
          rw [h, ← mul_assoc, hconst]
      _ = ∫⁻ a, f a * ENNReal.ofReal ((√c)⁻¹ * L (c * t) (√c * a) ω) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun a ↦ ?_
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), mul_left_comm]

/-- The occupation formula for the indicator of a measurable set of levels. The paths need not be
measurable. -/
private theorem ae_lintegral_indicator_eq (hL : IsBrownianLocalTime P B L) :
    ∀ᵐ ω ∂P, ∀ t s, MeasurableSet s → ∫⁻ u, s.indicator 1 (B u ω) ∂timeMeasure t =
      volume.withDensity (fun a ↦ ENNReal.ofReal (L t a ω)) s := by
  filter_upwards [hL.ae_lintegral_eq] with ω hω t s hs
  rw [hω t _ (measurable_one.indicator hs), withDensity_apply _ hs, ← lintegral_indicator hs]
  exact lintegral_congr fun a ↦ by by_cases ha : a ∈ s <;> simp [ha]

/-- Almost every path of a process with a local time is almost everywhere measurable on every finite
horizon. This is forced by the occupation formula, which is stated with lower integrals. -/
theorem ae_aemeasurable (hL : IsBrownianLocalTime P B L) :
    ∀ᵐ ω ∂P, ∀ t, AEMeasurable (B · ω) (timeMeasure t) := by
  filter_upwards [hL.ae_lintegral_indicator_eq] with ω hω t
  refine NullMeasurable.aemeasurable fun s hs ↦
    nullMeasurableSet_of_measure_univ_le_lintegral_indicator_add (le_of_eq ?_)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (hω t s hs) (hω t sᶜ hs.compl)).symm
  rw [measure_add_measure_compl hs, ← hω t univ .univ]
  simp

/-- **The local time is the density of the occupation measure.** Almost surely, for all times `t`,
the image of Lebesgue measure on `(0, t]` under the path has the density `L t`. -/
theorem ae_map_timeMeasure_eq_withDensity (hL : IsBrownianLocalTime P B L) :
    ∀ᵐ ω ∂P, ∀ t, (timeMeasure t).map (B · ω) =
      volume.withDensity fun a ↦ ENNReal.ofReal (L t a ω) := by
  filter_upwards [hL.ae_lintegral_indicator_eq, hL.ae_aemeasurable] with ω hω hBω t
  ext s hs
  rw [← hω t s hs, ← lintegral_indicator_one hs,
    lintegral_map' (measurable_one.indicator hs).aemeasurable (hBω t)]

/-- **Recognizing a local time.** Let almost every path be almost everywhere measurable on every
finite horizon. A family `L` that is almost surely jointly continuous and nonnegative, and such that
`L t` is the density of the occupation measure on `(0, t]` for all `t`, is a local time. -/
theorem of_map_timeMeasure_eq_withDensity
    (hLc : ∀ᵐ ω ∂P, Continuous fun x : ℝ≥0 × ℝ ↦ L x.1 x.2 ω)
    (hL0 : ∀ᵐ ω ∂P, ∀ t a, 0 ≤ L t a ω)
    (hB : ∀ᵐ ω ∂P, ∀ t, AEMeasurable (B · ω) (timeMeasure t))
    (hL : ∀ᵐ ω ∂P, ∀ t, (timeMeasure t).map (B · ω) =
      volume.withDensity fun a ↦ ENNReal.ofReal (L t a ω)) :
    IsBrownianLocalTime P B L where
  ae_continuous := hLc
  ae_monotone := by
    filter_upwards [hLc, hL0, hB, hL] with ω hc h0 hBω hω a s t hst
    refine le_of_withDensity_ofReal_le (μ := volume) (hc.comp (Continuous.prodMk_right s))
      (hc.comp (Continuous.prodMk_right t)) (h0 t) ?_ a
    simp only [Function.comp_apply, ← hω]
    exact Measure.map_mono_of_aemeasurable (timeMeasure_mono hst) (hBω t)
  ae_zero := by
    filter_upwards [hLc, hL0, hL] with ω hc h0 hω a
    refine (h0 0 a).antisymm' ?_
    refine le_of_withDensity_ofReal_le (μ := volume) (hc.comp (Continuous.prodMk_right 0))
      (continuous_const (y := (0 : ℝ))) (fun _ ↦ le_rfl) ?_ a
    simp only [Function.comp_apply, ← hω]
    simp
  ae_lintegral_eq := by
    filter_upwards [hLc, hB, hL] with ω hc hBω hω t f hf
    have hm : Measurable fun a ↦ ENNReal.ofReal (L t a ω) :=
      (hc.comp (Continuous.prodMk_right t)).measurable.ennreal_ofReal
    rw [← lintegral_map' hf.aemeasurable (hBω t), hω t,
      lintegral_withDensity_eq_lintegral_mul _ hm hf]
    simp only [Pi.mul_apply, mul_comm]

/-- **The local time at `a` grows only when the path visits `a`.** For a process with almost surely
continuous paths, almost surely for all times `s ≤ t` and all levels `a`: if the path does not visit
`a` during `[s, t]`, then `L s a = L t a`. For `s = 0` this common value is zero, so the local time
vanishes at every level not visited by time `t`. -/
theorem ae_eq_of_forall_mem_Icc_ne (hL : IsBrownianLocalTime P B L)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∀ᵐ ω ∂P, ∀ s t a, s ≤ t → (∀ r ∈ Icc s t, B r ω ≠ a) → L s a ω = L t a ω := by
  filter_upwards [hL.ae_continuous, hL.ae_monotone, hL.ae_nonneg, hL.ae_lintegral_indicator_eq, hc]
    with ω hLc hmono h0 hocc hω s t a hst hne
  -- The levels visited during `[s, t]` form a closed set, so the path also avoids an open set `U`.
  set U : Set ℝ := ((B · ω) '' Icc s t)ᶜ
  have hU : IsOpen U := (isCompact_Icc.image hω).isClosed.isOpen_compl
  have haU : a ∈ U := by
    rintro ⟨r, hr, hra⟩
    exact hne r hr hra
  have hLt (t : ℝ≥0) : Continuous (L t · ω) := hLc.comp (Continuous.prodMk_right t)
  -- The time spent in `U` up to `t` is the time spent there up to `s`.
  have hocc' : ∫⁻ a in U, ENNReal.ofReal (L t a ω) = ∫⁻ a in U, ENNReal.ofReal (L s a ω) := by
    rw [← withDensity_apply _ hU.measurableSet, ← withDensity_apply _ hU.measurableSet,
      ← hocc t U hU.measurableSet, ← hocc s U hU.measurableSet, ← min_eq_left hst,
      ← timeMeasure_restrict_Iic, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioc_timeMeasure t] with r hr
    by_cases hrs : r ≤ s
    · simp [hrs]
    · have hrU : B r ω ∉ U := fun h ↦ h ⟨r, ⟨(not_le.1 hrs).le, hr.2⟩, rfl⟩
      simp [hrs, hrU]
  have hfin : ∫⁻ a in U, ENNReal.ofReal (L s a ω) ≠ ∞ := by
    rw [← withDensity_apply _ hU.measurableSet, ← hocc s U hU.measurableSet]
    refine ((lintegral_mono fun u ↦ indicator_le_self U 1 (B u ω)).trans_lt ?_).ne
    simp [timeMeasure_univ]
  have hae := ae_eq_of_ae_le_of_lintegral_le
    (ae_of_all _ fun a ↦ ENNReal.ofReal_le_ofReal (hmono a hst)) hfin
    (hLt t).measurable.ennreal_ofReal.aemeasurable hocc'.le
  have h := Measure.eqOn_open_of_ae_eq hae hU (ENNReal.continuous_ofReal.comp (hLt s)).continuousOn
    (ENNReal.continuous_ofReal.comp (hLt t)).continuousOn haU
  exact (ENNReal.ofReal_eq_ofReal_iff (h0 s a) (h0 t a)).1 h

/-- **Uniqueness of the local time.** Two local times of the same process agree almost surely, at
all times and levels simultaneously. -/
theorem ae_eq (hL : IsBrownianLocalTime P B L) (hL' : IsBrownianLocalTime P B L') :
    ∀ᵐ ω ∂P, ∀ t a, L t a ω = L' t a ω := by
  filter_upwards [hL.ae_continuous, hL'.ae_continuous, hL.ae_nonneg, hL'.ae_nonneg,
    hL.ae_lintegral_indicator_eq, hL'.ae_lintegral_indicator_eq] with ω hc hc' h0 h0' ho ho' t a
  have hdens : (volume.withDensity fun a ↦ ENNReal.ofReal (L t a ω)) =
      volume.withDensity fun a ↦ ENNReal.ofReal (L' t a ω) := by
    ext s hs
    rw [← ho t s hs, ho' t s hs]
  have hct : Continuous (L t · ω) := hc.comp (Continuous.prodMk_right t)
  have hct' : Continuous (L' t · ω) := hc'.comp (Continuous.prodMk_right t)
  exact congrFun (continuous_eq_of_withDensity_ofReal_eq hct hct' (h0 t) (h0' t) hdens) a

end IsBrownianLocalTime

end TauCeti.Probability
