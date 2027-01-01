/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall

/-!
# `Lᵖ` seminorms on all balls of one radius

For a translation-invariant measure `μ` on a second-countable seminormed additive group, the balls
`B(y, r)` of a fixed radius cover every point equally often when `y` runs over the whole space, so
that

`∫⁻ y, ∫⁻ x in B(y, r), G x ∂μ ∂μ = μ (B(0, r)) * ∫⁻ x, G x ∂μ`.

This identity holds for every `r` and `G`, with values in `ℝ≥0∞`. Applied to `G = ‖g‖ₑ ^ p` with
`0 < p < ∞`, it says that the `p`-th powers of the `Lᵖ` seminorms of `g` on the balls of radius `r`
integrate to `μ (B(0, r))` times the `p`-th power of its `Lᵖ` seminorm.

If moreover `r > 0`, `μ` is positive on open sets and `μ (B(0, r))` is finite, as for an additive
Haar measure on a proper group, then one may divide by `μ (B(0, r))`. A local estimate
`‖g‖_{Lᵖ(B(y, r))} ≤ ‖h‖_{Lᵖ(B(y, R))}` holding at (almost) every centre `y` thus becomes the global
estimate

`‖g‖_{Lᵖ} ≤ (μ (B(0, R)) / μ (B(0, r))) ^ (1 / p) ‖h‖_{Lᵖ}`

for every `0 ≤ p ≤ ∞`, where the factor is one for `p = 0` and `p = ∞`.

Now let `μ` be an additive Haar measure on a real normed space of finite dimension `d`. For `κ > 0`
the volume ratio for `R = κ r` is `κ ^ d`. If `κ ≥ 1` and `1 ≤ p ≤ ∞`, local estimates of the form
`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(y, κ r))}` at almost every centre
give `‖g‖_{Lᵖ} ≤ 2 κ ^ d (c₁ ‖f₁‖_{Lᵖ} + c₂ ‖f₂‖_{Lᵖ})`, with a constant independent of `r`.

On the same balls, Hölder's inequality compares the `L^q` and `Lᵖ` seminorms for `1 ≤ q ≤ p ≤ ∞`:
`μ (B(x, r)) ^ (1 / p - 1 / q) ‖f‖_{L^q(B(x, c r))} ≤ c ^ d ‖f‖_{Lᵖ(B(x, c r))}` for `c ≥ 1`, with
both sides scaling in the same way under dilations.

This is how interior estimates on balls with constants independent of the centre, such as the
Calderón–Zygmund estimates for elliptic equations, pass to estimates on the whole space. It
replaces a covering of the space by balls with bounded overlap: averaging over all centres is an
exact form of the bounded-overlap count.

## Main declarations

* `TauCeti.lintegral_setLIntegral_ball`: the identity above, also for two different measures, only
  the outer one translation invariant.
* `TauCeti.lintegral_eLpNorm_restrict_ball_rpow`: its form for `Lᵖ` seminorms with `0 < p < ∞`,
  for the same measures and for any function, measurable or not.
* `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le`: local estimates on balls of one radius give
  a global estimate, for every `0 ≤ p ≤ ∞` and the `Lᵖ` seminorms of any two measures.
* `TauCeti.lintegral_rpow_le_of_ae_setLAverage_rpow_le`: the same for local reverse Hölder
  inequalities, whose right-hand side is a power of a mean rather than a mean.
* `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`: the same, for `1 ≤ p ≤ ∞`, for local
  estimates by two functions on concentric balls of radii `r` and `κ r`, with the explicit constant
  `2 κ ^ d`.
* `TauCeti.lpNorm_le_of_ae_lpNorm_restrict_ball_le_add`: its case `κ = 2` for `lpNorm`, with the
  constant `2 ^ (d + 1)`.
* `TauCeti.eLpNorm_restrict_le_of_ae_ball_inter_nonempty`: the local form of
  `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`, an estimate on a set `V` from local
  estimates on the balls meeting `V`, whose enlargements lie in a set `T`.
* `TauCeti.eLpNorm_le_of_forall_eLpNorm_restrict_ball_le`: estimates on the balls `B(x₀, R/2)`
  whose error term carries a factor `μ (B(x₀, R)) ^ e` with `e < 0`, which vanishes as `R → ∞` if
  `μ` has infinite total mass, give a global estimate without that term.
* `MeasureTheory.Measure.measure_ball_rpow_mul_eLpNorm_restrict_ball_le`: Hölder's
  inequality on a ball, scaled by the volume of a concentric smaller ball.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module TopologicalSpace
open scoped ENNReal NNReal Topology

section Average

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableAdd E] {F : Type*} [TopologicalSpace F] [ENorm F] {p : ℝ≥0∞}

/-- Let `ν` be a translation-invariant measure on a second-countable seminormed group, and `μ` any
measure. Integrating the `μ`-integrals of `G` over the balls `B(y, r)` against `ν (dy)` gives
`ν (B(0, r))` times the integral of `G`. No measurability of `G` is assumed. This is
`MeasureTheory.lintegral_measure_ball` for the measure with density `G`. -/
theorem lintegral_setLIntegral_ball [SecondCountableTopology E] (ν μ : Measure E)
    [ν.IsAddLeftInvariant] (G : E → ℝ≥0∞) (r : ℝ) :
    ∫⁻ y, ∫⁻ x in ball y r, G x ∂μ ∂ν = ν (ball (0 : E) r) * ∫⁻ x, G x ∂μ := by
  simpa only [withDensity_apply _ measurableSet_ball, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using lintegral_measure_ball ν (μ.withDensity G) r

omit [MeasurableAdd E] in
/-- The integral over the ball `B(y, r)` depends measurably on `y`, for any integrand. -/
private theorem measurable_setLIntegral_ball {μ : Measure E} (G : E → ℝ≥0∞) (r : ℝ) :
    Measurable fun y => ∫⁻ x in ball y r, G x ∂μ := by
  simpa only [eball_ofReal, withDensity_apply _ measurableSet_ball] using
    (Measure.lowerSemicontinuous_measure_eball (μ.withDensity G) (.ofReal r)).measurable

omit [ENorm F] in
/-- If every point lies in one of countably many measurable sets, a function that is almost
everywhere strongly measurable on each of them is so on the whole space. Unlike
`aestronglyMeasurable_iUnion_iff`, this holds for any topological codomain. -/
private theorem aestronglyMeasurable_of_forall_restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → F} {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (hcov : ∀ x, ∃ n, x ∈ A n) (hg : ∀ n, AEStronglyMeasurable g (μ.restrict (A n))) :
    AEStronglyMeasurable g μ := by
  classical
  refine ⟨fun x => (hg (Nat.find (hcov x))).mk g x,
    (stronglyMeasurable_uncurry_of_countable fun n => (hg n).stronglyMeasurable_mk).comp_measurable
      ((measurable_find hcov hA).prodMk measurable_id), ?_⟩
  filter_upwards [ae_all_iff.2 fun n => (ae_restrict_iff' (hA n)).1 (hg n).ae_eq_mk] with x hx
  exact hx _ (Nat.find_spec (hcov x))

variable [SecondCountableTopology E]

omit [OpensMeasurableSpace E] in
/-- A nonzero translation-invariant measure on a second-countable seminormed group is positive on
nonempty open sets. -/
private theorem isOpenPosMeasure_of_ne_zero {ν : Measure E} [ν.IsAddLeftInvariant] (hν : ν ≠ 0) :
    ν.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h => hν <| Measure.measure_univ_eq_zero.1 <|
    measure_null_of_locally_null _ fun y _ => ?_⟩
  refine ⟨(fun z => (x - y) + z) ⁻¹' U, mem_nhdsWithin_of_mem_nhds
    ((hU.preimage (continuous_const_vadd (x - y))).mem_nhds (by simpa using hx)), ?_⟩
  rw [measure_preimage_add, h]

/-- Let `ν` be a translation-invariant measure on a second-countable seminormed group, `μ` any
measure and `0 < p < ∞`. The `p`-th powers of the `Lᵖ(μ)` seminorms of `g` on the balls `B(y, r)`
integrate, against `ν (dy)`, to `ν (B(0, r))` times the `p`-th power of the `Lᵖ(μ)` seminorm of `g`.
No measurability of `g` is assumed: the `Lᵖ` seminorm of a function that is not almost everywhere
strongly measurable is `∞`. -/
theorem lintegral_eLpNorm_restrict_ball_rpow (ν μ : Measure E) [ν.IsAddLeftInvariant] (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (g : E → F) (r : ℝ) :
    ∫⁻ y, eLpNorm g p (μ.restrict (ball y r)) ^ p.toReal ∂ν =
      ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal := by
  by_cases hg : AEStronglyMeasurable g μ
  · simp_rw [eLpNorm_eq_eLpNorm' hp0 hp hg.restrict, eLpNorm_eq_eLpNorm' hp0 hp hg,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]
    exact lintegral_setLIntegral_ball ν μ _ r
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr, ENNReal.toReal_pos hp0 hp]
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have hr' : 0 < r / 2 := half_pos hr
  have := isOpenPosMeasure_of_ne_zero hν
  -- On some ball `B` of radius `r / 2` the function is not measurable, so its seminorm is infinite
  -- on `B(y, r)` for every `y` in `B`.
  obtain ⟨n, hn⟩ : ∃ n, ¬ AEStronglyMeasurable g (μ.restrict (ball (denseSeq E n) (r / 2))) := by
    by_contra! h
    refine hg
      (aestronglyMeasurable_of_forall_restrict (fun n => measurableSet_ball) (fun x => ?_) h)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_dist_lt x hr'
    exact ⟨n, hn⟩
  have htop (κ : Measure E) (h : μ.restrict (ball (denseSeq E n) (r / 2)) ≤ κ) :
      eLpNorm g p κ ^ p.toReal = ∞ := by
    rw [eLpNorm_of_not_aestronglyMeasurable fun h' => hn (h'.mono_measure h),
      ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]
  rw [htop μ Measure.restrict_le_self, ENNReal.mul_top (measure_ball_pos ν 0 hr).ne', eq_top_iff,
    ← ENNReal.top_mul (measure_ball_pos ν (denseSeq E n) hr').ne', ← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_ball fun y hy => ?_).trans
    (setLIntegral_le_lintegral _ _)
  refine (htop _ (Measure.restrict_mono (ball_subset_ball' ?_) le_rfl)).ge
  linarith [mem_ball'.1 hy]

variable {ν μ μ' : Measure E} [ν.IsAddLeftInvariant] [ν.IsOpenPosMeasure]

omit [MeasurableAdd E] [ν.IsAddLeftInvariant] in
/-- Let `ν` be positive on nonempty open sets, `p = 0` or `p = ∞`, and `0 < r`. If the `Lᵖ(μ)`
seminorms of `g` on the balls `B(y, r)` with `ν`-almost every centre `y` are at most `C`, so is its
seminorm on the whole space. Here no bounded-overlap count is needed. -/
private theorem eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_const (hp : p = 0 ∨ p = ∞) {g : E → F}
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hle : ∀ᵐ y ∂ν, eLpNorm g p (μ.restrict (ball y r)) ≤ C) :
    eLpNorm g p μ ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- The good centres are dense, so countably many of the balls cover the space.
  obtain ⟨e, he⟩ : ∃ e : ℕ → E, (∀ n, eLpNorm g p (μ.restrict (ball (e n) r)) ≤ C) ∧
      ∀ x, ∃ n, x ∈ ball (e n) r := by
    have hd := Measure.dense_of_ae hle
    have := hd.nonempty.to_subtype
    exact ⟨_, fun n => (denseSeq {y | eLpNorm g p (μ.restrict (ball y r)) ≤ C} n).property, fun x =>
      (hd.denseRange_subtypeVal.comp (denseRange_denseSeq _)
        continuous_subtypeVal).exists_dist_lt x hr⟩
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_forall_restrict
    (fun n => measurableSet_ball) he.2 fun n =>
      aestronglyMeasurable_of_eLpNorm_ne_top ((he.1 n).trans_lt hC.lt_top).ne
  rcases hp with rfl | rfl
  · simp [eLpNorm_exponent_zero hg]
  rw [eLpNorm_exponent_top hg]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_ball).1
    (ae_le_eLpNormEssSup (f := g) (μ := μ.restrict (ball (e n) r)))] with x hx
  obtain ⟨n, hn⟩ := he.2 x
  exact (hx n hn).trans (eLpNormEssSup_le_eLpNorm_top.trans (he.1 n))

/-- **Global estimates from local ones on balls of one radius.** Let `ν` be a translation-invariant
measure on a second-countable seminormed group that is positive on open balls, for instance a Haar
measure on a proper normed group, and let `μ` and `μ'` be any measures. If `0 < r`,
`ν (B(0, r)) < ∞` and, for `ν`-almost every centre `y`, the `Lᵖ(μ)` seminorm of `g` on `B(y, r)` is
at most the `Lᵖ(μ')` seminorm of `h` on `B(y, R)`, then

`‖g‖_{Lᵖ(μ)} ≤ (ν (B(0, R)) / ν (B(0, r))) ^ (1 / p) ‖h‖_{Lᵖ(μ')}`,

where the factor is one for `p = ∞`. Neither `g` nor `h` is assumed measurable. -/
theorem eLpNorm_le_of_ae_eLpNorm_restrict_ball_le {G : Type*} [TopologicalSpace G] [ENorm G]
    {g : E → F} {h : E → G} {r R : ℝ} (hr : 0 < r) (hrtop : ν (ball (0 : E) r) ≠ ∞)
    (hle : ∀ᵐ y ∂ν, eLpNorm g p (μ.restrict (ball y r)) ≤ eLpNorm h p (μ'.restrict (ball y R))) :
    eLpNorm g p μ ≤ (ν (ball (0 : E) R) / ν (ball (0 : E) r)) ^ p.toReal⁻¹ * eLpNorm h p μ' := by
  by_cases hp' : p = 0 ∨ p = ∞
  · have hp1 : p.toReal⁻¹ = 0 := by rcases hp' with rfl | rfl <;> simp
    rw [hp1, ENNReal.rpow_zero, one_mul]
    exact eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_const hp' hr
      (hle.mono fun y hy => hy.trans (eLpNorm_mono_measure h Measure.restrict_le_self))
  obtain ⟨hp0, hp⟩ := not_or.1 hp'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hr0 : ν (ball (0 : E) r) ≠ 0 := (measure_ball_pos ν 0 hr).ne'
  -- Integrate the `p`-th power of the local estimate over all centres.
  have hint : ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal ≤
      ν (ball (0 : E) R) * eLpNorm h p μ' ^ p.toReal := by
    rw [← lintegral_eLpNorm_restrict_ball_rpow ν μ hp0 hp,
      ← lintegral_eLpNorm_restrict_ball_rpow ν μ' hp0 hp]
    exact lintegral_mono_ae (hle.mono fun y hy => ENNReal.rpow_le_rpow hy hq.le)
  have hdiv : eLpNorm g p μ ^ p.toReal ≤
      ν (ball (0 : E) R) / ν (ball (0 : E) r) * eLpNorm h p μ' ^ p.toReal := by
    calc eLpNorm g p μ ^ p.toReal
        = (ν (ball (0 : E) r))⁻¹ * (ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
      _ ≤ (ν (ball (0 : E) r))⁻¹ * (ν (ball (0 : E) R) * eLpNorm h p μ' ^ p.toReal) := by
          gcongr
      _ = _ := by rw [ENNReal.div_eq_inv_mul, mul_assoc]
  calc eLpNorm g p μ = (eLpNorm g p μ ^ p.toReal) ^ p.toReal⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
    _ ≤ (ν (ball (0 : E) R) / ν (ball (0 : E) r) * eLpNorm h p μ' ^ p.toReal) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow hdiv (inv_nonneg.2 hq.le)
    _ = (ν (ball (0 : E) R) / ν (ball (0 : E) r)) ^ p.toReal⁻¹ * eLpNorm h p μ' := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

omit [ν.IsAddLeftInvariant] [ν.IsOpenPosMeasure] in
/-- **Global estimates from local reverse Hölder inequalities on balls of one radius.** Let `μ` be a
translation-invariant measure on a second-countable seminormed group, let `0 < t ≤ p`, `0 < r` and
`μ (B(0, r)) < ∞`, and let `g`, `k` be nonnegative functions such that at `μ`-almost every
centre `y`

`⨍_{B(y, r/2)} g^p ≤ C ((⨍_{B(y, r)} g^t)^(p/t) + ⨍_{B(y, r)} k^p)`.

Then `∫ g^p ≤ C (μ (B(0, r))^(1 - p/t) (∫ g^t)^(p/t) + ∫ k^p)`. This turns the local higher
integrability given by Gehring's lemma into a global estimate. No measurability of `g` or `k` is
assumed. -/
theorem lintegral_rpow_le_of_ae_setLAverage_rpow_le [μ.IsAddLeftInvariant]
    {g k : E → ℝ≥0∞} {t p r : ℝ} (ht : 0 < t) (htp : t ≤ p) (hr : 0 < r)
    (hrtop : μ (ball (0 : E) r) ≠ ∞) {C : ℝ≥0}
    (hloc : ∀ᵐ y ∂μ, ⨍⁻ x in ball y (r / 2), g x ^ p ∂μ ≤
      C * ((⨍⁻ x in ball y r, g x ^ t ∂μ) ^ (p / t) + ⨍⁻ x in ball y r, k x ^ p ∂μ)) :
    ∫⁻ x, g x ^ p ∂μ ≤
      C * ((μ (ball (0 : E) r))⁻¹ ^ (p / t - 1) * (∫⁻ x, g x ^ t ∂μ) ^ (p / t) +
        ∫⁻ x, k x ^ p ∂μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := isOpenPosMeasure_of_ne_zero hμ
  set m := μ (ball (0 : E) (r / 2))
  set M := μ (ball (0 : E) r)
  set G := ∫⁻ x, g x ^ t ∂μ
  set e := p / t - 1 with he_def
  have he : 0 ≤ e := by rw [he_def, sub_nonneg, le_div_iff₀ ht]; linarith
  have hpt : p / t = e + 1 := by rw [he_def]; ring
  have hmtop : m ≠ ∞ := measure_ne_top_of_subset (ball_subset_ball (half_le_self hr.le)) hrtop
  have hMM : M * M⁻¹ = 1 := ENNReal.mul_inv_cancel (measure_ball_pos μ 0 hr).ne' hrtop
  -- On each ball, write the means as integrals and split `(⨍ g^t)^(p/t)` as
  -- `(⨍ g^t)^e · ⨍ g^t`, the first factor bounded through `G`. What remains is linear in `g^t`
  -- and in `k^p`, so it integrates over the centres.
  have hloc' : ∀ᵐ y ∂μ, ∫⁻ x in ball y (r / 2), g x ^ p ∂μ ≤
      m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
        M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := hloc.mono fun y hy => by
    have hball (s : ℝ) : μ (ball y s) = μ (ball 0 s) := by
      rw [← measure_preimage_add μ y, preimage_add_left_ball, neg_add_cancel]
    calc ∫⁻ x in ball y (r / 2), g x ^ p ∂μ = m * ⨍⁻ x in ball y (r / 2), g x ^ p ∂μ := by
          rw [← measure_mul_setLAverage _ (by rwa [hball]), hball]
      _ ≤ m * (C * ((⨍⁻ x in ball y r, g x ^ t ∂μ) ^ (p / t) + ⨍⁻ x in ball y r, k x ^ p ∂μ)) :=
          mul_le_mul_of_nonneg_left hy zero_le
      _ = m * C * ((M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) ^ e *
            (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) + M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := by
          rw [setLAverage_eq, setLAverage_eq, hball, hpt,
            ENNReal.rpow_add_of_nonneg _ _ he zero_le_one, ENNReal.rpow_one,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
      _ ≤ m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
            M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := by gcongr; exact setLIntegral_le_lintegral _ _
  -- Integrate over all centres `y` and cancel `m`.
  have key : m * ∫⁻ x, g x ^ p ∂μ ≤ m * (C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ)) :=
    calc m * ∫⁻ x, g x ^ p ∂μ = ∫⁻ y, ∫⁻ x in ball y (r / 2), g x ^ p ∂μ ∂μ :=
          (lintegral_setLIntegral_ball μ μ _ _).symm
      _ ≤ ∫⁻ y, m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
            M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) ∂μ := lintegral_mono_ae hloc'
      _ = m * C * ((M⁻¹ * G) ^ e * G * (M * M⁻¹) + (M * M⁻¹) * ∫⁻ x, k x ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hmtop ENNReal.coe_ne_top),
            lintegral_add_left (((measurable_setLIntegral_ball _ r).const_mul _).const_mul _),
            lintegral_const_mul _ ((measurable_setLIntegral_ball _ r).const_mul _),
            lintegral_const_mul _ (measurable_setLIntegral_ball _ r),
            lintegral_const_mul _ (measurable_setLIntegral_ball _ r), lintegral_setLIntegral_ball,
            lintegral_setLIntegral_ball]
          ring
      _ = m * (C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ)) := by rw [hMM]; ring
  calc ∫⁻ x, g x ^ p ∂μ ≤ C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ) :=
        (ENNReal.mul_le_mul_iff_right (measure_ball_pos μ 0 (by positivity)).ne' hmtop).1 key
    _ = C * (M⁻¹ ^ e * G ^ (p / t) + ∫⁻ x, k x ^ p ∂μ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ he, hpt, ENNReal.rpow_add_of_nonneg _ _ he zero_le_one,
          ENNReal.rpow_one, mul_assoc]

end Average

section InfiniteMeasure

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} {F : Type*}
  [TopologicalSpace F] [PseudoMetrizableSpace F] [ENorm F] {p : ℝ≥0∞}

/-- **From balls around a point to the whole space.** Let `μ` be a measure of infinite total mass on
a pseudometric space, for instance a Haar measure on a noncompact proper normed group, let `x₀` be
a point, `e < 0`, and `B, C < ∞`. If for every `R > 0` the `Lᵖ` seminorm of `g` on `B(x₀, R/2)` is
at most `C (A + μ (B(x₀, R)) ^ e B)`, then `‖g‖_{Lᵖ} ≤ C A`. No measurability of `g` is assumed. -/
theorem eLpNorm_le_of_forall_eLpNorm_restrict_ball_le (hμ : μ Set.univ = ∞) (x₀ : E) {g : E → F}
    {e : ℝ} (he : e < 0) {A B C : ℝ≥0∞} (hB : B ≠ ∞) (hC : C ≠ ∞)
    (h : ∀ R : ℝ, 0 < R → eLpNorm g p (μ.restrict (ball x₀ (R / 2))) ≤
      C * (A + μ (ball x₀ R) ^ e * B)) :
    eLpNorm g p μ ≤ C * A := by
  -- The factor `μ (B(x₀, R)) ^ e` tends to zero as `R → ∞`, and the seminorm of `g` is the supremum
  -- of its seminorms on the balls `B(x₀, k + 1)`.
  have hunion {c : ℝ} (hc : 0 < c) : (⋃ k : ℕ, ball x₀ (c * ((k : ℝ) + 1))) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x x₀ / c)
    exact ⟨k, mem_ball.2 (by linarith [(div_lt_iff₀' hc).1 hk])⟩
  have hmono {c : ℝ} (hc : 0 < c) : Monotone fun k : ℕ => ball x₀ (c * ((k : ℝ) + 1)) :=
    fun k l hkl => ball_subset_ball (by gcongr)
  have hV : Tendsto (fun k : ℕ => μ (ball x₀ (2 * ((k : ℝ) + 1))) ^ e) atTop (𝓝 0) := by
    have hvol := tendsto_measure_iUnion_atTop (μ := μ) (hmono two_pos)
    rw [hunion two_pos, hμ] at hvol
    have h := (ENNReal.continuous_rpow_const (y := e)).tendsto ∞ |>.comp hvol
    rwa [Function.comp_def, ENNReal.top_rpow_of_neg he] at h
  have hlim : Tendsto (fun k : ℕ => C * (A + μ (ball x₀ (2 * ((k : ℝ) + 1))) ^ e * B))
      atTop (𝓝 (C * A)) := by
    have h := ENNReal.Tendsto.const_mul (a := C) ((tendsto_const_nhds (x := A)).add
      (ENNReal.Tendsto.mul_const hV (Or.inr hB))) (Or.inr hC)
    simpa only [zero_mul, add_zero] using h
  rw [← Measure.restrict_univ (μ := μ), ← hunion one_pos,
    eLpNorm_restrict_iUnion_of_directed g (hmono one_pos).directed_le]
  -- The seminorm on a ball is at most those on the larger balls, whose bounds tend to `C A`.
  refine iSup_le fun k => ge_of_tendsto hlim ((eventually_ge_atTop k).mono fun l hl => ?_)
  have hl' := h (2 * ((l : ℝ) + 1)) (by positivity)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hl'
  exact (eLpNorm_mono_measure g (Measure.restrict_mono_set μ
    ((hmono one_pos hl).trans_eq (by simp only [one_mul])))).trans hl'

end InfiniteMeasure

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ≥0∞}

/-- **Hölder's inequality on a ball, scaled by the volume of a smaller ball.** Let `μ` be an
additive Haar measure on a finite-dimensional real normed space `E`. For `1 ≤ q ≤ p`, `1 ≤ c`, a
real number `r` and any function `f`,

`μ (B(x, r)) ^ (1 / p - 1 / q) ‖f‖_{L^q(B(x, c r))} ≤ c ^ dim E ‖f‖_{Lᵖ(B(x, c r))}`.

The factor `μ (B(x, r)) ^ (1 / p - 1 / q)` makes both sides scale in the same way under dilations,
so the constant does not depend on `r`. Unlike `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`,
which has real exponents and the real volume factor of a single ball, the exponents here are
extended, `p = ∞` included, and the constant is the dilation factor `c ^ dim E`. -/
theorem _root_.MeasureTheory.Measure.measure_ball_rpow_mul_eLpNorm_restrict_ball_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {c : ℝ} (hc : 1 ≤ c) (x : E) (r : ℝ)
    (f : E → ε) :
    μ (ball x r) ^ (p.toReal⁻¹ - q.toReal⁻¹) * eLpNorm f q (μ.restrict (ball x (c * r))) ≤
      ENNReal.ofReal c ^ finrank ℝ E * eLpNorm f p (μ.restrict (ball x (c * r))) := by
  -- The balls are empty for `r ≤ 0`.
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hc) hr)]
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set V := μ (ball x (c * r))
  have hball : μ (ball x r) ^ (p.toReal⁻¹ - q.toReal⁻¹) ≤
      ENNReal.ofReal c ^ finrank ℝ E * V ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
    simpa only [mul_div_cancel_left₀ r hc0.ne'] using
      μ.addHaar_ball_div_rpow_le x x (mul_pos hc0 hr) hc (e := p.toReal⁻¹ - q.toReal⁻¹)
        (by linarith [ENNReal.toReal_inv_sub_toReal_inv_le_one hq p])
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
    (μ := μ.restrict (ball x (c * r))) hqp (zero_lt_one.trans_le hq)
  rw [Measure.restrict_apply_univ, one_div, one_div] at hHolder
  calc _ ≤ ENNReal.ofReal c ^ finrank ℝ E * V ^ (p.toReal⁻¹ - q.toReal⁻¹) *
          (eLpNorm f p (μ.restrict (ball x (c * r))) * V ^ (q.toReal⁻¹ - p.toReal⁻¹)) :=
        mul_le_mul' hball hHolder
    _ = ENNReal.ofReal c ^ finrank ℝ E * eLpNorm f p (μ.restrict (ball x (c * r))) *
          V ^ (p.toReal⁻¹ - q.toReal⁻¹ + (q.toReal⁻¹ - p.toReal⁻¹)) := by
        rw [ENNReal.rpow_add _ _ (measure_ball_pos μ x (mul_pos hc0 hr)).ne' measure_ball_lt_top.ne]
        ring
    _ = _ := by rw [sub_add_sub_cancel, sub_self, ENNReal.rpow_zero, mul_one]

/-- A constant multiple `x ↦ c * ‖f x‖ₑ` of the extended norm of `f` is almost everywhere strongly
measurable, with seminorm `c * eLpNorm f p μ`, if `f` is or if `c = 0`. -/
private theorem aestronglyMeasurable_and_eLpNorm_const_mul_eNorm {α G : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace G] [ContinuousENorm G] {f : α → G} {c : ℝ≥0∞}
    (h : c = 0 ∨ AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => c * ‖f x‖ₑ) μ ∧
      eLpNorm (fun x => c * ‖f x‖ₑ) p μ = c * eLpNorm f p μ := by
  rcases h with rfl | h
  · simpa using aestronglyMeasurable_const
  · exact ⟨(h.eNorm.const_mul c).aestronglyMeasurable, by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [eLpNorm_exponent_zero h,
          eLpNorm_exponent_zero (h.eNorm.const_mul c).aestronglyMeasurable]
      · rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp), eLpNorm_eNorm _ h]⟩

variable {ν μ μ' : Measure E} [ν.IsAddHaarMeasure] {F G₁ G₂ : Type*} [TopologicalSpace F] [ENorm F]
  [TopologicalSpace G₁] [ContinuousENorm G₁] [TopologicalSpace G₂] [ContinuousENorm G₂]

/-- **Global estimates from local ones by two functions on concentric balls.** Let `ν` be an
additive Haar measure on a finite-dimensional real normed space `E`, let `μ` and `μ'` be any
measures, for instance `ν` itself, and let `1 ≤ p ≤ ∞`, `1 ≤ κ` and `0 < r`. If, at `ν`-almost every
centre `y`,

`‖g‖_{Lᵖ(μ, B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(μ', B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(μ', B(y, κ r))}`,

then `‖g‖_{Lᵖ(μ)} ≤ 2 κ ^ dim E (c₁ ‖f₁‖_{Lᵖ(μ')} + c₂ ‖f₂‖_{Lᵖ(μ')})`. The constant does not depend
on `r`. Neither measurability nor integrability is assumed: the seminorms may be infinite. The
constants enter only through `ENNReal.ofReal`, so a negative constant acts as `0`. -/
theorem eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add (hp1 : 1 ≤ p) {g : E → F}
    {f₁ : E → G₁} {f₂ : E → G₂} {c₁ c₂ κ r : ℝ} (hκ : 1 ≤ κ) (hr : 0 < r)
    (hle : ∀ᵐ y ∂ν, eLpNorm g p (μ.restrict (ball y r)) ≤
      ENNReal.ofReal c₁ * eLpNorm f₁ p (μ'.restrict (ball y (κ * r))) +
        ENNReal.ofReal c₂ * eLpNorm f₂ p (μ'.restrict (ball y (κ * r)))) :
    eLpNorm g p μ ≤ 2 * ENNReal.ofReal κ ^ finrank ℝ E *
      (ENNReal.ofReal c₁ * eLpNorm f₁ p μ' + ENNReal.ofReal c₂ * eLpNorm f₂ p μ') := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hκ0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hκ)).ne'
  -- A nonzero multiple of a non-measurable function makes the right-hand side infinite.
  by_cases hf₁ : ENNReal.ofReal c₁ = 0 ∨ AEStronglyMeasurable f₁ μ'
  swap
  · obtain ⟨hc, hf⟩ := not_or.1 hf₁
    simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hc, ENNReal.mul_top, hκ0]
  by_cases hf₂ : ENNReal.ofReal c₂ = 0 ∨ AEStronglyMeasurable f₂ μ'
  swap
  · obtain ⟨hc, hf⟩ := not_or.1 hf₂
    simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hc, ENNReal.mul_top, hκ0]
  -- Both terms of each local bound are dominated by the local seminorm of one function.
  set h₁ : E → ℝ≥0∞ := fun x => ENNReal.ofReal c₁ * ‖f₁ x‖ₑ
  set h₂ : E → ℝ≥0∞ := fun x => ENNReal.ofReal c₂ * ‖f₂ x‖ₑ
  have hlocal : ∀ᵐ y ∂ν, eLpNorm g p (μ.restrict (ball y r)) ≤
      eLpNorm (fun x => 2 * (h₁ + h₂) x) p (μ'.restrict (ball y (κ * r))) :=
    hle.mono fun y hy => by
      obtain ⟨m₁, e₁⟩ := aestronglyMeasurable_and_eLpNorm_const_mul_eNorm
        (μ := μ'.restrict (ball y (κ * r))) (hf₁.imp_right (·.restrict))
      obtain ⟨m₂, e₂⟩ := aestronglyMeasurable_and_eLpNorm_const_mul_eNorm
        (μ := μ'.restrict (ball y (κ * r))) (hf₂.imp_right (·.restrict))
      rw [eLpNorm_const_mul_ennreal_of_pos hp0, two_mul]
      rw [← e₁, ← e₂] at hy
      exact hy.trans (add_le_add (eLpNorm_mono_eNorm m₁ fun x => by simp [h₁])
        (eLpNorm_mono_eNorm m₂ fun x => by simp [h₂]))
  -- Average the local estimates; the volume ratio of the two balls is `κ ^ dim E`.
  have hglobal := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le hr measure_ball_lt_top.ne hlocal
  rw [Measure.addHaar_ball_mul_of_pos ν 0 (zero_lt_one.trans_le hκ),
    ENNReal.mul_div_cancel_right (measure_ball_pos ν 0 hr).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_pow (zero_le_one.trans hκ), eLpNorm_const_mul_ennreal_of_pos hp0] at hglobal
  have hp1' : p.toReal⁻¹ ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp1)
  refine hglobal.trans ?_
  rw [← (aestronglyMeasurable_and_eLpNorm_const_mul_eNorm hf₁).2,
    ← (aestronglyMeasurable_and_eLpNorm_const_mul_eNorm hf₂).2]
  calc (ENNReal.ofReal κ ^ finrank ℝ E) ^ p.toReal⁻¹ * (2 * eLpNorm (h₁ + h₂) p μ')
      ≤ ENNReal.ofReal κ ^ finrank ℝ E * (2 * (eLpNorm h₁ p μ' + eLpNorm h₂ p μ')) := by
        gcongr
        · exact ENNReal.rpow_le_self_of_one_le (one_le_pow₀ (ENNReal.one_le_ofReal.2 hκ)) hp1'
        · exact eLpNorm_add_le hp1
    _ = _ := by ring

/-- **Estimates on a set from local ones on the balls meeting it.** Let `ν` be an additive Haar
measure on a finite-dimensional real normed space `E`, let `μ` be any measure, for instance `ν`
itself, let `1 ≤ p ≤ ∞`, `1 ≤ κ` and `0 < r`, and let `V` and `T` be any sets. If, for `ν`-almost
every centre `y` whose ball `B(y, r)` meets `V`, `B(y, κ r) ⊆ T` and

`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(y, κ r))}`,

then `‖g‖_{Lᵖ(V)} ≤ 2 κ ^ dim E (c₁ ‖f₁‖_{Lᵖ(T)} + c₂ ‖f₂‖_{Lᵖ(T)})`, with all seminorms those of
`μ`. Nothing is assumed on the balls that miss `V`, and no set or function is assumed measurable.
This is `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add` for the restrictions of `μ` to `V`
and to `T`. -/
theorem eLpNorm_restrict_le_of_ae_ball_inter_nonempty (hp1 : 1 ≤ p) {V T : Set E} {g : E → F}
    {f₁ : E → G₁} {f₂ : E → G₂} {c₁ c₂ κ r : ℝ} (hκ : 1 ≤ κ) (hr : 0 < r)
    (hle : ∀ᵐ y ∂ν, (ball y r ∩ V).Nonempty → ball y (κ * r) ⊆ T ∧
      eLpNorm g p (μ.restrict (ball y r)) ≤
        ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict (ball y (κ * r))) +
          ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict (ball y (κ * r)))) :
    eLpNorm g p (μ.restrict V) ≤ 2 * ENNReal.ofReal κ ^ finrank ℝ E *
      (ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict T) +
        ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict T)) := by
  refine eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add hp1 hκ hr (hle.mono fun y hy => ?_)
  simp only [Measure.restrict_restrict measurableSet_ball]
  rcases (ball y r ∩ V).eq_empty_or_nonempty with h | h
  · -- A ball missing `V` does not contribute.
    simp [h]
  · obtain ⟨hyT, hy⟩ := hy h
    rw [Set.inter_eq_left.2 hyT]
    exact (eLpNorm_mono_measure g (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hy

/-- **Global estimates from local ones on concentric balls.** Let `μ` be an additive Haar measure
on a finite-dimensional real normed space `E`, let `1 ≤ p ≤ ∞`, and let `f₁`, `f₂` be in
`Lᵖ(μ)`. If `0 < r`, `0 ≤ c₁`, `0 ≤ c₂` and, at almost every centre `y`,

`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, 2r))} + c₂ ‖f₂‖_{Lᵖ(B(y, 2r))}`,

then `‖g‖_{Lᵖ} ≤ 2 ^ (dim E + 1) (c₁ ‖f₁‖_{Lᵖ} + c₂ ‖f₂‖_{Lᵖ})`. The constant does not depend
on `r`. This is the case `κ = 2` of `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`.

The function `g` is not assumed to be in `Lᵖ(μ)`, but all norms here are `MeasureTheory.lpNorm`,
which is `0` for a function not in `Lᵖ`. So the statement has content only for `g ∈ Lᵖ(μ)`, and it
does not prove that `g` is in `Lᵖ(μ)`. For a bound valid for every `g`, use
`TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`. -/
theorem lpNorm_le_of_ae_lpNorm_restrict_ball_le_add [μ.IsAddHaarMeasure] {F G₁ G₂ : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] (hp1 : 1 ≤ p) {g : E → F}
    {f₁ : E → G₁} {f₂ : E → G₂} (hf₁ : MemLp f₁ p μ) (hf₂ : MemLp f₂ p μ)
    {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hr : 0 < r)
    (hle : ∀ᵐ y ∂μ, lpNorm g p (μ.restrict (ball y r)) ≤
      c₁ * lpNorm f₁ p (μ.restrict (ball y (2 * r))) +
        c₂ * lpNorm f₂ p (μ.restrict (ball y (2 * r)))) :
    lpNorm g p μ ≤ 2 ^ (finrank ℝ E + 1) * (c₁ * lpNorm f₁ p μ + c₂ * lpNorm f₂ p μ) := by
  -- By convention `lpNorm g p μ = 0` if `g` is not in `Lᵖ`.
  by_cases hg : MemLp g p μ
  swap
  · rw [lpNorm_of_not_memLp hg]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hc₁ lpNorm_nonneg) (mul_nonneg hc₂ lpNorm_nonneg))
  -- In terms of `eLpNorm`, both sides are `ENNReal.ofReal` of the real bounds.
  have hofReal : ∀ ν : Measure E, MemLp f₁ p ν → MemLp f₂ p ν →
      ENNReal.ofReal c₁ * eLpNorm f₁ p ν + ENNReal.ofReal c₂ * eLpNorm f₂ p ν =
        ENNReal.ofReal (c₁ * lpNorm f₁ p ν + c₂ * lpNorm f₂ p ν) := fun ν h₁ν h₂ν => by
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ lpNorm_nonneg) (mul_nonneg hc₂ lpNorm_nonneg),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂, ofReal_lpNorm h₁ν, ofReal_lpNorm h₂ν]
  have hglobal := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add hp1 one_le_two hr
    (hle.mono fun y hy => by
      rw [← ofReal_lpNorm (hg.restrict _), hofReal _ (hf₁.restrict _) (hf₂.restrict _)]
      exact ENNReal.ofReal_le_ofReal hy)
  rw [← ofReal_lpNorm hg, hofReal μ hf₁ hf₂, ENNReal.ofReal_ofNat] at hglobal
  have hreal := ENNReal.toReal_mono (by finiteness) hglobal
  simpa [ENNReal.toReal_ofReal lpNorm_nonneg, pow_succ', ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg hc₁ lpNorm_nonneg) (mul_nonneg hc₂ lpNorm_nonneg))] using hreal

end FiniteDimensional

end TauCeti
