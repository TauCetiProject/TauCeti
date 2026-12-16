/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Weak
-- Proof-only: Lebesgue measure and ball volumes for an additive Haar measure.
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
-- Proof-only: one- and two-function layer-cake formulas.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake.Basic
-- Proof-only: right continuity of the distribution function `t ↦ μ {t < f}`.
import TauCeti.MeasureTheory.Measure.Continuity
-- Proof-only: the measure of the set where the centered Haar ball is small.
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
-- Proof-only: `ENNReal.toReal` and `ENNReal.ofReal` are `edist`-non-expansive.
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Schwarz rearrangement

For a measure `μ` on a normed space and `f : E → ℝ≥0∞`, the Schwarz rearrangement
`schwarzRearrangement μ f` is the radially nonincreasing function whose strict superlevel set
`{t < f*}` is `{x | μ (ball 0 ‖x‖) < μ {t < f}}`:

`schwarzRearrangement μ f x = ⨆ {t | μ (ball 0 ‖x‖) < μ {f > t}}, t`.

For an additive Haar measure on a nontrivial finite-dimensional real normed space, a superlevel
set of finite measure is the centered open ball with the same measure, while one of infinite
measure is the whole space. Equimeasurability also holds in dimension zero. For Lebesgue measure
on a Euclidean space this is the symmetric decreasing rearrangement.
The definition is made directly from the distribution function `t ↦ μ {f > t}`, with no
measurability, integrability or finiteness hypotheses. For an additive Haar measure, a superlevel
set of infinite measure is replaced by the whole space, and one of measure zero by the empty set.
Consequently the rearrangement depends only on the a.e. class of `f`, and it is defined pointwise
at every point, so no further choice of representative is involved.

Its strict superlevel sets are `{x | μ (ball 0 ‖x‖) < μ {f > t}}`
(`TauCeti.setOf_lt_schwarzRearrangement`). For an additive Haar measure on a
finite-dimensional real normed space these sets have the same measure as `{f > t}`:
the rearrangement is **equimeasurable** with `f` (`TauCeti.addHaar_setOf_lt_schwarzRearrangement`).
For a.e.-measurable `f`, the layer-cake formula then gives equality of all `∫⁻ f ^ p` for
`0 < p`, hence of every `eLpNorm` with finite exponent, while equality of essential suprema gives
the case `p = ∞`. Rearrangement is monotone under a.e. inequality, idempotent, and it sends the
indicator of a set `s` to the indicator of `{x | μ (ball 0 ‖x‖) < μ s}`. In a nontrivial
finite-dimensional real normed space with additive Haar measure, this set is the centered open
ball of measure `μ s` when that measure is finite, and the whole space when it is infinite.
The Hardy--Littlewood inequality says that rearranging two nonnegative functions can only increase
the integral of their product.

Schwarz rearrangement is a contraction for every `Lᵖ` distance with `1 ≤ p ≤ ∞`, measured by the
extended distance on `ℝ≥0∞`. Two rearranged superlevel sets are concentric, so the measure of
their difference is the truncated difference of the original level measures. A level-by-level
formula for `∫⁻ (f - g)` then gives the one-sided `L¹` contraction, and writing `(f - g) ^ p` as a
mixture of the hinges `f - g - r` extends it to `1 < p`; adding a constant commutes with
rearrangement, which gives the case `p = ∞`.

## Main definitions and results

* `TauCeti.schwarzRearrangement`: the Schwarz rearrangement of an `ℝ≥0∞`-valued function.
* `TauCeti.schwarzProfile`, `TauCeti.schwarzRearrangement_eq_schwarzProfile`: its radial
  profile, a nonincreasing function of the radius (`TauCeti.antitone_schwarzProfile`).
* `TauCeti.lt_schwarzRearrangement_iff`: its superlevel sets.
* `TauCeti.measurable_schwarzRearrangement`: it is always measurable.
* `TauCeti.schwarzRearrangement_mono_ae`, `TauCeti.schwarzRearrangement_congr_ae`: order
  preservation and independence of the representative.
* `TauCeti.addHaar_setOf_lt_schwarzRearrangement`: equimeasurability.
* `TauCeti.addHaar_inter_setOf_lt_schwarzRearrangement`: intersections of two rearranged
  superlevel sets have the smaller of the original level measures.
* `TauCeti.lintegral_rpow_schwarzRearrangement`,
  `TauCeti.integral_rpow_toReal_schwarzRearrangement`, `TauCeti.eLpNorm_schwarzRearrangement`,
  `TauCeti.memLp_schwarzRearrangement_iff`: equality of integrals of powers and of `Lᵖ`
  seminorms, and preservation of every `Lᵖ` class.
* `TauCeti.schwarzProfile_ne_top_of_ae_ne_top`,
  `MeasureTheory.Integrable.schwarzProfile_ofReal_ne_top`: the radial profile is finite at every
  positive radius as soon as the rearrangement is finite almost everywhere.
* `MeasureTheory.Integrable.ae_schwarzRearrangement_ofReal_ne_top`,
  `MeasureTheory.Integrable.toReal_schwarzRearrangement`: almost-everywhere finiteness and
  integrability of the real-valued rearrangement of the positive part of an integrable function.
* `TauCeti.ae_schwarzRearrangement_ofReal_ne_top`: almost-everywhere finiteness of the
  rearrangement of the positive part of an a.e.-measurable function with one superlevel set of
  finite measure.
* `TauCeti.addHaar_setOf_lt_toReal_schwarzRearrangement`: equimeasurability of the real-valued
  rearrangement at nonnegative levels.
* `TauCeti.exists_radius_schwarzRearrangement_eq_zero`,
  `TauCeti.hasCompactSupport_schwarzRearrangement`,
  `TauCeti.hasCompactSupport_toReal_schwarzRearrangement`: compact support of the rearrangement
  when `{0 < f}` has finite measure.
* `TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul`: the Hardy--Littlewood
  rearrangement inequality.
* `TauCeti.schwarzRearrangement_add_const`: rearrangement commutes with adding a constant.
* `TauCeti.addHaar_sdiff_setOf_lt_schwarzRearrangement`: differences of two rearranged
  superlevel sets have the truncated difference of the original level measures.
* `TauCeti.lintegral_sub_rpow_schwarzRearrangement_le`,
  `TauCeti.lintegral_edist_rpow_schwarzRearrangement_le`,
  `TauCeti.edist_schwarzRearrangement_le_essSup`, `TauCeti.eLpNorm_edist_schwarzRearrangement_le`,
  `TauCeti.lintegral_enorm_toReal_schwarzRearrangement_sub_rpow_le`,
  `TauCeti.eLpNorm_toReal_schwarzRearrangement_sub_le`:
  one-sided, two-sided, and real positive-part `Lᵖ` contraction for `1 ≤ p ≤ ∞`.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, AMS,
  2001, Sections 3.3--3.5; Theorem 3.5 is the nonexpansivity of rearrangement.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace TauCeti

section Measure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
  {f g : E → ℝ≥0∞}

/-- The **radial profile** of the Schwarz rearrangement of `f : E → ℝ≥0∞` with respect to `μ`:
the value at radius `r` is the supremum of the levels `t` whose superlevel set `{t < f}` has
measure larger than that of `ball 0 r`. The Schwarz rearrangement is
`x ↦ schwarzProfile μ f ‖x‖` (`TauCeti.schwarzRearrangement_eq_schwarzProfile`). -/
def schwarzProfile (f : E → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t

/-- The defining formula of the radial profile of the Schwarz rearrangement. -/
theorem schwarzProfile_def (f : E → ℝ≥0∞) (r : ℝ) :
    schwarzProfile μ f r = ⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t :=
  (rfl)

/-- **Superlevel sets of the radial profile.** The profile exceeds `t` at radius `r` exactly when
`ball 0 r` has smaller measure than `{t < f}`. -/
theorem lt_schwarzProfile_iff {r : ℝ} {t : ℝ≥0∞} :
    t < schwarzProfile μ f r ↔ μ (ball (0 : E) r) < μ {y | t < f y} := by
  rw [schwarzProfile_def, lt_iSup_iff]
  constructor
  · rintro ⟨s, hs⟩
    rw [lt_iSup_iff] at hs
    obtain ⟨hball, hts⟩ := hs
    exact hball.trans_le (measure_mono fun y hy ↦ hts.trans hy)
  · intro h
    obtain ⟨s, hts, hs⟩ := μ.exists_lt_lt_measure_setOf_lt h
    exact ⟨s, lt_iSup_iff.2 ⟨hs, hts⟩⟩

/-- The radial profile of the Schwarz rearrangement is nonincreasing. -/
theorem antitone_schwarzProfile (f : E → ℝ≥0∞) : Antitone (schwarzProfile μ f) :=
  fun _ _ hrs ↦ le_of_forall_lt fun _ ht ↦ (lt_schwarzProfile_iff μ).2
    ((measure_mono (ball_subset_ball hrs)).trans_lt ((lt_schwarzProfile_iff μ).1 ht))

/-- The **Schwarz rearrangement** of `f : E → ℝ≥0∞` with respect to `μ`: the radially
nonincreasing function whose superlevel set `{t < f*}` is `{x | μ (ball 0 ‖x‖) < μ {t < f}}`.
For an additive Haar measure on a nontrivial finite-dimensional real normed space, this is the
centered open ball of the same measure when `μ {t < f}` is finite, and the whole space when it is
infinite. -/
def schwarzRearrangement (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  schwarzProfile μ f ‖x‖

/-- The Schwarz rearrangement is its radial profile evaluated at the norm. -/
theorem schwarzRearrangement_eq_schwarzProfile (f : E → ℝ≥0∞) (x : E) :
    schwarzRearrangement μ f x = schwarzProfile μ f ‖x‖ :=
  (rfl)

/-- The defining formula of the Schwarz rearrangement. -/
theorem schwarzRearrangement_def (f : E → ℝ≥0∞) (x : E) :
    schwarzRearrangement μ f x = ⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) ‖x‖) < μ {y | t < f y}), t :=
  (rfl)

/-- **Superlevel sets of the Schwarz rearrangement.** -/
theorem lt_schwarzRearrangement_iff {x : E} {t : ℝ≥0∞} :
    t < schwarzRearrangement μ f x ↔ μ (ball (0 : E) ‖x‖) < μ {y | t < f y} :=
  lt_schwarzProfile_iff μ

/-- The strict superlevel sets of the Schwarz rearrangement, as sets. -/
theorem setOf_lt_schwarzRearrangement (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < schwarzRearrangement μ f x} = {x | μ (ball (0 : E) ‖x‖) < μ {y | t < f y}} := by
  ext x
  exact lt_schwarzRearrangement_iff μ

/-- Superlevel sets of Schwarz rearrangements are nested according to the measures of the original
superlevel sets. -/
theorem setOf_lt_schwarzRearrangement_subset {s t : ℝ≥0∞}
    (h : μ {x | s < f x} ≤ μ {x | t < g x}) :
    {x | s < schwarzRearrangement μ f x} ⊆ {x | t < schwarzRearrangement μ g x} := by
  intro x hx
  rw [mem_ofPred_eq, lt_schwarzRearrangement_iff] at hx ⊢
  exact hx.trans_le h

/-- The Schwarz rearrangement is radially nonincreasing. -/
theorem schwarzRearrangement_le_of_norm_le (f : E → ℝ≥0∞) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    schwarzRearrangement μ f y ≤ schwarzRearrangement μ f x :=
  antitone_schwarzProfile μ f h

/-- The Schwarz rearrangement is radial. -/
theorem schwarzRearrangement_eq_of_norm_eq (f : E → ℝ≥0∞) {x y : E} (h : ‖x‖ = ‖y‖) :
    schwarzRearrangement μ f x = schwarzRearrangement μ f y :=
  le_antisymm (schwarzRearrangement_le_of_norm_le μ f h.ge)
    (schwarzRearrangement_le_of_norm_le μ f h.le)

/-- The Schwarz rearrangement is always measurable: its superlevel sets are preimages under the
norm of sublevel sets of the monotone function `r ↦ μ (ball 0 r)`. -/
@[fun_prop]
theorem measurable_schwarzRearrangement [OpensMeasurableSpace E] (f : E → ℝ≥0∞) :
    Measurable (schwarzRearrangement μ f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have hball : Monotone fun r : ℝ ↦ μ (ball (0 : E) r) :=
    fun r s hrs ↦ measure_mono (ball_subset_ball hrs)
  have hset : schwarzRearrangement μ f ⁻¹' Ioi t =
      (fun x : E ↦ μ (ball (0 : E) ‖x‖)) ⁻¹' Iio (μ {y | t < f y}) :=
    setOf_lt_schwarzRearrangement μ f t
  rw [hset]
  exact (hball.measurable.comp measurable_norm) measurableSet_Iio

/-- **Order preservation.** An a.e. inequality between functions gives a pointwise inequality
between their Schwarz rearrangements. -/
theorem schwarzRearrangement_mono_ae (h : f ≤ᵐ[μ] g) :
    schwarzRearrangement μ f ≤ schwarzRearrangement μ g := by
  intro x
  refine le_of_forall_lt fun t ht ↦ ?_
  rw [lt_schwarzRearrangement_iff] at ht ⊢
  exact ht.trans_le (measure_mono_ae (h.mono fun y hy hty ↦ hty.trans_le hy))

/-- **Order preservation**, pointwise form. -/
theorem schwarzRearrangement_mono (h : f ≤ g) :
    schwarzRearrangement μ f ≤ schwarzRearrangement μ g :=
  schwarzRearrangement_mono_ae μ (.of_forall h)

/-- The Schwarz rearrangement depends only on the a.e. class of the function. -/
theorem schwarzRearrangement_congr_ae (h : f =ᵐ[μ] g) :
    schwarzRearrangement μ f = schwarzRearrangement μ g :=
  le_antisymm (schwarzRearrangement_mono_ae μ h.le) (schwarzRearrangement_mono_ae μ h.symm.le)

/-- The Schwarz rearrangement is unchanged when the measure is multiplied by a nonzero finite
constant: both sides of each defining comparison scale by that constant. -/
theorem schwarzRearrangement_smul_measure {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (f : E → ℝ≥0∞) : schwarzRearrangement (c • μ) f = schwarzRearrangement μ f := by
  ext x
  simp only [schwarzRearrangement_def, _root_.smul_apply, smul_eq_mul,
    ENNReal.mul_lt_mul_iff_right hc₀ hc]

/-- The Schwarz rearrangement of the indicator of a set is the indicator of
`{x | μ (ball 0 ‖x‖) < μ s}`. For an additive Haar measure on a nontrivial finite-dimensional real
normed space, this is the centered open ball of measure `μ s` when that measure is finite, and the
whole space when it is infinite. -/
theorem schwarzRearrangement_indicator (s : Set E) (c : ℝ≥0∞) :
    schwarzRearrangement μ (s.indicator fun _ ↦ c) =
      {x | μ (ball (0 : E) ‖x‖) < μ s}.indicator fun _ ↦ c := by
  ext x
  refine eq_of_forall_lt_iff fun t ↦ ?_
  have hset : {y | t < s.indicator (fun _ ↦ c) y} = if t < c then s else ∅ := by
    ext y
    by_cases hy : y ∈ s <;> split_ifs with htc <;> simp [hy, htc]
  rw [lt_schwarzRearrangement_iff, hset]
  by_cases htc : t < c <;> by_cases hx : μ (ball (0 : E) ‖x‖) < μ s <;> simp [htc, hx]

/-- At the origin the Schwarz rearrangement takes the value `essSup f μ`. -/
@[simp]
theorem schwarzRearrangement_apply_zero (f : E → ℝ≥0∞) :
    schwarzRearrangement μ f 0 = essSup f μ := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_schwarzRearrangement_iff, norm_zero, ball_zero, measure_empty, pos_iff_ne_zero]
  constructor
  · intro h
    by_contra hle
    exact h (measure_mono_null (fun y hy ↦ (not_lt.1 hle).trans_lt hy) (meas_essSup_lt (f := f)))
  · intro h h0
    refine h.not_ge (essSup_le_of_ae_le t ?_)
    rw [EventuallyLE, ae_iff]
    simpa only [not_le] using h0

/-- The Schwarz rearrangement is bounded by the essential supremum of `f`. -/
theorem schwarzRearrangement_le_essSup (f : E → ℝ≥0∞) (x : E) :
    schwarzRearrangement μ f x ≤ essSup f μ :=
  schwarzRearrangement_apply_zero μ f ▸
    schwarzRearrangement_le_of_norm_le μ f (by simp : ‖(0 : E)‖ ≤ ‖x‖)

/-- The Schwarz rearrangement of the zero function is zero. -/
@[simp]
theorem schwarzRearrangement_zero : schwarzRearrangement μ 0 = 0 := by
  ext x
  simp [schwarzRearrangement_def]

/-- Function-literal form of `TauCeti.schwarzRearrangement_zero`. -/
@[simp]
theorem schwarzRearrangement_fun_zero : schwarzRearrangement μ (fun _ ↦ 0) = 0 :=
  schwarzRearrangement_zero μ

/-- **`L^∞` contraction of Schwarz rearrangement.** The extended distance between two Schwarz
rearrangements is bounded everywhere by the essential supremum of the distance between the two
functions. No measurability hypothesis is needed, and the measure is arbitrary. -/
theorem edist_schwarzRearrangement_le_essSup (f g : E → ℝ≥0∞) (x : E) :
    edist (schwarzRearrangement μ f x) (schwarzRearrangement μ g x) ≤
      essSup (fun y ↦ edist (f y) (g y)) μ := by
  set c := essSup (fun y ↦ edist (f y) (g y)) μ
  have h := ENNReal.ae_le_essSup (μ := μ) fun y ↦ edist (f y) (g y)
  -- If `f ≤ g + c` almost everywhere, then `f* ≤ g* + c`, by comparing superlevel sets.
  have key : ∀ f g : E → ℝ≥0∞, (∀ᵐ y ∂μ, f y ≤ g y + c) →
      schwarzRearrangement μ f x ≤ schwarzRearrangement μ g x + c := fun f g hfg ↦ by
    refine le_of_forall_lt fun t ht ↦ ?_
    rcases lt_or_ge t c with htc | hct
    · exact htc.trans_le le_add_self
    · rw [lt_schwarzRearrangement_iff μ] at ht
      have hc : c ≠ ∞ := by
        rintro hc
        rw [hc, top_le_iff] at hct
        subst hct
        simp at ht
      have hlt (u : ℝ≥0∞) : t < u + c ↔ t - c < u := (ENNReal.sub_lt_iff_lt_right hc hct).symm
      rw [hlt]
      exact (lt_schwarzRearrangement_iff μ).2 (ht.trans_le (measure_mono_ae (hfg.mono fun y hy hty ↦
        (hlt (g y)).1 (hty.trans_le hy))))
  exact (ENNReal.edist_le_iff_le_add_right _ _ _).2
    ⟨key f g (h.mono fun y hy ↦ ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hy).1),
      key g f (h.mono fun y hy ↦ ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hy).2)⟩

/-- If every centered ball has finite measure, a strict superlevel set of the Schwarz
rearrangement whose original superlevel set has infinite measure is the whole space. -/
theorem setOf_lt_schwarzRearrangement_eq_univ_of_measure_ball_lt_top (f : E → ℝ≥0∞) (t : ℝ≥0∞)
    (hball : ∀ x : E, μ (ball 0 ‖x‖) < ∞) (h : μ {y | t < f y} = ∞) :
    {x | t < schwarzRearrangement μ f x} = univ := by
  simp [setOf_lt_schwarzRearrangement, h, hball]

/-- For a measure that is finite on compact sets of a proper space, a strict superlevel set of the
Schwarz rearrangement whose original superlevel set has infinite measure is the whole space. -/
@[simp]
theorem setOf_lt_schwarzRearrangement_eq_univ [ProperSpace E] [IsFiniteMeasureOnCompacts μ]
    (f : E → ℝ≥0∞) (t : ℝ≥0∞) (h : μ {y | t < f y} = ∞) :
    {x | t < schwarzRearrangement μ f x} = univ :=
  setOf_lt_schwarzRearrangement_eq_univ_of_measure_ball_lt_top μ f t
    (fun _ ↦ measure_ball_lt_top) h

/-- The Schwarz rearrangement takes the value `∞` at `x` if and only if every finite strict
superlevel set of `f` has measure strictly larger than `μ (ball 0 ‖x‖)`. -/
theorem schwarzRearrangement_eq_top_iff {x : E} :
    schwarzRearrangement μ f x = ∞ ↔
      ∀ t : ℝ≥0∞, t ≠ ∞ → μ (ball (0 : E) ‖x‖) < μ {y | t < f y} := by
  refine ⟨fun h t ht ↦ (lt_schwarzRearrangement_iff μ).1 (h ▸ ht.lt_top), fun h ↦ ?_⟩
  by_contra hne
  exact lt_irrefl _ ((lt_schwarzRearrangement_iff μ).2 (h _ hne))

variable {μ} in
/-- For a measure that is finite on compact sets of a proper space, if every nonnegative strict
superlevel set of `u` has infinite measure, the Schwarz rearrangement of `ENNReal.ofReal ∘ u` is
identically `∞`. -/
theorem schwarzRearrangement_ofReal_eq_top_of_forall_measure_eq_top
    [ProperSpace E] [IsFiniteMeasureOnCompacts μ] {u : E → ℝ}
    (hu : ∀ s : ℝ, 0 ≤ s → μ {y | s < u y} = ∞) (x : E) :
    schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x = ∞ := by
  rw [schwarzRearrangement_eq_top_iff]
  intro t ht
  simp_rw [ENNReal.lt_ofReal_iff_toReal_lt ht, hu _ ENNReal.toReal_nonneg]
  exact measure_ball_lt_top

end Measure

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → ℝ≥0∞}

/-- **Equimeasurability.** For an additive Haar measure, every strict superlevel set of the
Schwarz rearrangement has the same measure as the corresponding superlevel set of `f`. No
measurability or finiteness hypothesis is needed. -/
@[simp]
theorem addHaar_setOf_lt_schwarzRearrangement (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    μ {x | t < schwarzRearrangement μ f x} = μ {y | t < f y} := by
  rw [setOf_lt_schwarzRearrangement]
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero every ball `ball 0 ‖x‖` is empty and every nonempty set is everything.
    congr 1
    ext x
    simp only [norm_of_subsingleton, ball_zero, measure_empty, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h.ne'
      rwa [Subsingleton.elim x y]
    · intro hx
      rw [Subsingleton.eq_univ_of_nonempty (s := {y | t < f y}) ⟨x, hx⟩]
      exact isOpen_univ.measure_pos μ univ_nonempty
  · exact μ.addHaar_setOf_addHaar_ball_norm_lt _

/-- A strict superlevel set of the Schwarz rearrangement whose original superlevel set has finite
measure is a centered open ball of that same measure. -/
theorem exists_setOf_lt_schwarzRearrangement_eq_ball (f : E → ℝ≥0∞) (t : ℝ≥0∞)
    (h : μ {y | t < f y} ≠ ∞) :
    ∃ r : ℝ, 0 ≤ r ∧ {x | t < schwarzRearrangement μ f x} = ball 0 r ∧
      μ (ball 0 r) = μ {y | t < f y} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the superlevel set is `∅ = ball 0 0` or `univ = ball 0 1`.
    obtain ⟨r, hr₀, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ {x | t < schwarzRearrangement μ f x} = ball 0 r := by
      rcases {x | t < schwarzRearrangement μ f x}.eq_empty_or_nonempty with hs | hs
      · exact ⟨0, le_rfl, by rw [hs, ball_zero]⟩
      · refine ⟨1, zero_le_one, ?_⟩
        rw [hs.eq_univ, eq_comm, eq_univ_iff_forall]
        simp [norm_of_subsingleton]
    exact ⟨r, hr₀, hr, by rw [← hr, addHaar_setOf_lt_schwarzRearrangement]⟩
  obtain ⟨r, hr₀, hr⟩ := μ.exists_nonneg_addHaar_ball_eq h
  refine ⟨r, hr₀, ?_, hr⟩
  rw [setOf_lt_schwarzRearrangement, ← hr, μ.setOf_addHaar_ball_norm_lt_addHaar_ball]

/-- Two superlevel sets of Schwarz rearrangements are concentric, so their intersection has the
smaller of the two original superlevel measures. No measurability or finiteness hypothesis is
needed. -/
@[simp]
theorem addHaar_inter_setOf_lt_schwarzRearrangement (f g : E → ℝ≥0∞) (s t : ℝ≥0∞) :
    μ ({x | s < schwarzRearrangement μ f x} ∩
        {x | t < schwarzRearrangement μ g x}) =
      min (μ {x | s < f x}) (μ {x | t < g x}) := by
  rcases le_total (μ {x | s < f x}) (μ {x | t < g x}) with h | h
  · rw [inter_eq_left.2 (setOf_lt_schwarzRearrangement_subset μ h),
      addHaar_setOf_lt_schwarzRearrangement, min_eq_left h]
  · rw [inter_eq_right.2 (setOf_lt_schwarzRearrangement_subset μ h),
      addHaar_setOf_lt_schwarzRearrangement, min_eq_right h]

/-- The Schwarz rearrangement is idempotent. -/
@[simp]
theorem schwarzRearrangement_schwarzRearrangement (f : E → ℝ≥0∞) :
    schwarzRearrangement μ (schwarzRearrangement μ f) = schwarzRearrangement μ f := by
  ext x
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_schwarzRearrangement_iff, lt_schwarzRearrangement_iff,
    addHaar_setOf_lt_schwarzRearrangement]

/-- The Schwarz rearrangement has the same essential supremum as `f`. -/
@[simp]
theorem essSup_schwarzRearrangement (f : E → ℝ≥0∞) :
    essSup (schwarzRearrangement μ f) μ = essSup f μ := by
  simp only [essSup_eq_sInf, addHaar_setOf_lt_schwarzRearrangement]

/-- **Layer cake for the Schwarz rearrangement.** For `0 < p`, the Schwarz rearrangement has the
same integral of `p`-th powers as `f`. -/
@[simp]
theorem lintegral_rpow_schwarzRearrangement (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, schwarzRearrangement μ f x ^ p ∂μ = ∫⁻ x, f x ^ p ∂μ := by
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_schwarzRearrangement μ f).aemeasurable hp,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf hp]
  simp only [addHaar_setOf_lt_schwarzRearrangement]

/-- The Schwarz rearrangement has the same integral as `f`. -/
@[simp]
theorem lintegral_schwarzRearrangement (hf : AEMeasurable f μ) :
    ∫⁻ x, schwarzRearrangement μ f x ∂μ = ∫⁻ x, f x ∂μ := by
  simpa using lintegral_rpow_schwarzRearrangement μ hf one_pos

/-- **Layer cake for the real-valued Schwarz rearrangement.** For `0 < p`, if both `f` and its
Schwarz rearrangement are finite almost everywhere, their `p`-th powers of `ENNReal.toReal` have
the same Bochner integral. -/
theorem integral_rpow_toReal_schwarzRearrangement (hf : AEMeasurable f μ)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) (hs_top : ∀ᵐ x ∂μ, schwarzRearrangement μ f x ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    ∫ x, (schwarzRearrangement μ f x).toReal ^ p ∂μ = ∫ x, (f x).toReal ^ p ∂μ := by
  have hs_meas : AEStronglyMeasurable (fun x ↦ (schwarzRearrangement μ f x).toReal ^ p) μ :=
    ((measurable_schwarzRearrangement μ f).ennreal_toReal.pow_const p).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun x ↦ (f x).toReal ^ p) μ :=
    (hf.ennreal_toReal.pow_const p).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hs_meas,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hf_meas]
  congr 1
  refine (lintegral_congr_ae ?_).trans ((lintegral_rpow_schwarzRearrangement μ hf hp).trans
    (lintegral_congr_ae ?_))
  · filter_upwards [hs_top] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx]
  · filter_upwards [hf_top] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx]

variable {μ}

/-- The extended integral of the Schwarz rearrangement of the positive part of an integrable
real function is finite. -/
theorem _root_.MeasureTheory.Integrable.lintegral_schwarzRearrangement_ofReal_ne_top
    {u : E → ℝ} (hu : Integrable u μ) :
    (∫⁻ x, schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x ∂μ) ≠ ∞ := by
  rw [lintegral_schwarzRearrangement μ hu.aemeasurable.ennreal_ofReal]
  exact hu.lintegral_lt_top.ne

/-- The Schwarz rearrangement of the positive part of an integrable real function is finite
almost everywhere. -/
theorem _root_.MeasureTheory.Integrable.ae_schwarzRearrangement_ofReal_ne_top
    {u : E → ℝ} (hu : Integrable u μ) :
    ∀ᵐ x ∂μ, schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞ :=
  (ae_lt_top (measurable_schwarzRearrangement μ _)
    hu.lintegral_schwarzRearrangement_ofReal_ne_top).mono fun _ hx ↦ hx.ne

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Finiteness of the radial profile.** If the Schwarz rearrangement of `f` is finite almost
everywhere, its radial profile is finite at every positive radius. -/
theorem schwarzProfile_ne_top_of_ae_ne_top (h : ∀ᵐ x ∂μ, schwarzRearrangement μ f x ≠ ∞)
    {r : ℝ} (hr : 0 < r) : schwarzProfile μ f r ≠ ∞ := by
  -- The ball of radius `r > 0` has positive measure, so it contains a point where the
  -- rearrangement is finite, and the profile is nonincreasing.
  have : (ae (μ.restrict (ball (0 : E) r))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos μ 0 hr).ne'
  obtain ⟨x, hx, hxr⟩ := ((ae_restrict_of_ae (s := ball (0 : E) r) h).and
    (ae_restrict_mem measurableSet_ball)).exists
  exact ne_top_of_le_ne_top hx (antitone_schwarzProfile μ f (mem_ball_zero_iff.1 hxr).le)

/-- The radial profile of the Schwarz rearrangement of the positive part of an integrable function
is finite at every positive radius. -/
theorem _root_.MeasureTheory.Integrable.schwarzProfile_ofReal_ne_top {u : E → ℝ}
    (hu : Integrable u μ) {r : ℝ} (hr : 0 < r) :
    schwarzProfile μ (fun y ↦ ENNReal.ofReal (u y)) r ≠ ∞ :=
  schwarzProfile_ne_top_of_ae_ne_top hu.ae_schwarzRearrangement_ofReal_ne_top hr

/-- The real-valued Schwarz rearrangement of the positive part of an integrable function is
integrable. The extended rearrangement is finite almost everywhere, so taking `toReal` changes
only its values on a null set. -/
theorem _root_.MeasureTheory.Integrable.toReal_schwarzRearrangement {u : E → ℝ}
    (hu : Integrable u μ) :
    Integrable (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal) μ := by
  exact integrable_toReal_of_lintegral_ne_top (measurable_schwarzRearrangement μ _).aemeasurable
    hu.lintegral_schwarzRearrangement_ofReal_ne_top

/-- The Schwarz rearrangement of the positive part of an a.e.-measurable real function is finite
almost everywhere as soon as one superlevel set `{u > t}` has finite measure. -/
theorem ae_schwarzRearrangement_ofReal_ne_top {u : E → ℝ} (hu : AEMeasurable u μ) {t : ℝ}
    (ht : μ {x | t < u x} ≠ ∞) :
    ∀ᵐ x ∂μ, schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞ := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ {x | (n : ℝ) < u x})
    (fun n ↦ nullMeasurableSet_lt aemeasurable_const hu)
    (fun m n hmn x (hx : (n : ℝ) < u x) ↦ (Nat.cast_le.2 hmn).trans_lt hx)
    ⟨⌈t⌉₊, ne_top_of_le_ne_top ht (measure_mono fun x (hx : (⌈t⌉₊ : ℝ) < u x) ↦
      (Nat.le_ceil t).trans_lt hx)⟩
  have hempty : ⋂ n : ℕ, {x | (n : ℝ) < u x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (u x)
      exact (mem_iInter.1 hx n).not_ge hn
  rw [hempty, measure_empty] at hlim
  refine ae_iff.2 (le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) zero_le)
  calc μ {x | ¬schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞}
      ≤ μ {x | ENNReal.ofReal n < schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x} :=
        measure_mono fun x (hx : ¬_ ≠ ∞) ↦ by simp_all [mem_ofPred_eq]
    _ = μ {x | (n : ℝ) < u x} := by
        rw [addHaar_setOf_lt_schwarzRearrangement]
        congr 1
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg n.cast_nonneg

/-- At a nonnegative level `s`, the real-valued Schwarz rearrangement of the positive part of `u`
has the same superlevel measure as `u`, provided the extended rearrangement is finite almost
everywhere. -/
theorem addHaar_setOf_lt_toReal_schwarzRearrangement {u : E → ℝ}
    (hu : ∀ᵐ x ∂μ, schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x ≠ ∞) {s : ℝ}
    (hs : 0 ≤ s) :
    μ {x | s < (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal} =
      μ {x | s < u x} := by
  calc μ {x | s < (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal}
      = μ {x | ENNReal.ofReal s < schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x} := by
        refine measure_congr ?_
        filter_upwards [hu] with x hx
        exact (ENNReal.ofReal_lt_iff_lt_toReal hs hx).symm
    _ = μ {x | s < u x} := by
        rw [addHaar_setOf_lt_schwarzRearrangement]
        congr 1
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs

variable (μ)

/-- If `{0 < f}` has finite Haar measure, then the Schwarz rearrangement of `f` vanishes outside
a closed ball of positive radius. -/
theorem exists_radius_schwarzRearrangement_eq_zero (hfin0 : μ {y | 0 < f y} ≠ ∞) :
    ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → schwarzRearrangement μ f x = 0 := by
  obtain ⟨r, -, hr, -⟩ := exists_setOf_lt_schwarzRearrangement_eq_ball μ f 0 hfin0
  refine ⟨max 1 r, by positivity, fun x hx ↦ ?_⟩
  have hxball : x ∉ ball (0 : E) r :=
    fun h ↦ (mem_ball_zero_iff.1 h).not_ge ((le_max_right _ _).trans hx)
  rw [← hr] at hxball
  exact nonpos_iff_eq_zero.1 (not_lt.1 hxball)

/-- If `{0 < f}` has finite Haar measure, then the Schwarz rearrangement of `f` has compact
support. -/
theorem hasCompactSupport_schwarzRearrangement (hfin0 : μ {y | 0 < f y} ≠ ∞) :
    HasCompactSupport (schwarzRearrangement μ f) := by
  obtain ⟨R, -, hR⟩ := exists_radius_schwarzRearrangement_eq_zero μ hfin0
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
    fun x hx ↦ mem_closedBall_zero_iff.2 (not_lt.1 fun hlt ↦ hx (hR x hlt.le))

/-- If `{0 < u}` has finite Haar measure, then the real-valued Schwarz rearrangement of the
positive part of `u` has compact support. -/
theorem hasCompactSupport_toReal_schwarzRearrangement {u : E → ℝ} (hfin0 : μ {y | 0 < u y} ≠ ∞) :
    HasCompactSupport
      (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal) := by
  have hfin0' : μ {y | (0 : ℝ≥0∞) < ENNReal.ofReal (u y)} ≠ ∞ := by
    convert hfin0 using 2
    ext y
    exact ENNReal.ofReal_pos
  exact (hasCompactSupport_schwarzRearrangement μ hfin0').comp_left ENNReal.toReal_zero

/-- The Schwarz rearrangement has the same `Lᵖ` seminorm as `f`, for every exponent
`p ∈ [0, ∞]`. -/
@[simp]
theorem eLpNorm_schwarzRearrangement (hf : AEMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (schwarzRearrangement μ f) p μ = eLpNorm f p μ := by
  have hf' := hf.aestronglyMeasurable
  have hg : AEStronglyMeasurable (schwarzRearrangement μ f) μ :=
    (measurable_schwarzRearrangement μ f).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg, eLpNorm_exponent_zero hf']
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top hf']
    simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self, essSup_schwarzRearrangement]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf']
  simp only [eNorm_eq_self]
  rw [lintegral_rpow_schwarzRearrangement μ hf (ENNReal.toReal_pos hp0 hptop)]

/-- The Schwarz rearrangement of an a.e.-measurable function lies in `Lᵖ` exactly when the function
does, for every exponent `p ∈ (0, ∞]`. -/
@[simp]
theorem memLp_schwarzRearrangement_iff (hf : AEMeasurable f μ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (schwarzRearrangement μ f) p μ ↔ MemLp f p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp, memLp_iff_eLpNorm_of_ne_zero hp,
    eLpNorm_schwarzRearrangement μ hf]

private theorem lintegral_mul_le_lintegral_schwarzRearrangement_mul_of_measurable
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ≤
      ∫⁻ x, schwarzRearrangement μ f x * schwarzRearrangement μ g x ∂μ := by
  rw [lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf.aemeasurable hg.aemeasurable,
    lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (measurable_schwarzRearrangement μ f).aemeasurable
      (measurable_schwarzRearrangement μ g).aemeasurable]
  refine lintegral_mono fun t => lintegral_mono fun s => ?_
  let A : Set E := {x | ENNReal.ofReal s < f x}
  let B : Set E := {x | ENNReal.ofReal t < g x}
  let A' : Set E := {x | ENNReal.ofReal s < schwarzRearrangement μ f x}
  let B' : Set E := {x | ENNReal.ofReal t < schwarzRearrangement μ g x}
  calc
    μ (A ∩ B) ≤ min (μ A) (μ B) :=
      le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)
    _ = μ (A' ∩ B') := by
      simp only [A, B, A', B', addHaar_inter_setOf_lt_schwarzRearrangement]

/-- **Hardy--Littlewood rearrangement inequality.** For two nonnegative a.e.-measurable
functions on a finite-dimensional real normed space, Schwarz rearrangement can only increase the
integral of their product. The statement includes infinite integrals and dimension zero. -/
theorem lintegral_mul_le_lintegral_schwarzRearrangement_mul {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      ∫⁻ x, schwarzRearrangement μ f x * schwarzRearrangement μ g x ∂μ := by
  let F := hf.mk f
  let G := hg.mk g
  calc
    (∫⁻ x, f x * g x ∂μ) = ∫⁻ x, F x * G x ∂μ :=
      lintegral_congr_ae (hf.ae_eq_mk.fun_mul hg.ae_eq_mk)
    _ ≤ ∫⁻ x, schwarzRearrangement μ F x * schwarzRearrangement μ G x ∂μ :=
      lintegral_mul_le_lintegral_schwarzRearrangement_mul_of_measurable μ
        hf.measurable_mk hg.measurable_mk
    _ = ∫⁻ x, schwarzRearrangement μ f x * schwarzRearrangement μ g x ∂μ := by
      rw [schwarzRearrangement_congr_ae μ hf.ae_eq_mk.symm,
        schwarzRearrangement_congr_ae μ hg.ae_eq_mk.symm]

/-- The centered ball `ball 0 ‖x‖` has measure strictly smaller than the whole space. In positive
dimension the ball has finite measure and the space infinite measure; in dimension zero the ball is
empty. -/
private theorem addHaar_ball_norm_lt_univ (x : E) : μ (ball (0 : E) ‖x‖) < μ univ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [norm_of_subsingleton, ball_zero, measure_empty]
    exact isOpen_univ.measure_pos μ univ_nonempty
  · rw [measure_univ_of_isAddLeftInvariant]
    exact measure_ball_lt_top

/-- Adding a constant commutes with Schwarz rearrangement. -/
@[simp]
theorem schwarzRearrangement_add_const (f : E → ℝ≥0∞) (c : ℝ≥0∞) :
    schwarzRearrangement μ (fun x ↦ f x + c) = fun x ↦ schwarzRearrangement μ f x + c := by
  ext x
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_schwarzRearrangement_iff]
  rcases lt_or_ge t c with htc | hct
  · have huniv : {y | t < f y + c} = univ :=
      eq_univ_of_forall fun y ↦ htc.trans_le le_add_self
    rw [huniv]
    exact iff_of_true (addHaar_ball_norm_lt_univ μ x) (htc.trans_le le_add_self)
  rcases eq_or_ne c ∞ with rfl | hc
  · rw [top_le_iff.1 hct]
    simp
  have hlt (u : ℝ≥0∞) : t < u + c ↔ t - c < u := (ENNReal.sub_lt_iff_lt_right hc hct).symm
  simp only [hlt, ← lt_schwarzRearrangement_iff]

/-- The difference of two superlevel sets of Schwarz rearrangements has measure equal to the
truncated difference of the two original level measures, since the two sets are concentric. No
measurability or finiteness hypothesis is needed. -/
@[simp]
theorem addHaar_sdiff_setOf_lt_schwarzRearrangement (f g : E → ℝ≥0∞) (s t : ℝ≥0∞) :
    μ ({x | s < schwarzRearrangement μ f x} \ {x | t < schwarzRearrangement μ g x}) =
      μ {x | s < f x} - μ {x | t < g x} := by
  rcases le_total (μ {x | s < f x}) (μ {x | t < g x}) with h | h
  · rw [sdiff_eq_empty.2 (setOf_lt_schwarzRearrangement_subset μ h), measure_empty,
      tsub_eq_zero_of_le h]
  rcases eq_or_ne (μ {x | t < g x}) ∞ with hg | hg
  · -- Both level measures are infinite, so the two rearranged superlevel sets coincide.
    have hf : μ {x | s < f x} = ∞ := top_le_iff.1 (hg ▸ h)
    rw [setOf_lt_schwarzRearrangement, setOf_lt_schwarzRearrangement, hf, hg, sdiff_self,
      measure_empty, tsub_self]
  rw [measure_sdiff (setOf_lt_schwarzRearrangement_subset μ h)
      (measurableSet_lt measurable_const (measurable_schwarzRearrangement μ g)).nullMeasurableSet
      (by rwa [addHaar_setOf_lt_schwarzRearrangement]),
    addHaar_setOf_lt_schwarzRearrangement, addHaar_setOf_lt_schwarzRearrangement]

/-- One-sided `L¹` contraction: the integral of the truncated difference `f - g` can only decrease
under Schwarz rearrangement. -/
private theorem lintegral_sub_schwarzRearrangement_le {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ x, (schwarzRearrangement μ f x - schwarzRearrangement μ g x) ∂μ ≤
      ∫⁻ x, (f x - g x) ∂μ := by
  rw [lintegral_sub_eq_lintegral_measure_sdiff μ
      (measurable_schwarzRearrangement μ f).aemeasurable
      (measurable_schwarzRearrangement μ g).aemeasurable,
    lintegral_sub_eq_lintegral_measure_sdiff μ hf hg]
  refine lintegral_mono fun s ↦ ?_
  rw [addHaar_sdiff_setOf_lt_schwarzRearrangement]
  exact le_measure_sdiff

/-- One-sided `L¹` contraction for the hinge `(f - g - c)⁺`, by rearranging `g + c`. -/
private theorem lintegral_sub_sub_schwarzRearrangement_le {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (c : ℝ≥0∞) :
    ∫⁻ x, (schwarzRearrangement μ f x - schwarzRearrangement μ g x - c) ∂μ ≤
      ∫⁻ x, (f x - g x - c) ∂μ := by
  simp_rw [tsub_tsub]
  have h := lintegral_sub_schwarzRearrangement_le μ hf (hg.add_const c)
  rwa [schwarzRearrangement_add_const] at h

/-- **One-sided `Lᵖ` contraction of Schwarz rearrangement.** For `1 ≤ p`, the integral of the
`p`-th power of the truncated difference `f - g` can only decrease under Schwarz rearrangement. -/
theorem lintegral_sub_rpow_schwarzRearrangement_le {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, (schwarzRearrangement μ f x - schwarzRearrangement μ g x) ^ p ∂μ ≤
      ∫⁻ x, (f x - g x) ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [ENNReal.rpow_one] using lintegral_sub_schwarzRearrangement_le μ hf hg
  -- Pass to measurable representatives, so that the hinge integrals can be swapped.
  have hfg : ∫⁻ x, (f x - g x) ^ p ∂μ = ∫⁻ x, (hf.mk f x - hg.mk g x) ^ p ∂μ :=
    lintegral_congr_ae <| by
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
      rw [hfx, hgx]
  rw [schwarzRearrangement_congr_ae μ hf.ae_eq_mk, schwarzRearrangement_congr_ae μ hg.ae_eq_mk,
    hfg]
  set F := hf.mk f
  set G := hg.mk g
  have hF : Measurable F := hf.measurable_mk
  have hG : Measurable G := hg.measurable_mk
  have _ := measurable_schwarzRearrangement μ G
  -- Write the power as a mixture of the hinges `f - g - r`, each of which contracts.
  simp_rw [rpow_eq_lintegral_mul_sub hp]
  rw [lintegral_lintegral_swap (by fun_prop)]
  conv_rhs => rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_mono fun r ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right
    (lintegral_sub_sub_schwarzRearrangement_le μ hF.aemeasurable hG.aemeasurable _) _

/-- **`Lᵖ` contraction of Schwarz rearrangement**, integral form. For `1 ≤ p`, the integral of
the `p`-th power of the extended distance between two nonnegative functions can only decrease
under Schwarz rearrangement. -/
theorem lintegral_edist_rpow_schwarzRearrangement_le {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, edist (schwarzRearrangement μ f x) (schwarzRearrangement μ g x) ^ p ∂μ ≤
      ∫⁻ x, edist (f x) (g x) ^ p ∂μ := by
  -- Of the two truncated differences `a - b` and `b - a`, one vanishes and the other is the
  -- extended distance.
  have hsplit (a b : ℝ≥0∞) : edist a b ^ p = (a - b) ^ p + (b - a) ^ p := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    rw [ENNReal.edist_eq_max]
    rcases le_total a b with h | h
    · rw [tsub_eq_zero_of_le h, max_eq_right zero_le, ENNReal.zero_rpow_of_pos hp0, zero_add]
    · rw [tsub_eq_zero_of_le h, max_eq_left zero_le, ENNReal.zero_rpow_of_pos hp0, add_zero]
  simp_rw [hsplit]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left' (by fun_prop)]
  exact add_le_add (lintegral_sub_rpow_schwarzRearrangement_le μ hf hg hp)
    (lintegral_sub_rpow_schwarzRearrangement_le μ hg hf hp)

/-- **`Lᵖ` contraction of Schwarz rearrangement.** For every exponent `1 ≤ p ≤ ∞`, the `Lᵖ`
seminorm of the extended distance between two nonnegative functions can only decrease under
Schwarz rearrangement. -/
theorem eLpNorm_edist_schwarzRearrangement_le {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ edist (schwarzRearrangement μ f x) (schwarzRearrangement μ g x)) p μ ≤
      eLpNorm (fun x ↦ edist (f x) (g x)) p μ := by
  -- The extended distance on `ℝ≥0∞` is the maximum of the two truncated differences.
  have hmeas {u v : E → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
      AEStronglyMeasurable (fun x ↦ edist (u x) (v x)) μ := by
    simp_rw [ENNReal.edist_eq_max]
    exact ((hu.sub hv).max (hv.sub hu)).aestronglyMeasurable
  have hf' := (measurable_schwarzRearrangement μ f).aemeasurable (μ := μ)
  have hg' := (measurable_schwarzRearrangement μ g).aemeasurable (μ := μ)
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top (hmeas hf' hg'), eLpNorm_exponent_top (hmeas hf hg),
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    exact essSup_le_of_ae_le _
      (.of_forall (edist_schwarzRearrangement_le_essSup μ f g))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas hf' hg'),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas hf hg)]
  simp only [eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (lintegral_edist_rpow_schwarzRearrangement_le μ hf hg
    (by simpa using ENNReal.toReal_mono hptop hp)) (by positivity)

/-- **`Lᵖ` contraction of the real positive-part Schwarz rearrangement**, integral form. For
`1 ≤ p`, the integral of `‖(f⁺)* - (g⁺)*‖ₑ ^ p` is at most `∫⁻ x, ‖f x - g x‖ₑ ^ p ∂μ`. -/
theorem lintegral_enorm_toReal_schwarzRearrangement_sub_rpow_le {f g : E → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖(schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal -
        (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x).toReal‖ₑ ^ p ∂μ ≤
      ∫⁻ x, ‖f x - g x‖ₑ ^ p ∂μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  simp_rw [← eDist_eq_eNorm_sub]
  calc ∫⁻ x, edist (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal
          (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x).toReal ^ p ∂μ
      ≤ ∫⁻ x, edist (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x)
          (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x) ^ p ∂μ :=
        lintegral_mono fun _ ↦ ENNReal.rpow_le_rpow (ENNReal.edist_toReal_le _ _) hp0
    _ ≤ ∫⁻ x, edist (ENNReal.ofReal (f x)) (ENNReal.ofReal (g x)) ^ p ∂μ :=
        lintegral_edist_rpow_schwarzRearrangement_le μ hf.ennreal_ofReal hg.ennreal_ofReal hp
    _ ≤ ∫⁻ x, edist (f x) (g x) ^ p ∂μ :=
        lintegral_mono fun _ ↦ ENNReal.rpow_le_rpow (ENNReal.edist_ofReal_le _ _) hp0

/-- **`Lᵖ` contraction of the real positive-part Schwarz rearrangement.** For every `1 ≤ p ≤ ∞`,
the `Lᵖ` seminorm of the difference between the real positive-part Schwarz rearrangements of `f`
and `g` is at most `eLpNorm (f - g) p μ`. -/
theorem eLpNorm_toReal_schwarzRearrangement_sub_le {f g : E → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal -
        (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x).toReal) p μ ≤
      eLpNorm (fun x ↦ f x - g x) p μ := by
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal -
        (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x).toReal) μ :=
    ((measurable_schwarzRearrangement μ _).ennreal_toReal.sub
      (measurable_schwarzRearrangement μ _).ennreal_toReal).aestronglyMeasurable
  have hmeas_mid : AEStronglyMeasurable
      (fun x ↦ edist (ENNReal.ofReal (f x)) (ENNReal.ofReal (g x))) μ := by
    simp_rw [ENNReal.edist_eq_max]
    exact ((hf.ennreal_ofReal.sub hg.ennreal_ofReal).max
      (hg.ennreal_ofReal.sub hf.ennreal_ofReal)).aestronglyMeasurable
  calc eLpNorm (fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal -
          (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x).toReal) p μ
      ≤ eLpNorm (fun x ↦ edist (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x)
          (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (g y)) x)) p μ :=
        eLpNorm_mono_eNorm hmeas_lhs fun _ ↦ by
          simpa only [← eDist_eq_eNorm_sub, eNorm_eq_self] using ENNReal.edist_toReal_le _ _
    _ ≤ eLpNorm (fun x ↦ edist (ENNReal.ofReal (f x)) (ENNReal.ofReal (g x))) p μ :=
        eLpNorm_edist_schwarzRearrangement_le μ hf.ennreal_ofReal hg.ennreal_ofReal hp
    _ ≤ eLpNorm (fun x ↦ f x - g x) p μ :=
        eLpNorm_mono_eNorm hmeas_mid fun _ ↦ by
          simpa only [eDist_eq_eNorm_sub, eNorm_eq_self] using ENNReal.edist_ofReal_le _ _

end AddHaar

end TauCeti
