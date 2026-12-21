/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Set.SymmDiff
-- Proof-only: integrability of a real power on a bounded interval.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
-- Proof-only: the integral of `exp (a t)` over `(0, ∞)` for `a < 0`.
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
-- Proof-only: integrability of `exp (-b t)` on `(0, ∞)` for `b > 0`.
import Mathlib.MeasureTheory.Integral.ExpDecay
-- Proof-only: the layer-cake formula for a power and the power integral on `(0, a)`.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
-- Proof-only: the integrability of indicators of bounded intervals.
import TauCeti.MeasureTheory.Integral.Bochner.Set
-- Proof-only: a subsequence of functions with vanishing integrals tends to `0` a.e.
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
-- Proof-only: the pointwise comparison of `tᵖ` with the dyadic indicator series.
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Layer-cake formulas for products, distances, and moments

For two nonnegative measurable functions, their product integral is the double integral of the
measures of intersections of their strict superlevel sets. This is the two-function form of the
layer-cake formula and is useful for comparing pairings through level-set geometry.

This file expresses the `L¹` distance between two almost everywhere measurable real functions as
the integral, over all levels, of the measure of the symmetric difference of their sublevel sets.
Consequently, along a subsequence of an `L¹`-convergent sequence the superlevel sets converge in
measure at almost every level. Averaging the same identity over the levels shows that, if finitely
many functions are close in `L¹` to a nonnegative function `p`, then some superlevel set of `p` has
small total boundary relative to its measure; for counting measure this produces Følner sets from
almost invariant finitely supported functions.
Thresholding a real function at a level `t` with `δ ≤ t ≤ 1 - δ`, where `δ > 0`,
approximates a set in measure with error at most its `L¹` distance from the set's indicator
divided by `δ`.
It also expresses the integral of the positive part `(g - f)⁺` as the integral, over all levels
`s`, of the measure of the set where `f ≤ s < g`: the one-sided form, which sees which of the two
functions lies above the level. Its extended version expresses the integral of the truncated
difference `f - g` of two `ℝ≥0∞`-valued functions through the differences of their strict
superlevel sets.

For `1 < p` it writes the power `|x - y| ^ p` as a mixture of *hinges*: it is the
integral over the thresholds `r > 0`, with weight `p (p - 1) r ^ (p - 2)`, of
`(y - x - r)⁺ + (x - y - r)⁺`. Integrated against a measure, this turns the `p`-th moment of a
difference into a mixture of one-sided integrals of the form above. The same mixture represents
`d ^ p` for every `d : ℝ≥0∞`, with truncated subtraction.

Finally, it records the signed layer-cake representation of a real number,
`a = ∫ (1_{t < a} - 1_{t < 0}) dt`, which applied pointwise to a real function `u` writes it as
the integral over all levels `t` of the indicators of its superlevel sets `{u > t}`, corrected by
`1_{t < 0}` so that the integrand is integrable.

The truncated power formula `∫ min(f, k) ^ p = p ∫_0^k m {f > t} t ^ (p - 1) dt` is recorded
together with the measurability of the distribution function `t ↦ m {f > t}`. The truncation lets
a layer-cake argument work with finite quantities; monotone convergence removes it again, and the
truncated integrals `∫ g ^ q min(g, k) ^ δ` increase to `∫ g ^ (q + δ)` as `k → ∞`.

A dyadic discretization of the layer-cake formula bounds `∫ ((f - m)⁺) ^ s` by
`∑_{k ∈ ℤ} 4 ^ s 2 ^ {k s} ν {f ≥ m + 2 ^ {k + 1}}`, the form in which Maz'ya's truncation method
sums weak-type estimates over dyadic heights. A discretization at the integer heights bounds
`∫ exp (-f)` for `f ≥ 0` by `exp (-N) ν(univ) + ∑_{j < N} exp (-j) ν {f < j + 1}`, which turns
measure bounds for the sublevel sets of `f` into bounds for exponential integrals. In the other
direction, an exponential tail `ν {t < g} ≤ a exp (-c t)` of `g ≥ 0` bounds the exponential
moments `∫ exp (σ g) ≤ ν(univ) + a σ / (c - σ)` for `0 ≤ σ < c`, as in the John–Nirenberg
inequality.
For `ℝ≥0∞`-valued functions, `N > 1` and `p > 0`, the dyadic layer-cake bounds
`∫_S fᵖ ≤ μ S + Nᵖ ∑ₖ N^{kp} μ(S ∩ {Nᵏ < f})` and
`∑ₖ N^{kp} μ(S ∩ {Nᵏ < g}) ≤ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ` compare the weighted sums of the measures of the
level sets at the heights `Nᵏ` with the `p`-th power integrals, as in the `W^{2,p}` theory of
Caffarelli and Cabré (*Fully Nonlinear Elliptic Equations*, Lemma 7.3).

For positive real powers on a finite measure space, it also characterizes integrability by the
weighted strict tail `μ.real {x | t < f x} * t ^ (p - 1)`, either on `(0, ∞)` or at infinity.
The weighted tail is measurable without any measurability assumption on `f`, and its contribution
from bounded thresholds is integrable. For measures on the nonnegative half-line, the integral
of the shifted tail is the extended integral of a truncated difference. A finite first moment
therefore makes every shifted tail integrable. For measures on `ℝ`, the stop-loss transform
`∫ (x - t)⁺` equals the integral of the shifted tail; integrability of the positive part
also gives integrability of that tail, without requiring the measure to be finite. For a finite
measure, the increments of the reflected transform `z ↦ ∫ (-x - z)⁺` are bounded below and above by
the measures of left half-lines.

Finally, an affine domination `μ s ≤ c * ν s + δ` of measures on all measurable sets extends to
the integrals of functions with values in `[0, 1]`, with the constant `δ` paid once. This follows
the first stage of the proof of `CKSD.isDifferentiallyPrivate_compProd` in lean-CKSD
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Basic.lean`.

A good-`λ` inequality `μ {M > θ t, B ≤ δ t} ≤ η μ {M > t}` for all `t > 0`, with `0 ≤ p`,
`0 < θ < ∞` and `η θ ^ p < 1`, integrates against `p t ^ (p - 1) dt` to the bound
`∫ M ^ p ≤ (1 - η θ ^ p)⁻¹ (θ / δ) ^ p ∫ B ^ p` whenever `∫ M ^ p` is finite. This is the
step of the good-`λ` method of Burkholder and Gundy that turns distributional estimates for
maximal operators, such as maximal martingale transforms, into `Lᵖ` bounds.

## Main statements

* `TauCeti.lintegral_mul_eq_lintegral_setLIntegral_ofReal_le` — the integral of a function
  against a weight, as the integral over the levels of its integrals over the superlevel sets of
  the weight;
* `TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter` — the integral of a product of
  nonnegative functions, as a double integral of intersections of superlevel sets;
* `TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff` — the `L¹` distance of two real
  functions, level by level;
* `MeasureTheory.Measure.lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt` — the same
  identity with strict superlevel sets;
* `MeasureTheory.Measure.measure_symmDiff_setOf_lt_indicator_le` — a uniform bound on the
  measure error of thresholding at levels separated from `0` and `1`, in terms of the `L¹`
  distance from a set's indicator;
* `MeasureTheory.Measure.exists_pos_sum_measure_symmDiff_lt_mul_measure` — a superlevel set of
  `p` whose total boundary relative to finitely many `L¹`-close functions is small compared with
  its measure;
* `MeasureTheory.Measure.exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt` — along a
  subsequence of an `L¹`-convergent sequence, the superlevel sets converge in measure at almost
  every level;
* `MeasureTheory.Measure.antitone_measure_ofReal_lt`,
  `MeasureTheory.Measure.measurable_measure_ofReal_lt` — the distribution function
  `t ↦ m {f > t}` is antitone, hence measurable;
* `MeasureTheory.Measure.lintegral_min_rpow_eq` — the integral of a truncated power
  `min f k ^ p`, level by level up to the cap `k`;
* `MeasureTheory.Measure.tendsto_lintegral_mul_min_rpow` — the truncated integrals
  `∫ g ^ q min(g, k) ^ δ` increase to `∫ g ^ (q + δ)` as `k → ∞`;
* `TauCeti.lintegral_ofReal_sub_eq_lintegral_measure` — the integral of a positive part
  `(g - f)⁺`, level by level;
* `TauCeti.lintegral_sub_eq_lintegral_measure_sdiff` — the integral of a truncated difference
  `f - g` of extended functions, level by level;
* `TauCeti.ofReal_rpow_eq_lintegral_mul_ofReal_sub`, `TauCeti.rpow_eq_lintegral_mul_sub` and
  `TauCeti.edist_rpow_eq_lintegral` — a real or extended power `d ^ p`, and the power
  `|x - y| ^ p` of a distance, as mixtures of hinges.
* `TauCeti.lintegral_ofReal_sub_sub_eq` and `TauCeti.lintegral_edist_rpow_eq` — their integrated
  forms for a measure on pairs of real variables;
* `TauCeti.setLIntegral_ofReal_max_sub_rpow_le_tsum` — a dyadic layer-cake bound for a power of
  a positive part, through its superlevel sets at the heights `m + 2^{k+1}`, `k ∈ ℤ`;
* `TauCeti.setLIntegral_rpow_le_add_mul_tsum` and
  `TauCeti.tsum_mul_measure_inter_le_setLIntegral_rpow` — the dyadic layer-cake bounds of
  `∫_S fᵖ` from above and from below through the level sets at the heights `Nᵏ`, `k ∈ ℕ`;
* `TauCeti.tsum_mul_measure_inter_eq_setLIntegral` — the weighted sum of the measures of the
  level sets `S ∩ {Nᵏ < f}` as the integral over `S` of the weighted indicator series of `f`;
* `Filter.EventuallyLE.integral_exp_neg_le_add_sum_measureReal_setOf_lt` — a layer-cake bound for
  `∫ exp (-f)` through the sublevel sets of `f` at the integer heights `j + 1`, `j < N`;
* `Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le` — exponential moments of a
  nonnegative function with exponentially decaying tails;
* `TauCeti.integral_indicator_Iio_sub_indicator_Iio_zero` — the signed layer-cake representation
  `a = ∫ (1_{t < a} - 1_{t < 0}) dt` of a real number, with
  `TauCeti.integral_abs_indicator_Iio_sub_indicator_Iio_zero` computing the `L¹` norm `|a|` of
  its integrand;
* `TauCeti.integrable_rpow_iff_integrableOn_weighted_tail` and
  `TauCeti.integrable_rpow_iff_integrableAtFilter_weighted_tail` — the weighted-tail
  integrability criteria for positive real-power moments.
* `MeasureTheory.Integrable.integral_max_sub_zero_eq_integral_measureReal_Ioi` — the stop-loss
  formula `∫ (x - t)⁺ dρ = ∫ s in Ioi 0, ρ.real (Ioi (t + s))` when `(x - t)⁺` is integrable;
* `MeasureTheory.Integrable.integral_max_const_sub_zero` — for a probability law with a finite
  first moment, `∫ (t - x)⁺` is the stop-loss transform `∫ (x - t)⁺` corrected by the mean;
* `MeasureTheory.Integrable.tendsto_mul_sub_integral_max_sub_zero` — the difference quotients of
  the stop-loss transform converge to the tail mass `ρ.real (Ioi t)`;
* `MeasureTheory.Integrable.lintegral_ofReal_eq_ofReal_integral_max_zero` — the lower integral of
  `ENNReal.ofReal ∘ f` is the integral of `f⁺` for an integrable real function `f`;
* `MeasureTheory.integrable_max_neg_sub_iff`,
  `MeasureTheory.Integrable.mul_measureReal_Iic_le_integral_max_neg_sub_sub` and
  `MeasureTheory.Integrable.integral_max_neg_sub_sub_le_mul_measureReal_Iio` — for a finite
  measure with integrable negative part, `∫ (-x - z')⁺ dμ - ∫ (-x - z)⁺ dμ` lies between
  `(z - z') μ (-∞, -z]` and `(z - z') μ (-∞, -z')`;
* `TauCeti.lintegral_le_mul_lintegral_add_of_forall_measure_le` — affine domination of measures
  extends from sets to functions with values at most `1`;
* `TauCeti.lintegral_div_rpow_le_of_measure_lt_le` — a distributional domination
  `μ {M > θ t} ≤ η μ {M > t} + μ {B > δ t}` integrates to
  `∫ (M / θ) ^ p ≤ η ∫ M ^ p + ∫ (B / δ) ^ p`;
* `TauCeti.lintegral_rpow_le_of_goodLambda` and `TauCeti.eLpNorm_le_of_goodLambda` — a good-`λ`
  inequality `μ {M > θ t, B ≤ δ t} ≤ η μ {M > t}` with `0 < θ < ∞` and `η θ ^ p < 1` bounds
  `‖M‖_p` by a multiple of `‖B‖_p` whenever `‖M‖_p` is finite.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- **Weighted layer cake.** The integral of `h` against a weight `Φ` is the integral, over the
levels `t > 0`, of the integrals of `h` over the superlevel sets of `Φ`:

`∫⁻ x, Φ x * h x ∂m = ∫⁻ t > 0, ∫⁻ x in {x | ofReal t ≤ Φ x}, h x ∂m`.

This is the layer-cake formula for `Φ` against the measure with density `h`. -/
theorem lintegral_mul_eq_lintegral_setLIntegral_ofReal_le (m : Measure α)
    {Φ h : α → ℝ≥0∞} (hΦ : AEMeasurable Φ m) (hh : AEMeasurable h m) :
    ∫⁻ x, Φ x * h x ∂m = ∫⁻ t in Ioi 0, ∫⁻ x in {x | ENNReal.ofReal t ≤ Φ x}, h x ∂m := by
  calc ∫⁻ x, Φ x * h x ∂m = ∫⁻ x, Φ x ∂m.withDensity h := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hh hΦ]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ t in Ioi 0, m.withDensity h {x | ENNReal.ofReal t ≤ Φ x} :=
        lintegral_eq_lintegral_measure_ofReal_le _
          (hΦ.mono_ac (withDensity_absolutelyContinuous m h))
    _ = ∫⁻ t in Ioi 0, ∫⁻ x in {x | ENNReal.ofReal t ≤ Φ x}, h x ∂m :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
          withDensity_apply₀ h (nullMeasurableSet_le aemeasurable_const hΦ)

/-- **Two-function layer cake.** The integral of the product of two nonnegative functions is the
double integral of the measures of the intersections of their strict superlevel sets:

`∫⁻ x, f x * g x ∂m = ∫⁻ t > 0, ∫⁻ s > 0, m ({ofReal t < f} ∩ {ofReal s < g})`.

The formula allows infinite values and requires no finiteness or σ-finiteness assumption on the
measure. -/
theorem lintegral_mul_eq_lintegral_lintegral_measure_inter (m : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ x, f x * g x ∂m =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x}) := by
  let F := hf.mk f
  let G := hg.mk g
  have hF : Measurable F := hf.measurable_mk
  have hG : Measurable G := hg.measurable_mk
  have hfg : (fun x => f x * g x) =ᵐ[m] fun x => F x * G x :=
    hf.ae_eq_mk.fun_mul hg.ae_eq_mk
  have hlevels (s t : ℝ) :
      m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x}) =
        m ({x | ENNReal.ofReal t < F x} ∩ {x | ENNReal.ofReal s < G x}) := by
    apply measure_congr
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
    simp only [mem_inter_iff, mem_ofPred_eq]
    rw [hfx, hgx]
  have hR :
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x})) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < F x} ∩ {x | ENNReal.ofReal s < G x}) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ => hlevels s t
  rw [lintegral_congr_ae hfg]
  rw [hR]
  have hdensity : (∫⁻ x, F x * G x ∂m) = ∫⁻ x, G x ∂m.withDensity F := by
    symm
    simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul m hF hG
  rw [hdensity]
  have hlayer (ν : Measure α) {u : α → ℝ≥0∞} (hu : AEMeasurable u ν) :
      ∫⁻ x, u x ∂ν = ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < u x} := by
    simpa using lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hu one_pos
  rw [hlayer (m.withDensity F) hG.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hGs : MeasurableSet {x | ENNReal.ofReal s < G x} :=
    measurableSet_lt measurable_const hG
  rw [withDensity_apply _ hGs, hlayer (m.restrict {x | ENNReal.ofReal s < G x})
    hF.aemeasurable.restrict]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hF), inter_comm]

/-- A level lies between two reals exactly when exactly one of them is at most that level. -/
private theorem mem_Ico_min_max_iff {x y s : ℝ} :
    s ∈ Ico (min x y) (max x y) ↔ ((x ≤ s ∧ ¬ y ≤ s) ∨ (y ≤ s ∧ ¬ x ≤ s)) := by
  rw [mem_Ico]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    refine ⟨fun hs ↦ Or.inl ⟨hs.1, not_le.2 hs.2⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, not_le.1 h2⟩
    · exact absurd (h.trans h1) h2
  · rw [min_eq_right h, max_eq_left h]
    refine ⟨fun hs ↦ Or.inr ⟨hs.1, not_le.2 hs.2⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (h.trans h1) h2
    · exact ⟨h1, not_le.1 h2⟩

private theorem lintegral_enorm_sub_eq_lintegral_measure_symmDiff_of_measurable
    (m : Measure α) [SFinite m] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, ‖f a - g a‖ₑ ∂m = ∫⁻ s, m ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by
  set F : Set (α × ℝ) := {q | min (f q.1) (g q.1) ≤ q.2 ∧ q.2 < max (f q.1) (g q.1)} with hFdef
  have hF : MeasurableSet F :=
    (measurableSet_le ((hf.comp measurable_fst).min (hg.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hf.comp measurable_fst).max (hg.comp measurable_fst)))
  have hmem_Ico : ∀ (a : α) (s : ℝ),
      (a, s) ∈ F ↔ s ∈ Ico (min (f a) (g a)) (max (f a) (g a)) := by
    intro a s
    simp [hFdef, mem_Ico]
  have hmem_symmDiff : ∀ (a : α) (s : ℝ),
      (a, s) ∈ F ↔ a ∈ ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by
    intro a s
    rw [hmem_Ico, Set.mem_symmDiff]
    exact mem_Ico_min_max_iff
  have hlevel : ∀ a : α, (∫⁻ s, F.indicator 1 (a, s)) = ‖f a - g a‖ₑ := by
    intro a
    have hfun : (fun s ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (a, s))
        = (Ico (min (f a) (g a)) (max (f a) (g a))).indicator 1 := by
      funext s
      by_cases hs : s ∈ Ico (min (f a) (g a)) (max (f a) (g a))
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((hmem_Ico a s).mpr hs), Pi.one_apply,
          Pi.one_apply]
      · rw [Set.indicator_of_notMem hs,
          Set.indicator_of_notMem (fun hq ↦ hs ((hmem_Ico a s).mp hq))]
    rw [hfun, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs,
      abs_sub_comm, Real.eNorm_eq_ofReal_abs]
  have hsection : ∀ s : ℝ,
      (∫⁻ a, F.indicator 1 (a, s) ∂m) = m ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by
    intro s
    have hmeas : MeasurableSet ({a | f a ≤ s} ∆ {a | g a ≤ s}) :=
      (measurableSet_le hf measurable_const).symmDiff (measurableSet_le hg measurable_const)
    have hfun : (fun a ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (a, s))
        = ({a | f a ≤ s} ∆ {a | g a ≤ s}).indicator 1 := by
      funext a
      by_cases ha : a ∈ ({a | f a ≤ s} ∆ {a | g a ≤ s})
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hmem_symmDiff a s).mpr ha),
          Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem ha,
          Set.indicator_of_notMem (fun hq ↦ ha ((hmem_symmDiff a s).mp hq))]
    rw [hfun, lintegral_indicator_one hmeas]
  calc ∫⁻ a, ‖f a - g a‖ₑ ∂m = ∫⁻ a, (∫⁻ s, F.indicator 1 (a, s)) ∂m := by
        simp_rw [hlevel]
    _ = ∫⁻ s, (∫⁻ a, F.indicator 1 (a, s) ∂m) :=
        lintegral_lintegral_swap
          (f := fun (a : α) (s : ℝ) ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (a, s))
          (measurable_const.indicator hF).aemeasurable
    _ = ∫⁻ s, m ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by simp_rw [hsection]

/-- **The area between two graphs.** The `L¹` distance of two almost everywhere measurable real
functions is the integral, over the levels `s`, of the measure of the set where exactly one of the
two functions is at most `s`. -/
theorem lintegral_enorm_sub_eq_lintegral_measure_symmDiff (m : Measure α) [SFinite m]
    {f g : α → ℝ} (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ a, ‖f a - g a‖ₑ ∂m = ∫⁻ s, m ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by
  calc
    ∫⁻ a, ‖f a - g a‖ₑ ∂m = ∫⁻ a, ‖hf.mk f a - hg.mk g a‖ₑ ∂m := by
      apply lintegral_congr_ae
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with a hfa hga
      rw [hfa, hga]
    _ = ∫⁻ s, m ({a | hf.mk f a ≤ s} ∆ {a | hg.mk g a ≤ s}) :=
      lintegral_enorm_sub_eq_lintegral_measure_symmDiff_of_measurable m hf.measurable_mk
        hg.measurable_mk
    _ = ∫⁻ s, m ({a | f a ≤ s} ∆ {a | g a ≤ s}) := by
      apply lintegral_congr
      intro s
      apply measure_congr
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with a hfa hga
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]
      rw [hfa, hga]

end TauCeti

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- **The layer cake formula for a truncation.** For `p > 0` and a cap `k`, the integral of
`min f k ^ p` is `p` times the integral of `m {t < f} t ^ (p - 1)` over the heights `0 < t < k`. -/
theorem lintegral_min_rpow_eq (m : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f m) (k : ℝ≥0)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, min (f x) k ^ p ∂m = ENNReal.ofReal p *
      ∫⁻ t in Ioo 0 (k : ℝ), m {x | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul m (hf.min aemeasurable_const) hp,
    ← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rcases lt_or_ge t k with htk | htk
  · -- Below the cap, `min (f x) k` exceeds `t` exactly when `f x` does.
    have hk : ENNReal.ofReal t < k := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht htk)).2 htk
    rw [indicator_of_mem (by exact htk)]
    simp only [lt_min_iff, hk, and_true]
  · -- At or above the cap, `min (f x) k` never exceeds `t`.
    have hk : (k : ℝ≥0∞) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal htk
    have hempty : {x | ENNReal.ofReal t < min (f x) k} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => not_lt.2 ((min_le_right _ _).trans hk) hx
    rw [indicator_of_notMem (by simpa using htk), hempty, measure_empty, zero_mul]

/-- The distribution function `t ↦ m {f > t}` is antitone. -/
theorem antitone_measure_ofReal_lt (m : Measure α) (f : α → ℝ≥0∞) :
    Antitone fun t : ℝ => m {x | ENNReal.ofReal t < f x} := fun _ _ htt' =>
  measure_mono fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htt') hx

/-- The distribution function `t ↦ m {f > t}` is measurable, being antitone. -/
theorem measurable_measure_ofReal_lt (m : Measure α) (f : α → ℝ≥0∞) :
    Measurable fun t : ℝ => m {x | ENNReal.ofReal t < f x} :=
  (antitone_measure_ofReal_lt m f).measurable

open Filter Topology in
/-- **Removing a truncation.** As `k → ∞`, the integrals of `g ^ q min(g, k) ^ δ` increase to the
integral of `g ^ (q + δ)`. -/
theorem tendsto_lintegral_mul_min_rpow (m : Measure α) {g : α → ℝ≥0∞} (hg : Measurable g)
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ∫⁻ x, g x ^ q * min (g x) (k : ℝ≥0) ^ δ ∂m) atTop
      (𝓝 (∫⁻ x, g x ^ (q + δ) ∂m)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun k => ((hg.pow_const q).mul ((hg.min measurable_const).pow_const δ)).aemeasurable)
    (ae_of_all _ fun x k k' hkk' => ?_) (ae_of_all _ fun x => ?_)
  · dsimp only
    gcongr
  · have hmin : Tendsto (fun k : ℕ => min (g x) ((k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (g x)) := by
      simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    have hpow := (ENNReal.continuous_rpow_const (y := δ)).tendsto (g x) |>.comp hmin
    rw [ENNReal.rpow_add_of_nonneg _ _ hq hδ.le]
    refine ENNReal.Tendsto.const_mul hpow ?_
    by_cases hgx : g x = ∞
    · left
      simp [hgx, hδ]
    · right
      exact ENNReal.rpow_ne_top_of_nonneg hq hgx

/-- Thresholding a real function at a level separated from `0` and `1` by `δ > 0`
approximates a set in measure, with error at most its `L¹` distance from the indicator
divided by `δ`. The function need not take values in `[0, 1]`. -/
theorem measure_symmDiff_setOf_lt_indicator_le (m : Measure α) {u : α → ℝ} {s : Set α}
    (hu : AEStronglyMeasurable u m) (hs : NullMeasurableSet s m) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (htδ : t ≤ 1 - δ) :
    m ({x | t < u x} ∆ s) ≤ (∫⁻ x, ‖u x - s.indicator 1 x‖ₑ ∂m) / ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (meas_ge_le_lintegral_div
      (hu.sub ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hs)).eNorm
      (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) ENNReal.ofReal_ne_top)
  intro x hx
  rw [mem_symmDiff] at hx
  rw [mem_ofPred_eq, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  rcases hx with ⟨hx, hxs⟩ | ⟨hxs, hx⟩
  · rw [indicator_of_notMem hxs, sub_zero]
    exact hδt.trans (hx.le.trans (le_abs_self _))
  · rw [indicator_of_mem hxs]
    simp only [mem_ofPred_eq, not_lt] at hx
    have h : δ ≤ 1 - u x := by linarith
    exact h.trans (by simpa only [neg_sub] using neg_le_abs (u x - 1))

/-- **The area between two graphs, through superlevel sets.** The `L¹` distance of two almost
everywhere measurable real functions is the integral, over the levels `s`, of the measure of the
set where exactly one of the two functions exceeds `s`. -/
theorem lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m]
    {f g : α → ℝ} (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ a, ‖f a - g a‖ₑ ∂m = ∫⁻ s, m ({a | s < f a} ∆ {a | s < g a}) := by
  rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff m hf hg]
  refine lintegral_congr fun s ↦ ?_
  simp only [← compl_symmDiff_compl (a := {a | s < f a}), compl_ofPred, not_lt]

/-- The measure of the set where exactly one of two almost everywhere measurable real functions
exceeds the level `s` is a measurable function of `s`. -/
theorem measurable_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m] {f g : α → ℝ}
    (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    Measurable fun s ↦ m ({a | s < f a} ∆ {a | s < g a}) := by
  have hcongr : (fun s ↦ m ({a | s < f a} ∆ {a | s < g a})) =
      fun s ↦ m ({a | s < hf.mk f a} ∆ {a | s < hg.mk g a}) := by
    refine funext fun s ↦ measure_congr ?_
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with a hfa hga
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]
    rw [hfa, hga]
  rw [hcongr]
  exact measurable_measure_prodMk_right ((measurableSet_lt measurable_snd
    (hf.measurable_mk.comp measurable_fst)).symmDiff
    (measurableSet_lt measurable_snd (hg.measurable_mk.comp measurable_fst)))

/-- **A superlevel set with small boundary.** Let `p` be an almost everywhere measurable real
function and let `q i`, for `i ∈ K`, be finitely many functions whose total `L¹` distance to `p`
is less than `ε` times the extended nonnegative integral of the positive part of `p`. Then at some
level `t > 0` the superlevel set `{p > t}` has total boundary `∑ i ∈ K, m ({q i > t} ∆ {p > t})`
less than `ε` times its measure. -/
theorem exists_pos_sum_measure_symmDiff_lt_mul_measure (m : Measure α) [SFinite m] {ι : Type*}
    (K : Finset ι) {p : α → ℝ} {q : ι → α → ℝ} (hp : AEMeasurable p m)
    (hq : ∀ i ∈ K, AEMeasurable (q i) m) {ε : ℝ≥0∞}
    (h : ∑ i ∈ K, ∫⁻ x, ‖q i x - p x‖ₑ ∂m < ε * ∫⁻ x, ENNReal.ofReal (p x) ∂m) :
    ∃ t > 0, ∑ i ∈ K, m ({x | t < q i x} ∆ {x | t < p x}) < ε * m {x | t < p x} := by
  by_contra! hle
  refine h.not_ge ?_
  have hlay : ∫⁻ x, ENNReal.ofReal (p x) ∂m = ∫⁻ t in Ioi 0, m {x | t < p x} := by
    have h1 := lintegral_eq_lintegral_meas_lt (f := fun x ↦ max (p x) 0) m
      (ae_of_all _ fun x ↦ le_max_right _ _) (hp.max aemeasurable_const)
    have h2 (x : α) : ENNReal.ofReal (max (p x) 0) = ENNReal.ofReal (p x) := by
      simp [ENNReal.ofReal_max]
    simp only [h2] at h1
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 < t := ht
    congr 1
    ext x
    simp [lt_max_iff, ht'.not_gt]
  calc ε * ∫⁻ x, ENNReal.ofReal (p x) ∂m = ε * ∫⁻ t in Ioi 0, m {x | t < p x} := by
        rw [hlay]
    _ ≤ ∫⁻ t in Ioi 0, ε * m {x | t < p x} := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t in Ioi 0, ∑ i ∈ K, m ({x | t < q i x} ∆ {x | t < p x}) :=
        setLIntegral_mono' measurableSet_Ioi hle
    _ ≤ ∫⁻ t, ∑ i ∈ K, m ({x | t < q i x} ∆ {x | t < p x}) := setLIntegral_le_lintegral _ _
    _ = ∑ i ∈ K, ∫⁻ x, ‖q i x - p x‖ₑ ∂m := by
        rw [lintegral_finsetSum' K fun i hi ↦
          (measurable_measure_symmDiff_setOf_lt m (hq i hi) hp).aemeasurable]
        exact Finset.sum_congr rfl fun i hi ↦
          (lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt m (hq i hi) hp).symm

open Filter Topology in
/-- **Superlevel sets along an `L¹`-convergent sequence.** If `f n → g` in `L¹(m)`, then along a
subsequence the strict superlevel sets `{f n > s}` converge in measure to `{g > s}` at almost every
level `s`: `m ({f (ns j) > s} ∆ {g > s}) → 0`. -/
theorem exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEMeasurable (f n) m) (hg : AEMeasurable g m)
    (h : Tendsto (fun n ↦ ∫⁻ a, ‖f n a - g a‖ₑ ∂m) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ s, Tendsto (fun j ↦ m ({a | s < f (ns j) a} ∆ {a | s < g a})) atTop (𝓝 0) := by
  -- The defect at level `s` is measurable in `s` and integrates to `∫ |f n - g|`.
  refine TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral
    (fun n ↦ (measurable_measure_symmDiff_setOf_lt m (hf n) hg).aemeasurable) ?_
  simpa only [← lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt m (hf _) hg] using h

end MeasureTheory.Measure

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

private theorem lintegral_ofReal_sub_eq_lintegral_measure_of_measurable (m : Measure α) [SFinite m]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, ENNReal.ofReal (g a - f a) ∂m = ∫⁻ s, m {a | f a ≤ s ∧ s < g a} := by
  set F : Set (α × ℝ) := {q | f q.1 ≤ q.2 ∧ q.2 < g q.1} with hFdef
  have hF : MeasurableSet F :=
    (measurableSet_le (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hg.comp measurable_fst))
  calc ∫⁻ a, ENNReal.ofReal (g a - f a) ∂m = ∫⁻ a, volume (Prod.mk a ⁻¹' F) ∂m := by
        refine lintegral_congr fun a ↦ ?_
        have hsection : Prod.mk a ⁻¹' F = Ico (f a) (g a) := by
          ext s
          simp [hFdef]
        rw [hsection, Real.volume_Ico]
    _ = m.prod volume F := (Measure.prod_apply hF).symm
    _ = ∫⁻ s, m {a | f a ≤ s ∧ s < g a} := Measure.prod_apply_symm hF

/-- **The positive part of a difference, level by level.** For two almost everywhere measurable
real functions `f` and `g`, the integral of the positive part of `g - f` is the integral, over the
levels `s`, of the measure of the set where `f ≤ s < g`. -/
theorem lintegral_ofReal_sub_eq_lintegral_measure (m : Measure α) [SFinite m] {f g : α → ℝ}
    (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ a, ENNReal.ofReal (g a - f a) ∂m = ∫⁻ s, m {a | f a ≤ s ∧ s < g a} := by
  calc
    ∫⁻ a, ENNReal.ofReal (g a - f a) ∂m = ∫⁻ a, ENNReal.ofReal (hg.mk g a - hf.mk f a) ∂m := by
      apply lintegral_congr_ae
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with a hfa hga
      rw [hfa, hga]
    _ = ∫⁻ s, m {a | hf.mk f a ≤ s ∧ s < hg.mk g a} :=
      lintegral_ofReal_sub_eq_lintegral_measure_of_measurable m hf.measurable_mk
        hg.measurable_mk
    _ = ∫⁻ s, m {a | f a ≤ s ∧ s < g a} := by
      apply lintegral_congr
      intro s
      apply measure_congr
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with a hfa hga
      rw [hfa, hga]

/-- Against Lebesgue measure on `(0, ∞)`, the set of levels `s` with `ofReal s < a` has measure
`a`. -/
private theorem volume_restrict_Ioi_setOf_ofReal_lt (a : ℝ≥0∞) :
    volume.restrict (Ioi (0 : ℝ)) {s : ℝ | ENNReal.ofReal s < a} = a := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · have hset : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨hs, h0⟩
        exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).1 hs⟩
      · rintro ⟨h0, hs⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).2 hs, h0⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

/-- Against Lebesgue measure on `(0, ∞)`, the set of levels `s` with `b ≤ ofReal s < a` has
measure `a - b`. -/
private theorem volume_restrict_Ioi_setOf_ofReal_lt_sdiff (a b : ℝ≥0∞) :
    volume.restrict (Ioi (0 : ℝ))
      ({s : ℝ | ENNReal.ofReal s < a} \ {s | ENNReal.ofReal s < b}) = a - b := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, sdiff_eq_empty.2 fun s hs ↦ lt_of_lt_of_le hs h, measure_empty]
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [top_le_iff.1 h, sdiff_self, measure_empty, tsub_self]
  rw [measure_sdiff (fun s hs ↦ lt_of_lt_of_le hs h)
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const).nullMeasurableSet
      (by rwa [volume_restrict_Ioi_setOf_ofReal_lt]),
    volume_restrict_Ioi_setOf_ofReal_lt, volume_restrict_Ioi_setOf_ofReal_lt]

private theorem lintegral_sub_eq_lintegral_measure_sdiff_of_measurable (m : Measure α) [SFinite m]
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (f x - g x) ∂m =
      ∫⁻ s in Ioi (0 : ℝ), m ({x | ENNReal.ofReal s < f x} \ {x | ENNReal.ofReal s < g x}) := by
  set F : Set (α × ℝ) :=
    {q | ENNReal.ofReal q.2 < f q.1} \ {q | ENNReal.ofReal q.2 < g q.1} with hFdef
  have hF : MeasurableSet F :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hf.comp measurable_fst)).diff
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  calc ∫⁻ x, (f x - g x) ∂m = ∫⁻ x, volume.restrict (Ioi (0 : ℝ)) (Prod.mk x ⁻¹' F) ∂m := by
        refine lintegral_congr fun x ↦ ?_
        have hsection : Prod.mk x ⁻¹' F =
            {s : ℝ | ENNReal.ofReal s < f x} \ {s | ENNReal.ofReal s < g x} := by
          ext; simp [hFdef]
        rw [hsection, volume_restrict_Ioi_setOf_ofReal_lt_sdiff]
    _ = m.prod (volume.restrict (Ioi (0 : ℝ))) F := (Measure.prod_apply hF).symm
    _ = ∫⁻ s in Ioi (0 : ℝ),
          m ({x | ENNReal.ofReal s < f x} \ {x | ENNReal.ofReal s < g x}) :=
        Measure.prod_apply_symm hF

/-- **Truncated difference, level by level.** For two almost everywhere measurable functions
`f g : α → ℝ≥0∞`, the integral of the truncated difference `f - g` is the integral, over the
levels `s > 0`, of the measure of the set where `g ≤ ofReal s < f`. Infinite values are allowed;
in particular `∞ - ∞ = 0` is matched by the empty level sets. -/
theorem lintegral_sub_eq_lintegral_measure_sdiff (m : Measure α) [SFinite m] {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ x, (f x - g x) ∂m =
      ∫⁻ s in Ioi (0 : ℝ), m ({x | ENNReal.ofReal s < f x} \ {x | ENNReal.ofReal s < g x}) := by
  calc
    ∫⁻ x, (f x - g x) ∂m = ∫⁻ x, (hf.mk f x - hg.mk g x) ∂m := by
      apply lintegral_congr_ae
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
      rw [hfx, hgx]
    _ = ∫⁻ s in Ioi (0 : ℝ),
          m ({x | ENNReal.ofReal s < hf.mk f x} \ {x | ENNReal.ofReal s < hg.mk g x}) :=
      lintegral_sub_eq_lintegral_measure_sdiff_of_measurable m hf.measurable_mk hg.measurable_mk
    _ = ∫⁻ s in Ioi (0 : ℝ),
          m ({x | ENNReal.ofReal s < f x} \ {x | ENNReal.ofReal s < g x}) := by
      refine lintegral_congr fun s ↦ measure_congr ?_
      filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
      simp only [mem_sdiff, mem_ofPred_eq]
      rw [hfx, hgx]

/-- The expected hinge cost `(y - x - r)⁺` is the integral, over the levels `a`, of the mass
given to the quadrant `Iic a ×ˢ Ioi (a + r)`. -/
theorem lintegral_ofReal_sub_sub_eq (m : Measure (ℝ × ℝ)) [SFinite m] (r : ℝ) :
    ∫⁻ z, ENNReal.ofReal (z.2 - z.1 - r) ∂m = ∫⁻ a, m (Iic a ×ˢ Ioi (a + r)) := by
  simp_rw [sub_right_comm _ _ r]
  rw [lintegral_ofReal_sub_eq_lintegral_measure m measurable_fst.aemeasurable
      (measurable_snd.sub_const r).aemeasurable]
  refine lintegral_congr fun a ↦ congrArg m ?_
  ext z
  simp [lt_sub_iff_add_lt]

/-- For a nonnegative threshold `r`, the two hinges of a pair of reals add up to the single hinge
`(|x - y| - r)⁺` of their distance, since at most one of `y - x - r` and `x - y - r` is positive. -/
theorem ofReal_sub_sub_add_ofReal_sub_sub {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    ENNReal.ofReal (y - x - r) + ENNReal.ofReal (x - y - r) = ENNReal.ofReal (|x - y| - r) := by
  rcases le_total x y with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : x - y - r ≤ 0), add_zero, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : y - x - r ≤ 0), zero_add,
      abs_of_nonneg (sub_nonneg.2 h)]

/-- **Powers are mixtures of hinges.** For `1 < p` and `d ≥ 0`,
`d ^ p = ∫_{r > 0} p (p - 1) r ^ (p - 2) (d - r)⁺ dr`. -/
theorem ofReal_rpow_eq_lintegral_mul_ofReal_sub {p d : ℝ} (hp : 1 < p) (hd : 0 ≤ d) :
    ENNReal.ofReal (d ^ p)
      = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ENNReal.ofReal (d - r) := by
  -- The layer-cake formula for `s ^ (p - 1)` against Lebesgue measure on `(0, d)`.
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict (Ioo 0 d)) (f := id)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hs.1.le) aemeasurable_id
    (by linarith : 0 < p - 1)
  simp only [id_eq] at hlayer
  calc ENNReal.ofReal (d ^ p)
      = ENNReal.ofReal p * ∫⁻ s in Ioo 0 d, ENNReal.ofReal (s ^ (p - 1)) := by
        rw [lintegral_ofReal_rpow_Ioo (by linarith) hd, sub_add_cancel,
          ← ENNReal.ofReal_mul (by linarith), mul_div_cancel₀ _ (by linarith)]
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1))
          * (volume.restrict (Ioo 0 d) {s | r < s} * ENNReal.ofReal (r ^ (p - 1 - 1))) := by
        rw [hlayer, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ENNReal.ofReal (d - r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        -- Against Lebesgue measure on `(0, d)`, the mass above a level `r > 0` is `d - r`.
        have hset : {s | r < s} ∩ Ioo 0 d = Ioo r d := by
          ext s
          simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
          exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hr.trans h.1, h.2⟩⟩
        rw [Measure.restrict_apply' measurableSet_Ioo, hset, Real.volume_Ioo,
          ENNReal.ofReal_mul (by nlinarith : 0 ≤ p * (p - 1)), show p - 1 - 1 = p - 2 by ring]
        ring

/-- **Extended powers are mixtures of hinges.** For `1 < p` and `d : ℝ≥0∞`,
`d ^ p = ∫_{r > 0} p (p - 1) r ^ (p - 2) (d - r) dr`, with truncated subtraction. -/
theorem rpow_eq_lintegral_mul_sub {p : ℝ} (hp : 1 < p) (d : ℝ≥0∞) :
    d ^ p = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * (d - ENNReal.ofReal r) := by
  rcases eq_or_ne d ∞ with rfl | hd
  · rw [ENNReal.top_rpow_of_pos (by linarith)]
    symm
    calc ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * (∞ - ENNReal.ofReal r)
        = ∫⁻ _ in Ioi (0 : ℝ), ∞ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          have hw : 0 < p * (p - 1) * r ^ (p - 2) := by
            have := Real.rpow_pos_of_pos hr (p - 2)
            have : 0 < p - 1 := by linarith
            positivity
          rw [ENNReal.top_sub ENNReal.ofReal_ne_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hw).ne']
      _ = ∞ := by simp
  · rw [← ENNReal.ofReal_toReal hd, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by linarith), ofReal_rpow_eq_lintegral_mul_ofReal_sub hp ENNReal.toReal_nonneg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [ENNReal.ofReal_sub _ hr.le]

/-- **The power of a distance as a mixture of hinges.** For `1 < p`, the power `|x - y| ^ p` is
the integral, over the thresholds `r > 0` with weight `p (p - 1) r ^ (p - 2)`, of the two hinges
`(y - x - r)⁺ + (x - y - r)⁺`. -/
theorem edist_rpow_eq_lintegral {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    edist x y ^ p = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))
      * (ENNReal.ofReal (y - x - r) + ENNReal.ofReal (x - y - r)) := by
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
    ofReal_rpow_eq_lintegral_mul_ofReal_sub hp (abs_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
    rw [ofReal_sub_sub_add_ofReal_sub_sub hr.le]

/-- The `p`-th moment of the distance between pairs of real variables, for `1 < p`, is the
corresponding mixture of their two expected hinge costs. -/
theorem lintegral_edist_rpow_eq {p : ℝ} (hp : 1 < p) (m : Measure (ℝ × ℝ)) [SFinite m] :
    ∫⁻ z, edist z.1 z.2 ^ p ∂m = ∫⁻ r in Ioi 0, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))
      * (∫⁻ z, ENNReal.ofReal (z.2 - z.1 - r) ∂m + ∫⁻ z, ENNReal.ofReal (z.1 - z.2 - r) ∂m) := by
  simp_rw [edist_rpow_eq_lintegral hp]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun r ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]

/-! ### Dyadic layer-cake bounds -/

/-- **Dyadic domination of a positive part.** For `s > 0`, the integral of `((f - m)⁺)^s` over `Ω`
is at most `∑_{k ∈ ℤ} 4^s 2^{ks} ν(Ω ∩ {f ≥ m + 2^{k+1}})`: a point with `f > m` lies in the
superlevel set of height `2^{k+1}` for which `f - m ≤ 4 · 2^k`. This is the discrete layer-cake
bound behind Maz'ya's truncation method. -/
theorem setLIntegral_ofReal_max_sub_rpow_le_tsum {ν : Measure α} {Ω : Set α} {f : α → ℝ}
    (hΩ : MeasurableSet Ω) (hf : Measurable f) (m : ℝ) {s : ℝ} (hs0 : 0 < s) :
    ∫⁻ x in Ω, ENNReal.ofReal (max (f x - m) 0) ^ s ∂ν ≤
      ∑' k : ℤ, 4 ^ s * (ENNReal.ofReal ((2 : ℝ) ^ k) ^ s *
        ν (Ω ∩ {x | m + 2 * (2 : ℝ) ^ k ≤ f x})) := by
  set A : ℤ → Set α := fun k => Ω ∩ {x | m + 2 * (2 : ℝ) ^ k ≤ f x}
  have hAm : ∀ k, MeasurableSet (A k) := fun k => hΩ.inter (measurableSet_le measurable_const hf)
  have hpt : ∀ x ∈ Ω, ENNReal.ofReal (max (f x - m) 0) ^ s ≤
      ∑' k : ℤ, 4 ^ s * (ENNReal.ofReal ((2 : ℝ) ^ k) ^ s * (A k).indicator 1 x) := by
    intro x hx
    rcases le_or_gt (f x - m) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hs0]
      exact bot_le
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow h one_lt_two
    refine le_trans ?_ (le_tsum _ (k - 1))
    have h2k : 2 * (2 : ℝ) ^ (k - 1) = 2 ^ k := by
      rw [zpow_sub_one₀ two_ne_zero]
      ring
    have hxA : x ∈ A (k - 1) := ⟨hx, by simp only [mem_ofPred_eq]; linarith⟩
    rw [indicator_of_mem hxA, Pi.one_apply, mul_one, ← ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
    gcongr
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), max_eq_left h.le]
    refine ENNReal.ofReal_le_ofReal (hk2.trans_eq ?_)
    rw [zpow_add_one₀ two_ne_zero, ← h2k]
    ring
  calc _ ≤ ∫⁻ x in Ω, ∑' k : ℤ,
        4 ^ s * (ENNReal.ofReal ((2 : ℝ) ^ k) ^ s * (A k).indicator 1 x) ∂ν :=
        setLIntegral_mono' hΩ hpt
    _ = ∑' k : ℤ, ∫⁻ x in Ω,
        4 ^ s * (ENNReal.ofReal ((2 : ℝ) ^ k) ^ s * (A k).indicator 1 x) ∂ν :=
        lintegral_tsum fun k =>
          ((measurable_const.indicator (hAm k)).const_mul _ |>.const_mul _).aemeasurable
    _ = _ := by
        congr 1
        funext k
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le (by simp)),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top),
          lintegral_indicator_one (hAm k), Measure.restrict_apply (hAm k),
          inter_eq_left.2 inter_subset_left]

section DyadicPowers

variable {μ : Measure α} {S : Set α} {N : ℝ≥0∞} {p : ℝ}

/-- The weighted sum of the measures of the level sets `S ∩ {Nᵏ < f}` as an integral over `S`. -/
theorem tsum_mul_measure_inter_eq_setLIntegral {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict S)) (M : ℝ≥0∞) :
    ∑' k : ℕ, M ^ k * μ (S ∩ {x | N ^ k < f x}) =
      ∫⁻ x in S, ∑' k : ℕ, {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => M ^ k) (f x) ∂μ := by
  have hmeas : ∀ k : ℕ, NullMeasurableSet {x | N ^ k < f x} (μ.restrict S) := fun k =>
    hf.nullMeasurableSet_preimage measurableSet_Ioi
  have hind : ∀ k : ℕ, (fun x => {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => M ^ k) (f x)) =
      {x | N ^ k < f x}.indicator fun _ => M ^ k := fun k =>
    funext fun _ => (indicator_comp_right (s := {s : ℝ≥0∞ | N ^ k < s}) f).symm
  rw [lintegral_tsum fun k => (hind k).symm ▸ aemeasurable_const.indicator₀ (hmeas k)]
  refine tsum_congr fun k => ?_
  rw [hind, lintegral_indicator_const₀ (hmeas k), Measure.restrict_apply₀ (hmeas k), inter_comm]

/-- **The dyadic layer-cake bound from above.** For `N > 1` and `p > 0`,

`∫_S fᵖ ≤ μ S + Nᵖ ∑ₖ Nᵏᵖ μ(S ∩ {Nᵏ < f})`. -/
theorem setLIntegral_rpow_le_add_mul_tsum {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S))
    (hp : 0 < p) (hN : 1 < N) :
    ∫⁻ x in S, f x ^ p ∂μ ≤
      μ S + N ^ p * ∑' k : ℕ, (N ^ p) ^ k * μ (S ∩ {x | N ^ k < f x}) := by
  have hsum : AEMeasurable (fun x => ∑' k : ℕ,
      {s : ℝ≥0∞ | N ^ k < s}.indicator (fun _ => (N ^ p) ^ k) (f x)) (μ.restrict S) :=
    (Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ioi).comp_aemeasurable hf
  rw [tsum_mul_measure_inter_eq_setLIntegral hf, ← lintegral_const_mul'' _ hsum, ← one_mul (μ S),
    ← setLIntegral_const, ← lintegral_add_left measurable_const]
  exact lintegral_mono fun x => ENNReal.rpow_le_one_add_mul_tsum_indicator hp hN (f x)

/-- **The dyadic layer-cake bound from below.** For `N > 1` and `p > 0`,

`∑ₖ Nᵏᵖ μ(S ∩ {Nᵏ < g}) ≤ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ`. -/
theorem tsum_mul_measure_inter_le_setLIntegral_rpow {g : α → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict S)) (hp : 0 < p) (hN : 1 < N) :
    ∑' k : ℕ, (N ^ p) ^ k * μ (S ∩ {x | N ^ k < g x}) ≤
      (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, g x ^ p ∂μ := by
  have hK : (1 - (N ^ p)⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow hN hp))).ne'
  rw [tsum_mul_measure_inter_eq_setLIntegral hg, ← lintegral_const_mul' _ _ hK]
  exact lintegral_mono fun x => ENNReal.tsum_indicator_le_mul_rpow hp hN (g x)

end DyadicPowers

/-- **A discrete layer-cake bound for `exp (-f)`.** For a finite measure `ν`, a function `f`
with `0 ≤ f` almost everywhere and `N : ℕ`,
`∫ x, exp (-f x) ∂ν ≤ exp (-N) ν(univ) + ∑_{j < N} exp (-j) ν {x | f x < j + 1}`. -/
theorem _root_.Filter.EventuallyLE.integral_exp_neg_le_add_sum_measureReal_setOf_lt
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (N : ℕ) :
    ∫ x, Real.exp (-f x) ∂ν ≤ Real.exp (-(N : ℝ)) * ν.real univ +
      ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ)) * ν.real {x | f x < j + 1} := by
  by_cases hint : Integrable (fun x => Real.exp (-f x)) ν
  swap
  · rw [integral_undef hint]
    positivity
  -- `f` is almost everywhere measurable, so it may be replaced by a measurable modification `g`.
  have hfm : AEMeasurable f ν :=
    (Real.measurable_log.comp_aemeasurable hint.aemeasurable).neg.congr
      (ae_of_all _ fun x => by simp)
  obtain ⟨g, hgm, hfg⟩ : ∃ g, Measurable g ∧ f =ᵐ[ν] g :=
    ⟨hfm.mk f, hfm.measurable_mk, hfm.ae_eq_mk⟩
  have hsets : ∀ j : ℕ, ν.real {x | f x < j + 1} = ν.real {x | g x < j + 1} := fun j =>
    measureReal_congr (Filter.eventuallyEqSet_iff.2 (by filter_upwards [hfg] with x hx; simp [hx]))
  rw [integral_congr_ae (hfg.mono fun x hx => by rw [hx])]
  simp_rw [hsets]
  set S : ℕ → Set α := fun j => {x | g x < j + 1}
  have hS : ∀ j, MeasurableSet (S j) := fun j => measurableSet_lt hgm measurable_const
  have hind : ∀ j : ℕ, Integrable ((S j).indicator fun _ => Real.exp (-(j : ℝ))) ν :=
    fun j => (integrable_const _).indicator (hS j)
  -- A point with `g x < N` lies in the sublevel set of height `⌊g x⌋₊ + 1`, where
  -- `exp (-g x) ≤ exp (-⌊g x⌋₊)`.
  have hpt : ∀ᵐ x ∂ν, Real.exp (-g x) ≤ Real.exp (-(N : ℝ)) +
      ∑ j ∈ Finset.range N, (S j).indicator (fun _ => Real.exp (-(j : ℝ))) x := by
    filter_upwards [hf0, hfg] with x hx hxg
    rw [hxg] at hx
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range N, (S j).indicator (fun _ => Real.exp (-(j : ℝ))) x :=
      Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    rcases lt_or_ge (g x) N with h | h
    · have hxS : x ∈ S ⌊g x⌋₊ := by
        simp only [S, mem_ofPred_eq]
        exact Nat.lt_floor_add_one (g x)
      calc Real.exp (-g x) ≤ Real.exp (-(⌊g x⌋₊ : ℝ)) :=
            Real.exp_le_exp.2 (neg_le_neg (Nat.floor_le hx))
        _ = (S ⌊g x⌋₊).indicator (fun _ => Real.exp (-(⌊g x⌋₊ : ℝ))) x :=
            (indicator_of_mem hxS fun _ => Real.exp (-(⌊g x⌋₊ : ℝ))).symm
        _ ≤ ∑ j ∈ Finset.range N, (S j).indicator (fun _ => Real.exp (-(j : ℝ))) x :=
            Finset.single_le_sum (f := fun j => (S j).indicator (fun _ => Real.exp (-(j : ℝ))) x)
              (fun j _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
              (Finset.mem_range.2 ((Nat.floor_lt hx).2 h))
        _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
    · exact (Real.exp_le_exp.2 (neg_le_neg h)).trans (le_add_of_nonneg_right hsum0)
  calc ∫ x, Real.exp (-g x) ∂ν ≤ ∫ x, (Real.exp (-(N : ℝ)) +
        ∑ j ∈ Finset.range N, (S j).indicator (fun _ => Real.exp (-(j : ℝ))) x) ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
        ((integrable_const _).add (integrable_finsetSum _ fun j _ => hind j)) hpt
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hind j),
        integral_const, integral_finsetSum _ fun j _ => hind j, smul_eq_mul, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [integral_indicator_const _ (hS j), smul_eq_mul, mul_comm]

/-- **Exponential moments from exponential tails.** Let `g ≥ 0` almost everywhere, with tails
`ν {t < g} ≤ a exp (-c t)` for all `t > 0`. Then for every `σ < c`,

`∫ exp (σ g) dν ≤ ν(univ) + a σ / (c - σ)`,

where the last term is `0` when `σ ≤ 0`. -/
theorem _root_.Filter.EventuallyLE.lintegral_exp_mul_le_of_measure_lt_le {ν : Measure α}
    {g : α → ℝ} (hg : 0 ≤ᵐ[ν] g) (hgm : AEMeasurable g ν) {a : ℝ≥0∞} {c σ : ℝ} (hσc : σ < c)
    (htail : ∀ t, 0 < t → ν {x | t < g x} ≤ a * ENNReal.ofReal (Real.exp (-(c * t)))) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (σ * g x)) ∂ν ≤
      ν univ + a * ENNReal.ofReal (σ / (c - σ)) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · -- For `σ ≤ 0` the integrand is at most `1`.
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (σ * g x)) ∂ν ≤ ∫⁻ _, 1 ∂ν := by
          refine lintegral_mono_ae (hg.mono fun x hx => ?_)
          exact ENNReal.ofReal_le_one.2
            (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ hx))
      _ = ν univ := lintegral_one
      _ ≤ _ := le_self_add
  have hcσ : 0 < c - σ := sub_pos.2 hσc
  have hcont : Continuous fun t : ℝ => σ * Real.exp (σ * t) := by fun_prop
  -- The layer-cake formula for `G (s) = exp (σ s) - 1 = ∫_0^s σ exp (σ t) dt`.
  have hG (s : ℝ) : ∫ t in (0 : ℝ)..s, σ * Real.exp (σ * t) = Real.exp (σ * s) - 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hσ.ne']
    simp [hσ.ne']
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul ν hg hgm
    (fun t _ => hcont.intervalIntegrable 0 t) (ae_of_all _ fun t => by positivity)
  -- The tail weight integrates to `σ / (c - σ)`.
  have hint : IntegrableOn (fun t => σ * Real.exp (-(c - σ) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hcσ).const_mul σ
  have hval : ∫ t in Ioi 0, σ * Real.exp (-(c - σ) * t) = σ / (c - σ) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hcσ)]
    field_simp
    simp
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (σ * g x)) ∂ν
      = ∫⁻ x, (1 + ENNReal.ofReal (∫ t in (0 : ℝ)..g x, σ * Real.exp (σ * t))) ∂ν := by
        refine lintegral_congr_ae (hg.mono fun x hx => ?_)
        dsimp only
        rw [hG, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hσ.le hx))), add_sub_cancel]
    _ = ν univ + ∫⁻ t in Ioi 0, ν {x | t < g x} * ENNReal.ofReal (σ * Real.exp (σ * t)) := by
        rw [lintegral_add_left measurable_const, lintegral_one, hlc]
    _ ≤ ν univ + ∫⁻ t in Ioi 0, a * ENNReal.ofReal (σ * Real.exp (-(c - σ) * t)) := by
        gcongr ν univ + ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        calc ν {x | t < g x} * ENNReal.ofReal (σ * Real.exp (σ * t))
            ≤ a * ENNReal.ofReal (Real.exp (-(c * t))) *
                ENNReal.ofReal (σ * Real.exp (σ * t)) := by gcongr; exact htail t ht
          _ = a * ENNReal.ofReal (σ * Real.exp (-(c - σ) * t)) := by
            have he : Real.exp (-(c * t)) * (σ * Real.exp (σ * t)) =
                σ * Real.exp (-(c - σ) * t) := by
              rw [mul_left_comm, ← Real.exp_add]
              ring_nf
            rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, he]
    _ = ν univ + a * ENNReal.ofReal (σ / (c - σ)) := by
        rw [lintegral_const_mul _ (by fun_prop), ← hval,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity)]

/-! ### The signed layer-cake representation of a real number -/

/-- `1_{t < a} - 1_{t < 0}`, as a function of `t`, is the signed indicator of the interval
between `0` and `a`. -/
theorem indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    (fun t => (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) =
      (Ico 0 a).indicator 1 - (Ico a 0).indicator 1 := by
  ext t
  simp only [Pi.sub_apply, indicator_apply, mem_Iio, mem_Ico, Pi.one_apply]
  split_ifs <;> grind

/-- The signed indicator `t ↦ 1_{t < a} - 1_{t < 0}` is Lebesgue integrable. -/
theorem integrable_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    Integrable (fun t => (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) := by
  rw [indicator_Iio_sub_indicator_Iio_zero]
  exact (integrable_indicator_Ico_one _ _).sub (integrable_indicator_Ico_one _ _)

/-- **The signed layer-cake representation of a real number:**
`∫ (1_{t < a} - 1_{t < 0}) dt = a`. -/
@[simp]
theorem integral_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    ∫ t, ((Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) = a := by
  rw [indicator_Iio_sub_indicator_Iio_zero, integral_sub' (integrable_indicator_Ico_one _ _)
    (integrable_indicator_Ico_one _ _)]
  simp [integral_indicator_one measurableSet_Ico]

/-- The `L¹` norm of the signed indicator `t ↦ 1_{t < a} - 1_{t < 0}` is `|a|`:
`∫ |1_{t < a} - 1_{t < 0}| dt = |a|`. This is stated with `|·|`, the simp-normal form of the norm
on `ℝ`, so that `simp` also evaluates the `‖·‖` form of the integral. -/
@[simp]
theorem integral_abs_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    ∫ t, |(Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t| = |a| := by
  have h : (fun t => |(Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t|) =
      (Ico 0 a).indicator 1 + (Ico a 0).indicator 1 := by
    ext t
    simp only [Pi.add_apply, indicator_apply, mem_Iio, mem_Ico, Pi.one_apply]
    split_ifs <;> grind
  rw [h, integral_add' (integrable_indicator_Ico_one _ _) (integrable_indicator_Ico_one _ _)]
  simp [integral_indicator_one measurableSet_Ico]

/-- A signed layer with an a.e. measurable endpoint and threshold is a.e. measurable. -/
theorem _root_.AEMeasurable.indicator_Iio_sub_indicator_Iio_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable
      (fun z ↦ ((Iio (f z)).indicator (1 : ℝ → ℝ) (g z) - (Iio 0).indicator 1 (g z))) μ := by
  simp only [indicator_apply, mem_Iio, Pi.one_apply]
  exact (aemeasurable_const.indicator₀ (nullMeasurableSet_lt hg hf)).sub
    (aemeasurable_const.indicator₀ (nullMeasurableSet_lt hg aemeasurable_const))

section SignedLayers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {X Y : Ω → ℝ}

omit [SFinite P] in
/-- The signed layer of an integrable function is jointly integrable in the sample and threshold. -/
theorem _root_.MeasureTheory.Integrable.integrable_prod_indicator_Iio_sub_indicator_Iio_zero
    (hX : Integrable X P) :
    Integrable (fun z : Ω × ℝ ↦
      (Iio (X z.1)).indicator (1 : ℝ → ℝ) z.2 - (Iio 0).indicator 1 z.2) (P.prod volume) := by
  refine (integrable_prod_iff
    (hX.aemeasurable.comp_fst.indicator_Iio_sub_indicator_Iio_zero
      measurable_snd.aemeasurable).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact ae_of_all _ fun ω ↦ integrable_indicator_Iio_sub_indicator_Iio_zero (X ω)
  · simpa using hX.abs

/-- The averaged signed layer is integrable over the threshold line. -/
theorem _root_.MeasureTheory.Integrable.integrable_integral_indicator_Iio_sub_indicator_Iio_zero
    (hX : Integrable X P) :
    Integrable (fun t ↦ ∫ ω, ((Iio (X ω)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) ∂P) :=
  (hX.integrable_prod_indicator_Iio_sub_indicator_Iio_zero).integral_prod_right

/-- Integrating the averaged signed layer recovers the integral of the function. -/
theorem _root_.MeasureTheory.Integrable.integral_integral_indicator_Iio_sub_indicator_Iio_zero
    (hX : Integrable X P) :
    (∫ t, ∫ ω, ((Iio (X ω)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) ∂P) =
      ∫ ω, X ω ∂P := by
  have h := hX.integrable_prod_indicator_Iio_sub_indicator_Iio_zero
  rw [← integral_prod_symm _ h, integral_prod _ h]
  simp

omit [SFinite P] in
/-- The product of two signed layers is jointly integrable in the sample and both thresholds
when the underlying functions are a.e. measurable and their product is integrable. -/
theorem _root_.AEMeasurable.integrable_prod_indicator_Iio_sub_indicator_Iio_zero_mul
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (X * Y) P) :
    Integrable (fun z : Ω × ℝ × ℝ ↦
      ((Iio (X z.1)).indicator (1 : ℝ → ℝ) z.2.1 - (Iio 0).indicator 1 z.2.1) *
      ((Iio (Y z.1)).indicator (1 : ℝ → ℝ) z.2.2 - (Iio 0).indicator 1 z.2.2))
      (P.prod volume) := by
  let layer : ℝ → ℝ → ℝ := fun a t ↦ ((Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t)
  let f := fun z : Ω × ℝ × ℝ ↦ layer (X z.1) z.2.1 * layer (Y z.1) z.2.2
  have hm : AEMeasurable f (P.prod volume) :=
    (hX.comp_fst.indicator_Iio_sub_indicator_Iio_zero (by fun_prop)).mul
      (hY.comp_fst.indicator_Iio_sub_indicator_Iio_zero (by fun_prop))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact ae_of_all _ fun ω ↦ (integrable_indicator_Iio_sub_indicator_Iio_zero (X ω)).mul_prod
      (integrable_indicator_Iio_sub_indicator_Iio_zero (Y ω))
  · refine hXY.abs.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [f, norm_mul, Measure.volume_eq_prod]
    rw [integral_prod_mul (fun s ↦ ‖layer (X ω) s‖) (fun t ↦ ‖layer (Y ω) t‖)]
    simp [layer, abs_mul]

/-- The averaged product of signed layers is integrable over the threshold plane. -/
theorem _root_.AEMeasurable.integrable_integral_indicator_Iio_sub_indicator_Iio_zero_mul
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (X * Y) P) :
    Integrable (fun p : ℝ × ℝ ↦ ∫ ω,
      ((Iio (X ω)).indicator (1 : ℝ → ℝ) p.1 - (Iio 0).indicator 1 p.1) *
      ((Iio (Y ω)).indicator (1 : ℝ → ℝ) p.2 - (Iio 0).indicator 1 p.2) ∂P) :=
  (hX.integrable_prod_indicator_Iio_sub_indicator_Iio_zero_mul hY hXY).integral_prod_right

/-- Integrating the averaged product of signed layers recovers the integral of the product.
Only the product needs to be integrable. -/
theorem _root_.AEMeasurable.integral_integral_indicator_Iio_sub_indicator_Iio_zero_mul
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (X * Y) P) :
    (∫ p : ℝ × ℝ, ∫ ω,
      ((Iio (X ω)).indicator (1 : ℝ → ℝ) p.1 - (Iio 0).indicator 1 p.1) *
      ((Iio (Y ω)).indicator (1 : ℝ → ℝ) p.2 - (Iio 0).indicator 1 p.2) ∂P) =
      ∫ ω, (X * Y) ω ∂P := by
  have h := hX.integrable_prod_indicator_Iio_sub_indicator_Iio_zero_mul hY hXY
  rw [← integral_prod_symm _ h, integral_prod _ h]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun s ↦ (Iio (X ω)).indicator (1 : ℝ → ℝ) s - (Iio 0).indicator 1 s)
    (fun t ↦ (Iio (Y ω)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t)]
  simp

end SignedLayers

/-! ### Real-power moments and weighted tails -/

section WeightedTail

open Filter Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Ω → ℝ} {p : ℝ}

omit [IsFiniteMeasure μ] in
/-- The real-valued strict tail weighted by a real power is measurable in the threshold.
No measurability of `f` or finiteness of `μ` is required. -/
theorem measurable_weighted_tail (f : Ω → ℝ) (p : ℝ) :
    Measurable fun t : ℝ ↦ μ.real {x | t < f x} * t ^ (p - 1) := by
  have hm : Measurable fun t : ℝ ↦ μ {x | t < f x} :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
  exact hm.ennreal_toReal.mul (by fun_prop)

/-- The layer-cake integrability test for positive real powers on a finite measure space.
The function may be nonnegative only almost everywhere. -/
theorem integrable_rpow_iff_integrableOn_weighted_tail
    (hf : AEMeasurable f μ) (hfn : 0 ≤ᵐ[μ] f) (hp : 0 < p) :
    Integrable (fun x ↦ f x ^ p) μ ↔
      IntegrableOn (fun t : ℝ ↦ μ.real {x | t < f x} * t ^ (p - 1)) (Ioi 0) := by
  have hpow : AEStronglyMeasurable (fun x ↦ f x ^ p) μ :=
    (hf.pow_const p).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ f x ^ p := hfn.mono fun _ hx ↦ rpow_nonneg hx _
  rw [← lintegral_ofReal_ne_top_iff_integrable hpow hnonneg,
    ← lt_top_iff_ne_top,
    lintegral_rpow_eq_lintegral_meas_lt_mul μ hfn hf hp]
  have heq : (∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} * ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (μ.real {x | t < f x} * t ^ (p - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [heq, ENNReal.mul_lt_top_iff]
  have htail : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ μ.real {x | t < f x} * t ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg measureReal_nonneg (rpow_nonneg ht.le _)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_weighted_tail f p).aestronglyMeasurable htail, ← lt_top_iff_ne_top]
  simp only [ENNReal.ofReal_lt_top, true_and, ENNReal.ofReal_eq_zero, not_le.mpr hp,
    false_or, or_iff_left_iff_imp]
  intro hz
  rw [hz]
  exact ENNReal.zero_lt_top

/-- On a finite measure space, the tail weighted by `t ^ (p - 1)` is integrable over every
bounded interval `(0, b]` when `0 < p`, without any measurability assumption on `f`. -/
theorem integrableOn_weighted_tail_Ioc (f : Ω → ℝ) (hp : 0 < p) {b : ℝ} :
    IntegrableOn (fun t : ℝ ↦ μ.real {x | t < f x} * t ^ (p - 1)) (Ioc 0 b) := by
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
  refine (hpow.const_mul (μ.real univ)).mono'
    (measurable_weighted_tail f p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg measureReal_nonneg (rpow_nonneg ht.1.le _))]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (rpow_nonneg ht.1.le _)

/-- On a finite measure space, only the behavior of the weighted tail at infinity matters
for the existence of a positive real-power moment. -/
theorem integrable_rpow_iff_integrableAtFilter_weighted_tail
    (hf : AEMeasurable f μ) (hfn : 0 ≤ᵐ[μ] f) (hp : 0 < p) :
    Integrable (fun x ↦ f x ^ p) μ ↔
      IntegrableAtFilter (fun t : ℝ ↦ μ.real {x | t < f x} * t ^ (p - 1)) atTop := by
  rw [integrable_rpow_iff_integrableOn_weighted_tail hf hfn hp]
  constructor
  · intro h
    exact ⟨Ioi 0, Ioi_mem_atTop 0, h⟩
  · rintro ⟨s, hs, hint⟩
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    have htail : IntegrableOn (fun t : ℝ ↦ μ.real {x | t < f x} * t ^ (p - 1))
        (Ioi (max b 0)) :=
      hint.mono_set fun t ht ↦ hb t ((le_max_left b 0).trans ht.le)
    have hbounded := integrableOn_weighted_tail_Ioc (μ := μ) (b := max b 0) f hp
    have hcover : Ioc 0 (max b 0) ∪ Ioi (max b 0) = Ioi 0 :=
      Ioc_union_Ioi_eq_Ioi (le_max_right b 0)
    rw [← hcover]
    exact hbounded.union htail

end WeightedTail

section AffineDomination

/-- **Affine domination extends from sets to functions.** If `μ s ≤ c * ν s + δ` for every
measurable set `s`, then `∫⁻ f ∂μ ≤ c * ∫⁻ f ∂ν + δ` for every function `f` with values at
most `1`: the additive constant `δ` is not multiplied.

Adapted from the first stage of the proof of `CKSD.isDifferentiallyPrivate_compProd` in lean-CKSD
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Basic.lean`. -/
theorem lintegral_le_mul_lintegral_add_of_forall_measure_le {μ ν : Measure α} {c δ : ℝ≥0∞}
    (h : ∀ s, MeasurableSet s → μ s ≤ c * ν s + δ) {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, f x ∂ν + δ := by
  -- Reduce to a measurable minorant with the same `μ`-integral.
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  have hlevel : ∀ t : ℝ, μ {x | ENNReal.ofReal t ≤ g x} ≤
      c * ν {x | ENNReal.ofReal t ≤ g x} + (Iic (1 : ℝ)).indicator (fun _ ↦ δ) t := by
    intro t
    by_cases ht : t ≤ 1
    · rw [indicator_of_mem (mem_Iic.2 ht)]
      exact h _ (measurableSet_le measurable_const hg)
    · have hempty : {x | ENNReal.ofReal t ≤ g x} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have : ENNReal.ofReal t ≤ 1 := (mem_ofPred_eq ▸ hx).trans ((hgf x).trans (hf x))
        exact ht (by simpa using this)
      simp [hempty]
  have hδ : ∫⁻ t in Ioi 0, (Iic (1 : ℝ)).indicator (fun _ ↦ δ) t ≤ δ := by
    simp [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi]
  calc ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t ≤ g x} := by
        rw [hfg, lintegral_eq_lintegral_measure_ofReal_le μ hg.aemeasurable]
    _ ≤ ∫⁻ t in Ioi 0, (c * ν {x | ENNReal.ofReal t ≤ g x} +
          (Iic (1 : ℝ)).indicator (fun _ ↦ δ) t) := lintegral_mono hlevel
    _ = c * (∫⁻ t in Ioi 0, ν {x | ENNReal.ofReal t ≤ g x}) +
          ∫⁻ t in Ioi 0, (Iic (1 : ℝ)).indicator (fun _ ↦ δ) t := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iic),
          lintegral_const_mul c (Antitone.measurable (f := fun t : ℝ ↦
            ν {x | ENNReal.ofReal t ≤ g x}) fun t t' htt' ↦ measure_mono
              fun x hx ↦ (ENNReal.ofReal_le_ofReal htt').trans hx)]
    _ ≤ c * ∫⁻ x, g x ∂ν + δ := by
        rw [lintegral_eq_lintegral_measure_ofReal_le ν hg.aemeasurable]
        exact add_le_add_right hδ _
    _ ≤ c * ∫⁻ x, f x ∂ν + δ := by gcongr with x; exact hgf x

end AffineDomination

section GoodLambda

variable {μ : Measure α}

/-- **Distributional domination integrates.** Let `M` and `B` be almost everywhere measurable
`ℝ≥0∞`-valued functions. If for every `t > 0`

`μ {M > θ t} ≤ η μ {M > t} + μ {B > δ t}`,

then `∫ (M / θ) ^ p ≤ η ∫ M ^ p + ∫ (B / δ) ^ p` for every `0 ≤ p`. No condition is placed on
`θ`, `δ` or `η`. -/
theorem lintegral_div_rpow_le_of_measure_lt_le {M B : α → ℝ≥0∞} (hM : AEMeasurable M μ)
    (hB : AEMeasurable B μ) {p : ℝ} (hp : 0 ≤ p) {θ δ η : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 0 < t → μ {x | θ * t < M x} ≤
      η * μ {x | (t : ℝ≥0∞) < M x} + μ {x | δ * t < B x}) :
    ∫⁻ x, (M x / θ) ^ p ∂μ ≤ η * ∫⁻ x, M x ^ p ∂μ + ∫⁻ x, (B x / δ) ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  -- The superlevel sets of `u / c` at `t` are those of `u` at `c t`.
  have hlevel {c : ℝ≥0∞} (u : α → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
      {x | ENNReal.ofReal t < u x / c} = {x | c * ENNReal.ofReal t < u x} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top)
      (.inr (ENNReal.ofReal_pos.2 ht).ne'), mul_comm]
  have hmeas : Measurable fun t ↦ μ {x | ENNReal.ofReal t < M x} * w t :=
    (μ.measurable_measure_ofReal_lt M).mul (by fun_prop)
  -- Integrate the hypothesis against `p t ^ (p - 1) dt`, by the layer-cake formula.
  calc ∫⁻ x, (M x / θ) ^ p ∂μ
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < M x / θ} * w t :=
        μ.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (η * (μ {x | ENNReal.ofReal t < M x} * w t) +
            μ {x | ENNReal.ofReal t < B x / δ} * w t) := by
        gcongr ENNReal.ofReal p * ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [hlevel M ht, hlevel B ht, ← mul_assoc, ← add_mul]
        gcongr
        rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
        exact h _ (NNReal.coe_pos.1 ht)
    _ = η * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < M x} * w t) +
          ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < B x / δ} * w t := by
        rw [lintegral_add_left (hmeas.const_mul η), lintegral_const_mul _ hmeas]
        ring
    _ = η * ∫⁻ x, M x ^ p ∂μ + ∫⁻ x, (B x / δ) ^ p ∂μ := by
        rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hM hp,
          lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ (hB.div_const δ) hp]

/-- **Good-`λ` inequalities integrate to `Lᵖ` bounds.** Let `M` and `B` be almost everywhere
measurable `ℝ≥0∞`-valued functions, `0 ≤ p` and `0 < θ < ∞`. Suppose that `M` rarely exceeds
`θ t` where `B` is at most `δ t`, compared with the size of `{M > t}`:

`μ {M > θ t, B ≤ δ t} ≤ η μ {M > t}` for every `t > 0`.

If `η θ ^ p < 1` and `∫ M ^ p < ∞`, then

`∫ M ^ p ≤ (1 - η θ ^ p)⁻¹ (θ / δ) ^ p ∫ B ^ p`.

No condition is placed on `δ`. For `0 < p`, if `δ = 0` the right side is infinite unless `B = 0`
almost everywhere, and if `δ = ∞` it vanishes. For `0 < p` the finiteness of `∫ M ^ p` cannot be
dropped: for `θ > 1`, `0 < η < θ⁻ᵖ` and `B = 0`, the constant function `M = 1` on a space of
infinite measure satisfies the hypothesis but not the conclusion. (For `p = 0` both integrals
equal `μ univ`, so the conclusion holds trivially.)

This is the integration step of the good-`λ` method of Burkholder and Gundy (D. L. Burkholder and
R. F. Gundy, *Extrapolation and interpolation of quasi-linear operators on martingales*, Acta Math.
124 (1970), 249–304); see also T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in
Banach Spaces I*, Springer, 2016, §3.5. -/
theorem lintegral_rpow_le_of_goodLambda {M B : α → ℝ≥0∞} (hM : AEMeasurable M μ)
    (hB : AEMeasurable B μ) {p : ℝ} (hp : 0 ≤ p) {θ δ η : ℝ≥0∞} (hθ₀ : θ ≠ 0) (hθ : θ ≠ ∞)
    (h : ∀ t : ℝ≥0, 0 < t →
      μ {x | θ * t < M x ∧ B x ≤ δ * t} ≤ η * μ {x | (t : ℝ≥0∞) < M x})
    (hηθ : η * θ ^ p < 1) (hMp : ∫⁻ x, M x ^ p ∂μ ≠ ∞) :
    ∫⁻ x, M x ^ p ∂μ ≤ (1 - η * θ ^ p)⁻¹ * (θ / δ) ^ p * ∫⁻ x, B x ^ p ∂μ := by
  set X := ∫⁻ x, M x ^ p ∂μ
  set Y := ∫⁻ x, B x ^ p ∂μ
  -- The distributional form of the hypothesis: `{M > θ t} ⊆ {M > θ t, B ≤ δ t} ∪ {B > δ t}`.
  have hsplit (t : ℝ≥0) (ht : 0 < t) : μ {x | θ * t < M x} ≤
      η * μ {x | (t : ℝ≥0∞) < M x} + μ {x | δ * t < B x} := by
    calc μ {x | θ * t < M x}
        ≤ μ ({x | θ * t < M x ∧ B x ≤ δ * t} ∪ {x | δ * t < B x}) :=
          measure_mono fun x hx ↦ (le_or_gt (B x) _).imp (⟨hx, ·⟩) id
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (h t ht) le_rfl)
  have hscale (u : α → ℝ≥0∞) (hu : AEMeasurable u μ) (c : ℝ≥0∞) :
      ∫⁻ x, (u x / c) ^ p ∂μ = (c ^ p)⁻¹ * ∫⁻ x, u x ^ p ∂μ := by
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp, div_eq_mul_inv]
    rw [lintegral_mul_const'' _ (hu.pow_const p), mul_comm]
  -- `θ⁻ᵖ ∫ M ^ p ≤ η ∫ M ^ p + δ⁻ᵖ ∫ B ^ p`.
  have key : (θ ^ p)⁻¹ * X ≤ η * X + (δ ^ p)⁻¹ * Y := by
    simpa only [hscale M hM, hscale B hB] using
      lintegral_div_rpow_le_of_measure_lt_le hM hB hp hsplit
  -- Multiplying by `θ ^ p` and absorbing the finite term `η θ ^ p ∫ M ^ p`.
  have habs : X ≤ η * θ ^ p * X + (θ / δ) ^ p * Y := by
    have hθp₀ : θ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hθ₀) hθ).ne'
    have hθp : θ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp hθ
    calc X = θ ^ p * ((θ ^ p)⁻¹ * X) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hθp₀ hθp, one_mul]
      _ ≤ θ ^ p * (η * X + (δ ^ p)⁻¹ * Y) := by gcongr
      _ = η * θ ^ p * X + (θ / δ) ^ p * Y := by
          rw [ENNReal.div_rpow_of_nonneg _ _ hp, div_eq_mul_inv]
          ring
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv (tsub_pos_of_lt hηθ).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top), ENNReal.sub_mul fun _ _ ↦ hMp, one_mul]
  exact tsub_le_iff_right.2 (habs.trans_eq (add_comm _ _))

/-- **Good-`λ` inequalities integrate to `Lᵖ` bounds**, in terms of `eLpNorm`: for
`0 < p < ∞`, `0 < θ < ∞`, `η θ ^ p < 1` and `‖M‖_p < ∞`, the hypothesis

`μ {M > θ t, B ≤ δ t} ≤ η μ {M > t}` for every `t > 0`

gives `‖M‖_p ≤ (1 - η θ ^ p) ^ (-1 / p) (θ / δ) ‖B‖_p`. When `η θ ^ p ≤ 1 / 2` this constant is at
most `2 ^ (1 / p) θ / δ`. This is `TauCeti.lintegral_rpow_le_of_goodLambda` raised to the power
`1 / p`. -/
theorem eLpNorm_le_of_goodLambda {M B : α → ℝ≥0∞} (hM : AEMeasurable M μ)
    (hB : AEMeasurable B μ) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) {θ δ η : ℝ≥0∞}
    (hθ₀ : θ ≠ 0) (hθ : θ ≠ ∞)
    (h : ∀ t : ℝ≥0, 0 < t →
      μ {x | θ * t < M x ∧ B x ≤ δ * t} ≤ η * μ {x | (t : ℝ≥0∞) < M x})
    (hηθ : η * θ ^ p.toReal < 1) (hMp : eLpNorm M p μ ≠ ∞) :
    eLpNorm M p μ ≤ (1 - η * θ ^ p.toReal)⁻¹ ^ p.toReal⁻¹ * (θ / δ) * eLpNorm B p μ := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hM.aestronglyMeasurable] at hMp ⊢
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hB.aestronglyMeasurable]
  simp only [eNorm_eq_self, one_div] at hMp ⊢
  have hMp' : ∫⁻ x, M x ^ p.toReal ∂μ ≠ ∞ := fun htop ↦ by
    simp [htop, hp'] at hMp
  calc (∫⁻ x, M x ^ p.toReal ∂μ) ^ p.toReal⁻¹
      ≤ ((1 - η * θ ^ p.toReal)⁻¹ * (θ / δ) ^ p.toReal * ∫⁻ x, B x ^ p.toReal ∂μ) ^
          p.toReal⁻¹ := by
        gcongr
        exact lintegral_rpow_le_of_goodLambda hM hB hp'.le hθ₀ hθ h hηθ hMp'
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp'.le),
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp'.le),
          ENNReal.rpow_rpow_inv hp'.ne']

end GoodLambda

end TauCeti

namespace MeasureTheory.Measure

/-- The integral of the shifted tail of a half-line measure is the extended integral of
its truncated distance above the threshold. No finiteness or normalization is required. -/
theorem lintegral_Ioi_tail_add (F : Measure ℝ≥0) (x : ℝ≥0) :
    (∫⁻ t : ℝ in Ioi 0, F (Ioi (t.toNNReal + x))) =
      ∫⁻ u, ((u - x : ℝ≥0) : ℝ≥0∞) ∂F := by
  have hlayer := lintegral_eq_lintegral_meas_lt F
    (f := fun u : ℝ≥0 => ((u - x : ℝ≥0) : ℝ))
    (ae_of_all _ fun u => NNReal.coe_nonneg _) (by fun_prop)
  simp only [ENNReal.ofReal_coe_nnreal] at hlayer
  rw [hlayer]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext u
  simp only [mem_Ioi, mem_ofPred_eq, ← Real.toNNReal_lt_iff_lt_coe ht.le,
    lt_tsub_iff_right]

/-- A finite extended first moment makes every shifted tail integrable on the positive
half-line. The measure need not be finite or normalized. -/
theorem integrableOn_Ioi_measureReal_tail_add (F : Measure ℝ≥0) (x : ℝ≥0)
    (hmean : (∫⁻ u, (u : ℝ≥0∞) ∂F) ≠ ∞) :
    IntegrableOn (fun t : ℝ => F.real (Ioi (t.toNNReal + x))) (Ioi 0) := by
  have hm : Measurable fun t : ℝ => F (Ioi (t.toNNReal + x)) :=
    Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi (by gcongr))
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [lintegral_Ioi_tail_add]
  exact ne_top_of_le_ne_top hmean
    (lintegral_mono fun u => ENNReal.coe_le_coe.mpr (tsub_le_self : u - x ≤ u))

end MeasureTheory.Measure

/-! ### Stop-loss transforms on the real line -/

namespace TauCeti

/-- For `s ≥ 0`, the superlevel set `{x | s < (x - t)⁺}` is `Ioi (t + s)`. -/
theorem setOf_lt_max_sub_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    {x : ℝ | s < max (x - t) 0} = Ioi (t + s) := by
  ext x
  simp only [mem_ofPred_eq, lt_max_iff, mem_Ioi]
  exact ⟨fun h ↦ h.elim (by intro; linarith) fun h ↦ absurd h (not_lt.2 hs),
    fun h ↦ Or.inl (by linarith)⟩

end TauCeti

namespace MeasureTheory.Integrable

/-- The positive part `(x - t)⁺` is integrable for a measure on `ℝ` under which `id` is integrable
and `Ioi t` has finite measure: it vanishes off `Ioi t` and is at most `|x| + |t|` on it. -/
theorem max_sub_zero {ρ : Measure ℝ} (hρ : Integrable id ρ) {t : ℝ}
    (ht : ρ (Ioi t) ≠ ∞) : Integrable (fun x ↦ max (x - t) 0) ρ := by
  have hb : Integrable ((Ioi t).indicator fun x ↦ |x| + |t|) ρ :=
    (hρ.abs.integrableOn.add (integrableOn_const ht)).integrable_indicator measurableSet_Ioi
  refine hb.mono' ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioi t
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (le_max_right _ _),
      max_eq_left (sub_nonneg.2 (le_of_lt hx))]
    linarith [le_abs_self x, neg_abs_le t]
  · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.2 (not_lt.1 hx)), norm_zero]

/-- **Layer-cake formula for the stop-loss transform.** If `(x - t)⁺` is integrable, then
`∫ (x - t)⁺ dρ = ∫ s in Ioi 0, ρ.real (Ioi (t + s))`. -/
theorem integral_max_sub_zero_eq_integral_measureReal_Ioi {ρ : Measure ℝ} {t : ℝ}
    (hf : Integrable (fun x ↦ max (x - t) 0) ρ) :
    ∫ x, max (x - t) 0 ∂ρ = ∫ s in Ioi 0, ρ.real (Ioi (t + s)) := by
  rw [hf.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
    simp only [TauCeti.setOf_lt_max_sub_zero hs.le]

/-- If the positive part `(x - t)⁺` is integrable, the shifted real-valued tail is
integrable over the positive half-line. No finiteness of the measure is required. -/
theorem integrableOn_measureReal_Ioi_add {ρ : Measure ℝ} {t : ℝ}
    (hf : Integrable (fun x ↦ max (x - t) 0) ρ) :
    IntegrableOn (fun s ↦ ρ.real (Ioi (t + s))) (Ioi 0) := by
  have hfin : ∫⁻ s in Ioi 0, ρ (Ioi (t + s)) < ∞ := by
    rw [← setLIntegral_congr_fun (f := fun s ↦ ρ {x | s < max (x - t) 0}) measurableSet_Ioi
      fun s (hs : 0 < s) ↦ by dsimp only; rw [TauCeti.setOf_lt_max_sub_zero hs.le],
      ← lintegral_eq_lintegral_meas_lt (f := fun x ↦ max (x - t) 0) ρ
      (ae_of_all _ fun _ ↦ le_max_right _ _) hf.aemeasurable]
    exact hf.lintegral_lt_top
  have hm : Measurable fun s ↦ ρ (Ioi (t + s)) :=
    Antitone.measurable fun a b hab ↦ measure_mono (Ioi_subset_Ioi (by linarith))
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne

/-- The lower integral of `ENNReal.ofReal ∘ f` is the integral of the positive part `f⁺`, for an
integrable real function `f`. -/
theorem lintegral_ofReal_eq_ofReal_integral_max_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun _ ↦ le_max_right _ _)]
  simp [ENNReal.ofReal_max]

/-- Against a probability law with a finite first moment, `∫ (t - x)⁺ = ∫ (x - t)⁺ - (m - t)`,
where `m` is the mean. -/
theorem integral_max_const_sub_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (t : ℝ) :
    ∫ x, max (t - x) 0 ∂ρ = ∫ x, max (x - t) 0 ∂ρ - (∫ x, x ∂ρ - t) := by
  have hid : Integrable (fun x : ℝ ↦ x) ρ := hρ
  have hlin : Integrable (fun x : ℝ ↦ x - t) ρ := hid.sub (integrable_const t)
  have hsplit : ∀ x : ℝ, max (t - x) 0 = max (x - t) 0 - (x - t) := fun x ↦ by
    have h := max_zero_sub_max_neg_zero_eq_self (x - t)
    rw [neg_sub] at h
    linarith
  simp_rw [hsplit]
  rw [integral_sub (hρ.max_sub_zero (measure_ne_top _ _)) hlin, integral_sub hid
    (integrable_const t), integral_const, probReal_univ, one_smul]

open Filter Topology in
/-- **The tail mass as a derivative of the stop-loss transform.** For a finite measure on `ℝ`
with a finite first moment, the difference quotients `(π(t) - π(t + h)) / h` of the stop-loss
transform `π(t) = ∫ (x - t)⁺` converge to the mass of `(t, ∞)` as `h = 1 / (n + 1) → 0`. -/
theorem tendsto_mul_sub_integral_max_sub_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : Integrable id ρ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (∫ x, max (x - t) 0 ∂ρ -
      ∫ x, max (x - (t + 1 / (n + 1))) 0 ∂ρ)) atTop (𝓝 (ρ.real (Ioi t))) := by
  -- The ramps `(n + 1) ((x - t)⁺ - (x - t - 1 / (n + 1))⁺)` are bounded by `1` and converge to
  -- the indicator of `(t, ∞)`.
  have hF : ∀ n : ℕ, (n + 1 : ℝ) * (∫ x, max (x - t) 0 ∂ρ -
      ∫ x, max (x - (t + 1 / (n + 1))) 0 ∂ρ) =
        ∫ x, (n + 1 : ℝ) * (max (x - t) 0 - max (x - (t + 1 / (n + 1))) 0) ∂ρ := fun n ↦ by
    rw [integral_const_mul, integral_sub (hρ.max_sub_zero (measure_ne_top _ _))
      (hρ.max_sub_zero (measure_ne_top _ _))]
  simp_rw [hF, ← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ by fun_prop)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have hramp := abs_max_sub_max_le_abs (x - t) (x - (t + 1 / (n + 1))) 0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    rw [show x - t - (x - (t + 1 / (n + 1))) = 1 / (n + 1) by ring, abs_of_pos hpos] at hramp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc (n + 1 : ℝ) * |max (x - t) 0 - max (x - (t + 1 / (n + 1))) 0|
        ≤ (n + 1) * (1 / (n + 1)) := mul_le_mul_of_nonneg_left hramp hn.le
      _ = 1 := by field_simp
  · rcases le_or_gt x t with hxt | hxt
    · rw [indicator_of_notMem (show x ∉ Ioi t from not_lt.2 hxt)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [max_eq_right (sub_nonpos.2 hxt), max_eq_right (sub_nonpos.2 (hxt.trans
        (le_add_of_nonneg_right (by positivity)))), sub_self, mul_zero]
    · rw [indicator_of_mem (show x ∈ Ioi t from hxt), Pi.one_apply]
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hxt)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hle : 1 / ((n : ℝ) + 1) ≤ x - t := (Nat.one_div_le_one_div hn).trans hN.le
      dsimp only
      rw [max_eq_left (sub_nonneg.2 hxt.le), max_eq_left (by linarith)]
      field_simp
      ring

end MeasureTheory.Integrable

namespace MeasureTheory

/-- For a finite measure on `ℝ`, the function `x ↦ (-x - z)⁺` is integrable exactly when the
negative part `x ↦ (-x)⁺` is: the two differ by at most `|z|`. -/
theorem integrable_max_neg_sub_iff {μ : Measure ℝ} [IsFiniteMeasure μ] (z : ℝ) :
    Integrable (fun x ↦ max (-x - z) 0) μ ↔ Integrable (fun x ↦ max (-x) 0) μ := by
  -- moving the threshold from `a` to `b` changes the positive part by at most `|a - b|`
  have key {a b : ℝ} (h : Integrable (fun x ↦ max (-x - a) 0) μ) :
      Integrable (fun x ↦ max (-x - b) 0) μ := by
    refine (h.add (integrable_const |a - b|)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply]
    exact max_le (by linarith [le_max_left (-x - a) 0, le_abs_self (a - b)]) (by positivity)
  constructor <;> intro h
  · simpa only [sub_zero] using key (b := 0) h
  · exact key (a := 0) (by simpa only [sub_zero] using h)

namespace Integrable

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- **Lower bound for an increment of `z ↦ ∫ (-x - z)⁺ dμ`.** For a finite measure on `ℝ` with
integrable negative part and all `z`, `z'`, the integral at `z'` exceeds the integral at `z` by at
least `(z - z') μ (-∞, -z]`. -/
theorem mul_measureReal_Iic_le_integral_max_neg_sub_sub
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (z z' : ℝ) :
    (z - z') * μ.real (Iic (-z)) ≤
      ∫ x, max (-x - z') 0 ∂μ - ∫ x, max (-x - z) 0 ∂μ := by
  have hint (y : ℝ) := (integrable_max_neg_sub_iff (μ := μ) y).2 hμ
  rw [← integral_sub (hint z') (hint z), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Iic]
  refine integral_mono ((integrable_const _).indicator measurableSet_Iic)
    ((hint z').sub (hint z)) fun x ↦ ?_
  simp only [indicator_apply, mem_Iic]
  split_ifs with hx
  · rw [max_eq_left (by linarith : 0 ≤ -x - z)]
    linarith [le_max_left (-x - z') 0]
  · rw [max_eq_right (by linarith : -x - z ≤ 0), sub_zero]
    exact le_max_right _ _

/-- **Upper bound for an increment of `z ↦ ∫ (-x - z)⁺ dμ`.** For a finite measure on `ℝ` with
integrable negative part and all `z`, `z'`, the integral at `z'` exceeds the integral at `z` by at
most `(z - z') μ (-∞, -z')`. -/
theorem integral_max_neg_sub_sub_le_mul_measureReal_Iio
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (z z' : ℝ) :
    ∫ x, max (-x - z') 0 ∂μ - ∫ x, max (-x - z) 0 ∂μ ≤ (z - z') * μ.real (Iio (-z')) := by
  have hint (y : ℝ) := (integrable_max_neg_sub_iff (μ := μ) y).2 hμ
  rw [← integral_sub (hint z') (hint z), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Iio]
  refine integral_mono ((hint z').sub (hint z))
    ((integrable_const _).indicator measurableSet_Iio) fun x ↦ ?_
  simp only [indicator_apply, mem_Iio]
  split_ifs with hx
  · rw [max_eq_left (by linarith : 0 ≤ -x - z')]
    linarith [le_max_left (-x - z) 0]
  · rw [max_eq_right (by linarith : -x - z' ≤ 0), zero_sub, neg_nonpos]
    exact le_max_right _ _

end Integrable

end MeasureTheory
