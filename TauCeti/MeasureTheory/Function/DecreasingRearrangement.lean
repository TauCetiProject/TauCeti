/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- Proof-only: the radial retraction realizing the infimum in the `K`-functional formula.
import TauCeti.Analysis.Normed.Module.Ball.Retraction
-- Proof-only: the layer-cake formula for powers of an `ℝ≥0∞`-valued function.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
-- Proof-only: right continuity of the distribution function `t ↦ μ {t < f}`.
import TauCeti.MeasureTheory.Measure.Continuity
-- Proof-only: bounds of antitone functions by dyadic step functions.
import TauCeti.Analysis.SpecificLimits.DyadicSum
-- Proof-only: Minkowski's inequality for series of step functions.
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates

/-!
# The decreasing rearrangement of a function on a measure space

For a measure `μ` on `α` and `f : α → ℝ≥0∞`, the decreasing rearrangement
`μ.decreasingRearrangement f : ℝ → ℝ≥0∞` is the nonincreasing function on `(0, ∞)` with the same
distribution as `f`:

`f* s = sup {c | s < μ {f > c}} = inf {c | μ {f > c} ≤ s}`.

The measure `μ` is arbitrary: no σ-finiteness, measurability or finiteness hypothesis enters the
definition, and `f* s = ∞` exactly when `ENNReal.ofReal s < μ {f > c}` for every finite level
`c`. For `s ≤ 0` the value
is the essential supremum of `f`, which is also the limit of `f* s` as `s ↓ 0`. For the counting
measure on a finite type, `f* s` is the entry of index `⌊s⌋` in the list of values of `f` sorted
in decreasing order, and `0` beyond its length. The decreasing rearrangement is the commutative
case of the generalized singular numbers `μ_t(x)` of Fack and Kosaki.

The defining property is the generalized-inverse relation `c < f* s ↔ s < μ {f > c}`
(`MeasureTheory.Measure.lt_decreasingRearrangement_iff`). It makes `f*` antitone and right
continuous, and equimeasurable with `f` for Lebesgue measure on `(0, ∞)`, so that `f*` has the same
`Lᵖ` norms as `f`. Sums and products obey the shifted bounds `(f + g)* (s + t) ≤ f* s + g* t` and
`(f g)* (s + t) ≤ f* s g* t`, and rearrangement commutes with multiplication by and subtraction
of constants. Rearrangement commutes with countable directed suprema, so `f n ↑ g` almost
everywhere gives `(f n)* ↑ g*` and `∫ (f n)* ↑ ∫ g*`: integrals of the rearrangement have the
Fatou property.

The main result is the formula for Peetre's `K`-functional of the couple `(L¹, L∞)`:

`∫₀ᵗ f* = inf {‖f₀‖₁ + t ‖f₁‖_∞ | f = f₀ + f₁}`.

The infimum is attained by the radial retraction of `f` at the level `f* t`, and equals the
infimum over `c ≥ 0` of `∫ (f - c)⁺ + t c`. This identifies the `K`-functional of `(L¹, L∞)` with
the integral of the rearrangement; the real interpolation spaces of `(L¹, L∞)` are computed
from it. Testing the infimum for `f + g` at the sum of the levels attaining it for `f` and `g`
gives the subadditivity `∫₀ᵗ (f + g)* ≤ ∫₀ᵗ f* + ∫₀ᵗ g*`. In the other direction, the pointwise
bound `(a - c) + (b - c) ≤ a + b - c` gives the superadditivity across cutoffs
`∫₀ˢ f* + ∫₀ᵗ g* ≤ ∫₀^{s + t} (f + g)*` for measurable `f` and `g`; it bounds the integrated
rearrangement of a sum of `N` functions from below by `N` integrals over cutoffs `N` times smaller.

## Main declarations

* `MeasureTheory.Measure.integratedDecreasingRearrangement` is the integral of the
  decreasing rearrangement up to a cutoff.
* `MeasureTheory.Measure.decreasingRearrangement_iSup_of_ae_directed` and
  `MeasureTheory.Measure.integratedDecreasingRearrangement_iSup_of_ae_directed` preserve countable
  almost-everywhere directed suprema.

* `MeasureTheory.Measure.decreasingRearrangement`: the decreasing rearrangement `f*`.
* `MeasureTheory.Measure.lt_decreasingRearrangement_iff`,
  `MeasureTheory.Measure.decreasingRearrangement_le_iff`: the generalized-inverse relation with
  the distribution function.
* `MeasureTheory.Measure.antitone_decreasingRearrangement`,
  `MeasureTheory.Measure.continuousWithinAt_decreasingRearrangement`: `f*` is antitone and right
  continuous.
* `MeasureTheory.Measure.decreasingRearrangement_of_nonpos`,
  `MeasureTheory.Measure.tendsto_decreasingRearrangement_nhdsGT_zero`: the value at `0` is the
  essential supremum.
* `MeasureTheory.Measure.decreasingRearrangement_mono_ae`,
  `MeasureTheory.Measure.decreasingRearrangement_congr_ae`: monotonicity in `f` and independence
  of the representative.
* `MeasureTheory.Measure.exists_measurable_ge_decreasingRearrangement_eq`: a measurable
  majorant with the same rearrangement.
* `MeasureTheory.Measure.decreasingRearrangement_iSup`: preservation of countable directed
  pointwise suprema, and
  `MeasureTheory.Measure.tendsto_decreasingRearrangement_of_monotone`,
  `MeasureTheory.Measure.tendsto_lintegral_decreasingRearrangement_of_monotone`: monotone
  convergence, for the rearrangement and for its integrals.
* `MeasureTheory.Measure.decreasingRearrangement_comp_measurePreserving`: invariance under pullback
  by a measure-preserving map.
* `MeasureTheory.Measure.decreasingRearrangement_indicator`,
  `MeasureTheory.Measure.decreasingRearrangement_const_mul`,
  `MeasureTheory.Measure.decreasingRearrangement_sub_const`,
  `MeasureTheory.Measure.decreasingRearrangement_rpow`: indicators, multiplication by and
  subtraction of constants, and positive real powers;
  `MeasureTheory.Measure.decreasingRearrangement_indicator_setOf_lt_eq_zero`,
  `MeasureTheory.Measure.decreasingRearrangement_indicator_compl_setOf_lt_le`: the two parts of
  `f` cut at the level `f* s`, whose rearrangements vanish from `s` on and are at most
  `min (f* t) (f* s)`;
  `MeasureTheory.Measure.integratedDecreasingRearrangement_indicator`: the formula
  `∫₀ᵗ (c 1_A)* = c min (t, μ A)`.
* `MeasureTheory.Measure.volume_restrict_setOf_lt_decreasingRearrangement`: equimeasurability,
  with the consequences `decreasingRearrangement_decreasingRearrangement`,
  `lintegral_rpow_decreasingRearrangement`, `iSup_integratedDecreasingRearrangement`,
  `eLpNorm_decreasingRearrangement`, `memLp_decreasingRearrangement_iff` and
  `essSup_decreasingRearrangement`.
* `MeasureTheory.Measure.eLpNorm_le_eLpNorm_of_decreasingRearrangement_le`: a pointwise bound
  `‖g‖* ≤ M` on `(0, ∞)` bounds `‖g‖_r` by the `Lʳ(0, ∞)` seminorm of `M`. Bounding `‖g‖*` on
  dyadic intervals by its values at their left endpoints, the parts of `g` above and at or below
  the level `‖g‖* s` have `‖g 1_{‖g‖ > ‖g‖* s}‖_r ≤ ∑ₙ ‖g‖*(2^{-(n+1)} s) (2^{-(n+1)} s)^{1/r}` and
  `‖g 1_{‖g‖ ≤ ‖g‖* s}‖_r ≤ ‖g‖*(s) s^{1/r} + ∑ₙ ‖g‖*(2ⁿ s) (2ⁿ s)^{1/r}`
  (`MeasureTheory.Measure.eLpNorm_indicator_setOf_lt_le`,
  `MeasureTheory.Measure.eLpNorm_indicator_compl_setOf_lt_le`, Holmstedt's estimate).
* `MeasureTheory.Measure.decreasingRearrangement_add_le`,
  `MeasureTheory.Measure.decreasingRearrangement_mul_le`: the shifted subadditivity and
  submultiplicativity, and `decreasingRearrangement_le_add_essSup`, the bound
  `f* s ≤ g* s + ess sup h` whenever `f ≤ g + h` almost everywhere.
* `MeasureTheory.Measure.mul_decreasingRearrangement_le_integratedDecreasingRearrangement`:
  the lower bound `t f* t ≤ ∫₀ᵗ f*`, and
  `MeasureTheory.Measure.integratedDecreasingRearrangement_eq_zero_iff`: for `t > 0`,
  `∫₀ᵗ f* = 0` exactly when `f = 0` almost everywhere.
* `MeasureTheory.Measure.integratedDecreasingRearrangement_eq_lintegral_of_measure_univ_le`:
  `∫₀ᵗ f* = ∫ f` once `t` is at least the total mass.
* `MeasureTheory.Measure.integratedDecreasingRearrangement_eq_iInf_lintegral_sub`: the formula
  `∫₀ᵗ f* = inf_c (∫ (f - c) + t c)`, and
  `MeasureTheory.Measure.integratedDecreasingRearrangement_add_le`, the subadditivity
  `∫₀ᵗ (f + g)* ≤ ∫₀ᵗ f* + ∫₀ᵗ g*` for arbitrary functions.
* `MeasureTheory.Measure.lintegral_sub_le_of_integratedDecreasingRearrangement_le`: the bound
  `∫ (f - ℓ) ≤ K` when `∫₀ʳ f* ≤ K + r ℓ` for every `r > 0`, and
  `MeasureTheory.Measure.integratedDecreasingRearrangement_add_le_of_ae_disjoint`, the bound
  `∫₀ᵗ (f + g)* ≤ ∫ (f - ℓ) + ∫ (g - ℓ) + t ℓ` for a.e. disjoint `f` and `g`.
* `MeasureTheory.Measure.le_integratedDecreasingRearrangement_add`,
  `MeasureTheory.Measure.sum_integratedDecreasingRearrangement_le`: superadditivity across
  cutoffs, `∫₀ˢ f* + ∫₀ᵗ g* ≤ ∫₀^{s + t} (f + g)*` for `s, t ≥ 0`, and its version
  `∑ᵢ ∫₀^{τ i} (h i)* ≤ ∫₀^{∑ᵢ τ i} (∑ᵢ h i)*` for finitely many functions, with the special case
  `MeasureTheory.Measure.sum_integratedDecreasingRearrangement_le_card_mul`,
  `∑ᵢ ∫₀ᵗ (h i)* ≤ ∫₀^{N t} (∑ᵢ h i)*` for `N` functions.
* `MeasureTheory.Measure.integratedDecreasingRearrangement_enorm_eq_iInf_eLpNorm`: the
  `K`-functional formula for `(L¹, L∞)`.

* `MeasureTheory.Measure.tendsto_integratedDecreasingRearrangement_nhdsGT_zero`: right continuity
  at zero when the integrated rearrangement is finite at a positive cutoff.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.rearr_iSup`, `GM.rearr_comp` and
  `GM.thesis_lemma_3_17` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemmas 3.17 and 3.26 (the truncation formula), and
  Proposition 5.3 and Lemma 5.4 (superadditivity across cutoffs).
* T. Fack and H. Kosaki, *Generalized s-numbers of τ-measurable operators*, Pacific J. Math.
  **123** (1986), 269–300, §2 (Definition 2.1, Lemma 2.5).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §1.3 and §5.2 (Theorem 5.2.1).
* T. Holmstedt, *Interpolation of quasi-normed spaces*, Math. Scand. **26** (1970), 177–199.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} {s t : ℝ} {c : ℝ≥0∞}

/-- The **decreasing rearrangement** `f* s = sup {c | s < μ {f > c}}` of `f : α → ℝ≥0∞` with
respect to `μ`. It is the nonincreasing right-continuous function on `(0, ∞)` with the same
distribution as `f`, and equals `inf {c | μ {f > c} ≤ s}` (`decreasingRearrangement_le_iff`).
For `s ≤ 0` its value is the essential supremum of `f`. -/
def decreasingRearrangement (f : α → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0∞) (_ : ENNReal.ofReal s < μ {y | c < f y}), c

theorem decreasingRearrangement_def (f : α → ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement f s = ⨆ (c : ℝ≥0∞) (_ : ENNReal.ofReal s < μ {y | c < f y}), c :=
  (rfl)

/-- The generalized-inverse relation: `c < f* s` exactly when the superlevel set `{f > c}` has
measure larger than `s`. -/
theorem lt_decreasingRearrangement_iff :
    c < μ.decreasingRearrangement f s ↔ ENNReal.ofReal s < μ {y | c < f y} := by
  constructor
  · intro h
    simp only [decreasingRearrangement, lt_iSup_iff] at h
    obtain ⟨d, hd, hcd⟩ := h
    exact hd.trans_le (measure_mono fun y hy ↦ hcd.trans hy)
  · intro h
    obtain ⟨d, hcd, hd⟩ := μ.exists_lt_lt_measure_setOf_lt h
    exact hcd.trans_le (le_iSup₂_of_le d hd le_rfl)

/-- The generalized-inverse relation: `f* s ≤ c` exactly when the superlevel set `{f > c}` has
measure at most `s`. -/
theorem decreasingRearrangement_le_iff :
    μ.decreasingRearrangement f s ≤ c ↔ μ {y | c < f y} ≤ ENNReal.ofReal s := by
  simpa only [not_lt] using (μ.lt_decreasingRearrangement_iff (f := f) (s := s) (c := c)).not

theorem setOf_lt_decreasingRearrangement (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    {s | c < μ.decreasingRearrangement f s} = {s | ENNReal.ofReal s < μ {y | c < f y}} := by
  ext s
  exact μ.lt_decreasingRearrangement_iff

/-- The positive interval below the total mass is measurable. -/
theorem measurableSet_Ioi_inter_setOf_ofReal_lt : MeasurableSet
    (Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < μ univ}) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- Almost-everywhere positivity transfers to the rearrangement below the total mass. -/
theorem ae_decreasingRearrangement_pos
    (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})),
      0 < μ.decreasingRearrangement f t := by
  have hm : μ {x | 0 < f x} = μ univ :=
    measure_congr (hpos.mono fun _ hx ↦ iff_of_true hx (mem_univ _))
  filter_upwards [ae_restrict_mem μ.measurableSet_Ioi_inter_setOf_ofReal_lt] with t ht
  exact μ.lt_decreasingRearrangement_iff.2 (hm.symm ▸ ht.2)

/-- The rearrangement is finite at positive arguments if the function is almost everywhere finite
and has a finite superlevel set at a finite height. -/
theorem decreasingRearrangement_lt_top_of_superlevels (hf : AEMeasurable f μ)
    (hfin : ∀ᵐ x ∂μ, f x < ∞) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hlevel : μ {x | b < f x} ≠ ∞) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement f t < ∞ := by
  let c (n : ℕ) := b + (n : ℝ≥0∞)
  let A (n : ℕ) := {x | c n < f x}
  have hcmono : Monotone c := fun _ _ hmn => add_le_add_right (Nat.cast_le.2 hmn) b
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := A)
    (fun _ ↦ nullMeasurableSet_lt aemeasurable_const hf)
    (fun _ _ hij _ hx ↦ (hcmono hij).trans_lt hx)
    ⟨0, by simpa only [A, c, Nat.cast_zero, add_zero] using hlevel⟩
  have hzero : μ (⋂ i, A i) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hfin)
    simp only [mem_iInter, A, mem_ofPred_eq] at hx
    rw [mem_ofPred_eq]
    intro h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    exact (not_lt_of_ge (hn.le.trans le_add_self)) (hx n)
  rw [hzero] at hlim
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 ht))).exists
  exact (μ.decreasingRearrangement_le_iff.2 hi.le).trans_lt
    (ENNReal.add_ne_top.2 ⟨hb, ENNReal.natCast_ne_top _⟩).lt_top

/-- The infimum defining `f* s` is attained: the superlevel set of `f` at the level `f* s` has
measure at most `s`. -/
theorem measure_setOf_decreasingRearrangement_lt_le (f : α → ℝ≥0∞) (s : ℝ) :
    μ {y | μ.decreasingRearrangement f s < f y} ≤ ENNReal.ofReal s :=
  μ.decreasingRearrangement_le_iff.1 le_rfl

theorem antitone_decreasingRearrangement (f : α → ℝ≥0∞) :
    Antitone (μ.decreasingRearrangement f) := fun s _ hst ↦
  μ.decreasingRearrangement_le_iff.2 <|
    (μ.measure_setOf_decreasingRearrangement_lt_le f s).trans (ENNReal.ofReal_le_ofReal hst)

@[fun_prop]
theorem measurable_decreasingRearrangement (f : α → ℝ≥0∞) :
    Measurable (μ.decreasingRearrangement f) :=
  (μ.antitone_decreasingRearrangement f).measurable

/-- The decreasing rearrangement is right continuous. -/
theorem continuousWithinAt_decreasingRearrangement (f : α → ℝ≥0∞) (s : ℝ) :
    ContinuousWithinAt (μ.decreasingRearrangement f) (Ici s) s := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [lt_decreasingRearrangement_iff] at hc
    have : ∀ᶠ t in 𝓝 s, ENNReal.ofReal t < μ {y | c < f y} :=
      ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hc)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦
      μ.lt_decreasingRearrangement_iff.2 ht
  · exact eventually_nhdsWithin_of_forall fun t (ht : s ≤ t) ↦
      (μ.antitone_decreasingRearrangement f ht).trans_lt hc

/-- For any real exponent `r`, the power-weighted decreasing rearrangement `t ↦ t ^ r * f*(t)` is
measurable. -/
theorem measurable_rpow_mul_decreasingRearrangement (f : α → ℝ≥0∞) (r : ℝ) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ r) * μ.decreasingRearrangement f t :=
  ((measurable_id.pow_const r).ennreal_ofReal).mul (μ.measurable_decreasingRearrangement f)

/-- For any real exponent `r` and `t > 0`, the power-weighted decreasing rearrangement
`s ↦ s ^ r * f*(s)` is right continuous at `t`. -/
theorem continuousWithinAt_rpow_mul_decreasingRearrangement (f : α → ℝ≥0∞) (r : ℝ) (ht : 0 < t) :
    ContinuousWithinAt
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ r) * μ.decreasingRearrangement f s) (Ici t) t :=
  ENNReal.Tendsto.mul
    ((ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t r (Or.inl ht.ne'))).continuousWithinAt)
    (Or.inl (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht r)).ne')
    (μ.continuousWithinAt_decreasingRearrangement f t)
    (Or.inr ENNReal.ofReal_ne_top)

/-- At nonpositive arguments the decreasing rearrangement is the essential supremum. -/
theorem decreasingRearrangement_of_nonpos (f : α → ℝ≥0∞) (hs : s ≤ 0) :
    μ.decreasingRearrangement f s = essSup f μ := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [decreasingRearrangement_le_iff, ENNReal.ofReal_of_nonpos hs, nonpos_iff_eq_zero]
  constructor
  · intro h
    exact essSup_le_of_ae_le c (measure_eq_zero_iff_ae_notMem.1 h |>.mono fun y hy ↦ not_lt.1 hy)
  · intro h
    exact measure_mono_null (fun y (hy : c < f y) ↦ h.trans_lt hy) (meas_essSup_lt (f := f))

@[simp]
theorem decreasingRearrangement_zero (f : α → ℝ≥0∞) :
    μ.decreasingRearrangement f 0 = essSup f μ :=
  μ.decreasingRearrangement_of_nonpos f le_rfl

/-- As `s ↓ 0`, the decreasing rearrangement tends to the essential supremum. -/
theorem tendsto_decreasingRearrangement_nhdsGT_zero (f : α → ℝ≥0∞) :
    Tendsto (μ.decreasingRearrangement f) (𝓝[>] 0) (𝓝 (essSup f μ)) := by
  rw [← μ.decreasingRearrangement_zero f]
  exact (μ.continuousWithinAt_decreasingRearrangement f 0).mono Ioi_subset_Ici_self

theorem decreasingRearrangement_le_essSup (f : α → ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement f s ≤ essSup f μ := by
  rcases le_total s 0 with hs | hs
  · exact (μ.decreasingRearrangement_of_nonpos f hs).le
  · exact (μ.antitone_decreasingRearrangement f hs).trans (μ.decreasingRearrangement_zero f).le

/-- The decreasing rearrangement vanishes at every argument at least the total mass. -/
theorem decreasingRearrangement_eq_zero_of_measure_univ_le (f : α → ℝ≥0∞)
    (h : μ univ ≤ ENNReal.ofReal s) : μ.decreasingRearrangement f s = 0 :=
  nonpos_iff_eq_zero.mp <| μ.decreasingRearrangement_le_iff.mpr <|
    (measure_mono (subset_univ _)).trans h

/-! ### Dependence on the function -/

theorem decreasingRearrangement_mono_ae (h : f ≤ᵐ[μ] g) :
    μ.decreasingRearrangement f ≤ μ.decreasingRearrangement g := fun s ↦ by
  refine le_of_forall_lt fun c hc ↦ ?_
  rw [lt_decreasingRearrangement_iff] at hc ⊢
  exact hc.trans_le <| measure_mono_ae <| h.mono fun y hy (hcy : c < f y) ↦ hcy.trans_le hy

theorem decreasingRearrangement_mono (h : f ≤ g) :
    μ.decreasingRearrangement f ≤ μ.decreasingRearrangement g :=
  μ.decreasingRearrangement_mono_ae (ae_of_all _ h)

theorem decreasingRearrangement_congr_ae (h : f =ᵐ[μ] g) :
    μ.decreasingRearrangement f = μ.decreasingRearrangement g :=
  (μ.decreasingRearrangement_mono_ae h.le).antisymm (μ.decreasingRearrangement_mono_ae h.symm.le)

/-- A function has a measurable majorant with the same decreasing rearrangement. -/
theorem exists_measurable_ge_decreasingRearrangement_eq (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ f ≤ g ∧
      μ.decreasingRearrangement g = μ.decreasingRearrangement f := by
  -- Intersect the measurable hulls at lower rational levels to make them nested.
  let U (q : ℚ) : Set α :=
    ⋂ r : {r : ℚ // r ≤ q}, toMeasurable μ {x | ENNReal.ofReal (r : ℚ) < f x}
  let g (x : α) : ℝ≥0∞ := ⨆ q : ℚ, (U q).indicator (fun _ ↦ ENNReal.ofReal q) x
  have hg : Measurable g :=
    Measurable.iSup fun q ↦ measurable_const.indicator
      (MeasurableSet.iInter fun _ ↦ measurableSet_toMeasurable _ _)
  have hfg : f ≤ g := by
    intro x
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨q, -, hcq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    rw [ENNReal.ofNNReal_toNNReal] at hcq hq
    have hx : x ∈ U q := mem_iInter.2 fun r ↦ subset_toMeasurable μ _
      ((ENNReal.ofReal_le_ofReal (Rat.cast_le.2 r.property)).trans_lt hq)
    refine hcq.trans_le ?_
    simpa only [g, indicator_of_mem hx] using
      (le_iSup (fun r : ℚ ↦ (U r).indicator (fun _ ↦ ENNReal.ofReal r) x) q)
  have hlevel (q : ℚ) :
      μ {x | ENNReal.ofReal q < g x} ≤ μ {x | ENNReal.ofReal q < f x} := by
    rw [← measure_toMeasurable (μ := μ) {x | ENNReal.ofReal q < f x}]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_ofPred_eq, g, lt_iSup_iff] at hx
    obtain ⟨r, hr⟩ := hx
    by_cases hxr : x ∈ U r
    · rw [indicator_of_mem hxr] at hr
      have hqr : q ≤ r := le_of_not_gt fun h ↦
        (not_lt_of_ge (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 h.le))) hr
      exact mem_iInter.1 hxr ⟨q, hqr⟩
    · rw [indicator_of_notMem hxr] at hr
      exact (not_lt_zero hr).elim
  refine ⟨g, hg, hfg, funext fun s ↦ le_antisymm ?_ (μ.decreasingRearrangement_mono hfg s)⟩
  rw [μ.decreasingRearrangement_le_iff]
  by_contra! h
  obtain ⟨d, hcd, hd⟩ := μ.exists_lt_lt_measure_setOf_lt h
  obtain ⟨q, -, hcq, hqd⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hcd
  rw [ENNReal.ofNNReal_toNNReal] at hcq hqd
  exact (not_lt_of_ge (μ.measure_setOf_decreasingRearrangement_lt_le f s))
    ((hd.trans_le (measure_mono fun x hx ↦ hqd.trans hx)).trans_le
      ((hlevel q).trans (measure_mono fun x hx ↦ hcq.trans hx)))

/-- The decreasing rearrangement is unchanged by pullback along a measure-preserving map.
Adapted from `GM.rearr_comp` in P. van den Bosch's formalization. -/
theorem decreasingRearrangement_comp_measurePreserving {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {T : α → β} {F : β → ℝ≥0∞} (hT : MeasurePreserving T μ ν)
    (hF : AEMeasurable F ν) :
    μ.decreasingRearrangement (F ∘ T) = ν.decreasingRearrangement F := by
  ext s
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_decreasingRearrangement_iff, lt_decreasingRearrangement_iff,
    ← hT.measure_preimage (nullMeasurableSet_lt aemeasurable_const hF)]
  rfl

/-- The decreasing rearrangement preserves the pointwise supremum of a countable directed
family. In particular, it commutes with the limit of an increasing sequence.

Adapted from `GM.rearr_iSup` in P. van den Bosch's *GrothendieckMarcinkiewicz* (Apache-2.0). -/
theorem decreasingRearrangement_iSup {ι : Type*} [Countable ι] {F : ι → α → ℝ≥0∞}
    (hF : Directed (· ≤ ·) F) (s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ⨆ i, F i x) s = ⨆ i, μ.decreasingRearrangement (F i) s := by
  apply le_antisymm
  · set c := ⨆ i, μ.decreasingRearrangement (F i) s
    simp only [μ.decreasingRearrangement_le_iff]
    have hUnion : {x | c < ⨆ i, F i x} = ⋃ i, {x | c < F i x} := by
      ext x
      simp [lt_iSup_iff]
    have hDirected : Directed (· ⊆ ·) (fun i ↦ {x | c < F i x}) := by
      intro i j
      obtain ⟨k, hik, hjk⟩ := hF i j
      exact ⟨k, fun x hx ↦ hx.trans_le (hik x), fun x hx ↦ hx.trans_le (hjk x)⟩
    rw [hUnion, hDirected.measure_iUnion]
    exact iSup_le fun i ↦
      μ.decreasingRearrangement_le_iff.1 (le_iSup (fun j ↦ μ.decreasingRearrangement (F j) s) i)
  · exact iSup_le fun i ↦ μ.decreasingRearrangement_mono (fun x ↦ le_iSup (F · x) i) s

/-- The rearrangement preserves the supremum of a countable family directed almost everywhere. -/
theorem decreasingRearrangement_iSup_of_ae_directed {ι : Type*} [Countable ι]
    {F : ι → α → ℝ≥0∞} (hF : Directed (fun f g ↦ f ≤ᵐ[μ] g) F) (s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ⨆ i, F i x) s = ⨆ i, μ.decreasingRearrangement (F i) s := by
  classical
  choose k h₁ h₂ using hF
  let P (x : α) := ∀ i j, F i x ≤ F (k i j) x ∧ F j x ≤ F (k i j) x
  have hP : ∀ᵐ x ∂μ, P x := by
    exact ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (h₁ i j).and (h₂ i j)
  let G (i : ι) (x : α) := if P x then F i x else 0
  have hG : Directed (· ≤ ·) G := by
    intro i j
    refine ⟨k i j, ?_, ?_⟩
    · intro x
      by_cases hx : P x
      · simpa only [G, ite_eq_left hx] using (hx i j).1
      · simp only [G, ite_eq_right hx, le_rfl]
    · intro x
      by_cases hx : P x
      · simpa only [G, ite_eq_left hx] using (hx i j).2
      · simp only [G, ite_eq_right hx, le_rfl]
  have hFG (i : ι) : F i =ᵐ[μ] G i := hP.mono fun _ hx ↦ (ite_eq_left hx).symm
  have hSup : (fun x ↦ ⨆ i, F i x) =ᵐ[μ] fun x ↦ ⨆ i, G i x :=
    (ae_all_iff.2 hFG).mono fun _ hx ↦ iSup_congr hx
  rw [μ.decreasingRearrangement_congr_ae hSup, μ.decreasingRearrangement_iSup hG]
  exact iSup_congr fun i ↦ congrFun (μ.decreasingRearrangement_congr_ae (hFG i)).symm s

/-- **Monotone convergence for the decreasing rearrangement.** If `f n ↑ g` almost everywhere,
then `(f n)* s ↑ g* s` for every `s`. -/
theorem tendsto_decreasingRearrangement_of_monotone {f : ℕ → α → ℝ≥0∞}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) (s : ℝ) :
    Tendsto (fun n ↦ μ.decreasingRearrangement (f n) s) atTop
      (𝓝 (μ.decreasingRearrangement g s)) := by
  have hg : g =ᵐ[μ] fun x ↦ ⨆ n, f n x := (hmono.and hlim).mono fun _ hx ↦
    tendsto_nhds_unique hx.2 (tendsto_atTop_iSup hx.1)
  have hdir : Directed (fun u v ↦ u ≤ᵐ[μ] v) f := fun i j ↦
    ⟨max i j, hmono.mono fun _ hx ↦ hx (le_max_left _ _),
      hmono.mono fun _ hx ↦ hx (le_max_right _ _)⟩
  rw [μ.decreasingRearrangement_congr_ae hg, μ.decreasingRearrangement_iSup_of_ae_directed hdir]
  exact tendsto_atTop_iSup fun _ _ hmn ↦
    μ.decreasingRearrangement_mono_ae (hmono.mono fun _ hx ↦ hx hmn) s

/-- **Monotone convergence for integrals of the decreasing rearrangement.** If `f n ↑ g` almost
everywhere, then `∫ (f n)* dν ↑ ∫ g* dν` for every measure `ν` on `ℝ`; for instance
`∫₀ᵗ (f n)* ↑ ∫₀ᵗ g*`. -/
theorem tendsto_lintegral_decreasingRearrangement_of_monotone {f : ℕ → α → ℝ≥0∞}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) (ν : Measure ℝ) :
    Tendsto (fun n ↦ ∫⁻ s, μ.decreasingRearrangement (f n) s ∂ν) atTop
      (𝓝 (∫⁻ s, μ.decreasingRearrangement g s ∂ν)) :=
  lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (μ.measurable_decreasingRearrangement (f n)).aemeasurable)
    (ae_of_all _ fun s _ _ hmn ↦
      μ.decreasingRearrangement_mono_ae (hmono.mono fun _ hx ↦ hx hmn) s)
    (ae_of_all _ fun s ↦ μ.tendsto_decreasingRearrangement_of_monotone hmono hlim s)

/-- The decreasing rearrangement of `c 1_A` is `c` on `(0, μ A)` and `0` beyond. -/
theorem decreasingRearrangement_indicator (A : Set α) (c : ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement (A.indicator fun _ ↦ c) s =
      if ENNReal.ofReal s < μ A then c else 0 := by
  refine eq_of_forall_lt_iff fun b ↦ ?_
  rw [lt_decreasingRearrangement_iff]
  by_cases hbc : b < c
  · have : {y | b < A.indicator (fun _ ↦ c) y} = A := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy, hbc]
    rw [this]
    split_ifs with hA
    · simp [hA, hbc]
    · simp [hA]
  · have : {y | b < A.indicator (fun _ ↦ c) y} = ∅ := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy, hbc]
    rw [this, measure_empty]
    split_ifs <;> simp [hbc]

/-- The part of `f` above the level `f* s` is supported on a set of measure at most `s`, so its
decreasing rearrangement vanishes from `s` on. -/
theorem decreasingRearrangement_indicator_setOf_lt_eq_zero (f : α → ℝ≥0∞) (hst : s ≤ t) :
    μ.decreasingRearrangement ({y | μ.decreasingRearrangement f s < f y}.indicator f) t = 0 := by
  refine nonpos_iff_eq_zero.1 (μ.decreasingRearrangement_le_iff.2 ((measure_mono ?_).trans
    ((μ.measure_setOf_decreasingRearrangement_lt_le f s).trans (ENNReal.ofReal_le_ofReal hst))))
  intro y hy
  rw [mem_ofPred_eq] at hy
  by_contra hyA
  rw [indicator_of_notMem hyA] at hy
  exact lt_irrefl _ hy

/-- The part of `f` at or below the level `f* s` has decreasing rearrangement at most
`min (f* t) (f* s)`. -/
theorem decreasingRearrangement_indicator_compl_setOf_lt_le (f : α → ℝ≥0∞) (s t : ℝ) :
    μ.decreasingRearrangement ({y | μ.decreasingRearrangement f s < f y}ᶜ.indicator f) t ≤
      min (μ.decreasingRearrangement f t) (μ.decreasingRearrangement f s) := by
  refine le_min (μ.decreasingRearrangement_mono (indicator_le_self _ f) t)
    (μ.decreasingRearrangement_le_iff.2 ((measure_mono (t := ∅) ?_).trans (by simp)))
  intro y hy
  rw [mem_ofPred_eq] at hy
  by_cases hyA : y ∈ {y | μ.decreasingRearrangement f s < f y}ᶜ
  · rw [indicator_of_mem hyA] at hy
    exact hyA hy
  · rw [indicator_of_notMem hyA] at hy
    exact ENNReal.not_lt_zero hy

/-- Multiplication by a constant commutes with rearrangement. -/
theorem decreasingRearrangement_const_mul (f : α → ℝ≥0∞) (a : ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement (fun y ↦ a * f y) s = a * μ.decreasingRearrangement f s := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp only [zero_mul]
    exact le_antisymm (μ.decreasingRearrangement_le_iff.2 (by simp)) bot_le
  refine eq_of_forall_lt_iff fun b ↦ ?_
  rcases eq_or_ne a ∞ with rfl | ha
  · -- Multiplying by `∞` only remembers where `f` is positive.
    rcases eq_or_ne b ∞ with rfl | hb
    · simp
    have key : ∀ x : ℝ≥0∞, b < ∞ * x ↔ 0 < x := fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simp [ENNReal.top_mul hx, hb.lt_top, pos_iff_ne_zero.2 hx]
    simp only [lt_decreasingRearrangement_iff, key]
  have key : ∀ x : ℝ≥0∞, b < a * x ↔ b / a < x := fun x ↦ by
    rw [ENNReal.div_lt_iff (Or.inl ha₀) (Or.inl ha), mul_comm]
  simp only [lt_decreasingRearrangement_iff, key]

/-- Subtracting a constant commutes with rearrangement. -/
@[simp]
theorem decreasingRearrangement_sub_const (f : α → ℝ≥0∞) (c : ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement (fun y ↦ f y - c) s = μ.decreasingRearrangement f s - c := by
  refine eq_of_forall_lt_iff fun b ↦ ?_
  simp only [lt_decreasingRearrangement_iff, lt_tsub_iff_right]

@[simp]
theorem decreasingRearrangement_zero_left (s : ℝ) :
    μ.decreasingRearrangement 0 s = 0 :=
  le_antisymm (μ.decreasingRearrangement_le_iff.2 (by simp)) bot_le

@[simp]
theorem decreasingRearrangement_measure_zero (f : α → ℝ≥0∞) (s : ℝ) :
    (0 : Measure α).decreasingRearrangement f s = 0 :=
  le_antisymm ((Measure.decreasingRearrangement_le_iff 0).2 (by simp)) bot_le

/-- Raising to a positive real power commutes with rearrangement. -/
theorem decreasingRearrangement_rpow (f : α → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    μ.decreasingRearrangement (fun y ↦ f y ^ r) s = μ.decreasingRearrangement f s ^ r := by
  have key : ∀ a b : ℝ≥0∞, a < b ^ r ↔ a ^ r⁻¹ < b := fun a b ↦ by
    conv_rhs =>
      rw [← ENNReal.rpow_lt_rpow_iff hr, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne',
        ENNReal.rpow_one]
  refine eq_of_forall_lt_iff fun a ↦ ?_
  simp only [key, lt_decreasingRearrangement_iff]

/-- **Shifted subadditivity** `(f + g)* (s + t) ≤ f* s + g* t`. -/
theorem decreasingRearrangement_add_le (f g : α → ℝ≥0∞) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.decreasingRearrangement (f + g) (s + t) ≤
      μ.decreasingRearrangement f s + μ.decreasingRearrangement g t := by
  rw [decreasingRearrangement_le_iff, ENNReal.ofReal_add hs ht]
  refine (measure_mono fun y hy ↦ ?_).trans ((measure_union_le _ _).trans
    (add_le_add (μ.measure_setOf_decreasingRearrangement_lt_le f s)
      (μ.measure_setOf_decreasingRearrangement_lt_le g t)))
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  exact (add_le_add h.1 h.2).not_gt hy

/-- **Shifted submultiplicativity** `(f g)* (s + t) ≤ f* s g* t`. -/
theorem decreasingRearrangement_mul_le (f g : α → ℝ≥0∞) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.decreasingRearrangement (f * g) (s + t) ≤
      μ.decreasingRearrangement f s * μ.decreasingRearrangement g t := by
  rw [decreasingRearrangement_le_iff, ENNReal.ofReal_add hs ht]
  refine (measure_mono fun y hy ↦ ?_).trans ((measure_union_le _ _).trans
    (add_le_add (μ.measure_setOf_decreasingRearrangement_lt_le f s)
      (μ.measure_setOf_decreasingRearrangement_lt_le g t)))
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  exact (mul_le_mul' h.1 h.2).not_gt hy

/-- If `f ≤ g + h` almost everywhere, then `f* s ≤ g* s + ess sup h`: adding `h` raises the
decreasing rearrangement by at most the essential supremum of `h`. -/
theorem decreasingRearrangement_le_add_essSup {h : α → ℝ≥0∞} (hfg : f ≤ᵐ[μ] g + h) (s : ℝ) :
    μ.decreasingRearrangement f s ≤ μ.decreasingRearrangement g s + essSup h μ := by
  rcases le_total s 0 with hs | hs
  · rw [μ.decreasingRearrangement_of_nonpos f hs, μ.decreasingRearrangement_of_nonpos g hs]
    exact (essSup_mono_ae hfg).trans (ENNReal.essSup_add_le g h)
  · calc μ.decreasingRearrangement f s ≤ μ.decreasingRearrangement (g + h) (s + 0) := by
          rw [add_zero]; exact μ.decreasingRearrangement_mono_ae hfg s
      _ ≤ _ := by
          rw [← μ.decreasingRearrangement_zero h]
          exact μ.decreasingRearrangement_add_le g h hs le_rfl

/-! ### Equimeasurability -/

/-- **Equimeasurability.** For Lebesgue measure on `(0, ∞)`, the superlevel sets of `f*` have the
same measures as those of `f`. -/
theorem volume_restrict_setOf_lt_decreasingRearrangement (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    volume.restrict (Ioi 0) {s | c < μ.decreasingRearrangement f s} = μ {y | c < f y} := by
  rw [setOf_lt_decreasingRearrangement, ENNReal.volume_restrict_Ioi_setOf_ofReal_lt]

/-- A band and the corresponding band of the rearrangement have the same measure. -/
theorem volume_restrict_setOf_decreasingRearrangement_mem_Ioc
    {f : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (hbMeas : NullMeasurableSet {x | b < f x} μ) (hb : μ {x | b < f x} ≠ ∞) :
    (volume.restrict (Ioi 0)) {t | μ.decreasingRearrangement f t ∈ Ioc a b} =
      μ {x | f x ∈ Ioc a b} := by
  obtain hab | hab := le_or_gt a b
  · have hmeas' : MeasurableSet {t | b < μ.decreasingRearrangement f t} :=
      measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement f)
    have hfin' : (volume.restrict (Ioi 0)) {t | b < μ.decreasingRearrangement f t} ≠ ∞ := by
      rwa [μ.volume_restrict_setOf_lt_decreasingRearrangement]
    -- Express each band as a preimage of a difference of superlevel intervals.
    change (volume.restrict (Ioi 0)) ((μ.decreasingRearrangement f) ⁻¹' Ioc a b) =
      μ (f ⁻¹' Ioc a b)
    simp only [← Ioi_sdiff_Ioi, preimage_sdiff]
    rw [measure_sdiff (preimage_mono (Ioi_subset_Ioi hab)) hmeas'.nullMeasurableSet hfin',
      measure_sdiff (preimage_mono (Ioi_subset_Ioi hab)) hbMeas hb]
    -- The superlevel preimages are exactly the sets in the equimeasurability formula.
    change (volume.restrict (Ioi 0)) {t | a < μ.decreasingRearrangement f t} -
      (volume.restrict (Ioi 0)) {t | b < μ.decreasingRearrangement f t} =
      μ {x | a < f x} - μ {x | b < f x}
    simp only [μ.volume_restrict_setOf_lt_decreasingRearrangement]
  · simp [Ioc_eq_empty_of_le hab.le]

/-- The decreasing rearrangement has the same essential supremum on `(0, ∞)` as `f`. -/
@[simp]
theorem essSup_decreasingRearrangement (f : α → ℝ≥0∞) :
    essSup (μ.decreasingRearrangement f) (volume.restrict (Ioi 0)) = essSup f μ := by
  simp only [essSup_eq_sInf, volume_restrict_setOf_lt_decreasingRearrangement]

/-- An antitone right-continuous function on `(0, ∞)` is its own decreasing rearrangement with
respect to Lebesgue measure on `(0, ∞)`. -/
theorem decreasingRearrangement_eq_of_antitoneOn {φ : ℝ → ℝ≥0∞} (hanti : AntitoneOn φ (Ioi 0))
    (hcont : ∀ t > 0, ContinuousWithinAt φ (Ici t) t) (hs : 0 < s) :
    (volume.restrict (Ioi 0)).decreasingRearrangement φ s = φ s := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_decreasingRearrangement_iff, restrict_apply' measurableSet_Ioi]
  constructor
  · intro h
    by_contra! hle
    have hsub : {t | c < φ t} ∩ Ioi 0 ⊆ Ioc 0 s := fun t ⟨hct, ht0⟩ ↦
      ⟨ht0, le_of_not_gt fun hst ↦ hct.not_ge ((hanti hs ht0 hst.le).trans hle)⟩
    exact ((measure_mono hsub).trans_eq (by rw [Real.volume_Ioc, sub_zero])).not_gt h
  · intro hc
    obtain ⟨u, hsu, hu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((hcont s hs).eventually (IsOpen.mem_nhds isOpen_Ioi hc))
    have hsub : Ioo 0 u ⊆ {t | c < φ t} ∩ Ioi 0 := fun t ⟨ht0, htu⟩ ↦ by
      refine ⟨?_, ht0⟩
      rcases lt_or_ge t s with hts | hst
      · exact hc.trans_le (hanti ht0 hs hts.le)
      · exact hu ⟨hst, htu⟩
    calc ENNReal.ofReal s < ENNReal.ofReal u := ENNReal.ofReal_lt_ofReal_iff (hs.trans hsu) |>.2 hsu
      _ = volume (Ioo 0 u) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume ({t | c < φ t} ∩ Ioi 0) := measure_mono hsub

/-- A nonincreasing real power on `(0, ∞)` is its own decreasing rearrangement there. -/
theorem decreasingRearrangement_eNorm_rpow_Ioi {a : ℝ} (ha : a ≤ 0) (hs : 0 < s) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (fun t : ℝ ↦ ‖t ^ a‖ₑ) s =
      ENNReal.ofReal (s ^ a) := by
  have hnorm : (fun t : ℝ ↦ ‖t ^ a‖ₑ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ ENNReal.ofReal (t ^ a) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _)
  rw [decreasingRearrangement_congr_ae _ hnorm]
  exact decreasingRearrangement_eq_of_antitoneOn
    (fun x hx _ _ hxy ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy ha))
    (fun t ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t a (.inl ht.ne'))).continuousWithinAt) hs

/-- The decreasing rearrangement of a nonincreasing real power on `(0, c)` equals that power
below `c` and vanishes at and above `c`. -/
theorem decreasingRearrangement_eNorm_rpow_Ioo {a c : ℝ} (ha : a ≤ 0) (hs : 0 < s) :
    (volume.restrict (Ioo (0 : ℝ) c)).decreasingRearrangement (fun t : ℝ ↦ ‖t ^ a‖ₑ) s =
      (Iio c).indicator (fun t ↦ ENNReal.ofReal (t ^ a)) s := by
  have hnorm : (fun t : ℝ ↦ ‖t ^ a‖ₑ) =ᵐ[volume.restrict (Ioo (0 : ℝ) c)]
      fun t ↦ ENNReal.ofReal (t ^ a) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _)
  rw [decreasingRearrangement_congr_ae _ hnorm]
  let φ : ℝ → ℝ≥0∞ := (Iio c).indicator fun t ↦ ENNReal.ofReal (t ^ a)
  have hanti : AntitoneOn φ (Ioi 0) := by
    intro x hx y _ hxy
    by_cases hy1 : y < c
    · have hx1 : x < c := hxy.trans_lt hy1
      simp only [φ, indicator_of_mem (mem_Iio.mpr hy1),
        indicator_of_mem (mem_Iio.mpr hx1)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hxy ha)
    · simp [φ, hy1]
  have hcont : ∀ t > 0, ContinuousWithinAt φ (Ici t) t := by
    intro t ht
    by_cases ht1 : t < c
    · refine (ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const t a (.inl ht.ne'))).continuousWithinAt.congr_of_eventuallyEq
        ?_ (indicator_of_mem ht1 _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht1)] with x hx
      exact indicator_of_mem hx _
    · refine continuousWithinAt_const.congr ?_ (indicator_of_notMem ht1 _)
      intro x hx
      exact indicator_of_notMem (not_lt.mpr ((not_lt.mp ht1).trans hx)) _
  have heq : (volume.restrict (Ioo (0 : ℝ) c)).decreasingRearrangement
      (fun t ↦ ENNReal.ofReal (t ^ a)) s =
      (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement φ s := by
    apply eq_of_forall_lt_iff
    intro d
    rw [lt_decreasingRearrangement_iff, lt_decreasingRearrangement_iff,
      restrict_apply' measurableSet_Ioo, restrict_apply' measurableSet_Ioi]
    suffices h : {y | d < ENNReal.ofReal (y ^ a)} ∩ Ioo (0 : ℝ) c =
        {y | d < φ y} ∩ Ioi 0 by rw [h]
    ext x
    by_cases hx : x < c
    · simp [φ, hx, and_comm]
    · simp [φ, hx]
  exact heq.trans (decreasingRearrangement_eq_of_antitoneOn hanti hcont hs)

/-- Taking the decreasing rearrangement on `(0, ∞)` is idempotent: `(f*)* = f*`. -/
@[simp]
theorem decreasingRearrangement_decreasingRearrangement (f : α → ℝ≥0∞) :
    (volume.restrict (Ioi 0)).decreasingRearrangement (μ.decreasingRearrangement f) =
      μ.decreasingRearrangement f := by
  ext s
  rcases le_or_gt s 0 with hs | hs
  · rw [decreasingRearrangement_of_nonpos _ _ hs, essSup_decreasingRearrangement,
      μ.decreasingRearrangement_of_nonpos f hs]
  · exact decreasingRearrangement_eq_of_antitoneOn
      ((μ.antitone_decreasingRearrangement f).antitoneOn (Ioi 0))
      (fun t _ ↦ μ.continuousWithinAt_decreasingRearrangement f t) hs

/-- **Layer cake for the decreasing rearrangement.** For `0 < p`, the decreasing rearrangement
has the same integral of `p`-th powers on `(0, ∞)` as `f`. -/
@[simp]
theorem lintegral_rpow_decreasingRearrangement (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioi 0, μ.decreasingRearrangement f s ^ p = ∫⁻ y, f y ^ p ∂μ := by
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul _
      (μ.measurable_decreasingRearrangement f).aemeasurable hp,
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf hp]
  simp only [volume_restrict_setOf_lt_decreasingRearrangement]

/-- The decreasing rearrangement has the same integral on `(0, ∞)` as `f`. -/
@[simp]
theorem lintegral_decreasingRearrangement (hf : AEMeasurable f μ) :
    ∫⁻ s in Ioi 0, μ.decreasingRearrangement f s = ∫⁻ y, f y ∂μ := by
  simpa using μ.lintegral_rpow_decreasingRearrangement hf one_pos

/-- The decreasing rearrangement has the same `Lᵖ` seminorm on `(0, ∞)` as `f`, for every
exponent `p ∈ [0, ∞]`. -/
@[simp]
theorem eLpNorm_decreasingRearrangement (hf : AEMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (μ.decreasingRearrangement f) p (volume.restrict (Ioi 0)) = eLpNorm f p μ := by
  have hf' := hf.aestronglyMeasurable
  have hg : AEStronglyMeasurable (μ.decreasingRearrangement f) (volume.restrict (Ioi 0)) :=
    (μ.measurable_decreasingRearrangement f).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg, eLpNorm_exponent_zero hf']
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top hf']
    simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self, essSup_decreasingRearrangement]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf']
  simp only [eNorm_eq_self]
  rw [μ.lintegral_rpow_decreasingRearrangement hf (ENNReal.toReal_pos hp0 hptop)]

/-- The decreasing rearrangement lies in `Lᵖ(0, ∞)` exactly when `f` lies in `Lᵖ(μ)`, for every
exponent `p ∈ (0, ∞]`. -/
@[simp]
theorem memLp_decreasingRearrangement_iff (hf : AEMeasurable f μ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (μ.decreasingRearrangement f) p (volume.restrict (Ioi 0)) ↔ MemLp f p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp, memLp_iff_eLpNorm_of_ne_zero hp,
    eLpNorm_decreasingRearrangement μ hf]

/-- The integral of the decreasing rearrangement over the positive interval up to `t`. -/
noncomputable def integratedDecreasingRearrangement (f : α → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s

theorem integratedDecreasingRearrangement_apply (f : α → ℝ≥0∞) (t : ℝ) :
    μ.integratedDecreasingRearrangement f t =
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
  simp only [integratedDecreasingRearrangement]

/-- The integrals `∫₀ⁿ f*` increase to `∫ f dμ`. -/
theorem iSup_integratedDecreasingRearrangement (hf : AEMeasurable f μ) :
    ⨆ n : ℕ, μ.integratedDecreasingRearrangement f n = ∫⁻ y, f y ∂μ := by
  simp only [integratedDecreasingRearrangement_apply]
  have hmono : Monotone fun n : ℕ ↦ Ioc (0 : ℝ) n := fun m n hmn ↦
    Ioc_subset_Ioc_right (Nat.cast_le.2 hmn)
  rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le,
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x, μ.lintegral_decreasingRearrangement hf]

/-- Rearrangements that agree on positive arguments have the same integrated values. -/
theorem integratedDecreasingRearrangement_congr {f g : α → ℝ≥0∞}
    (h : EqOn (μ.decreasingRearrangement f) (μ.decreasingRearrangement g) (Ioi 0)) (t : ℝ) :
    μ.integratedDecreasingRearrangement f t = μ.integratedDecreasingRearrangement g t := by
  simp only [integratedDecreasingRearrangement_apply]
  exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h hs.1

/-- The integral of the decreasing rearrangement of `c 1_A` over `(0, t]` is `c min (t, μ A)`. -/
theorem integratedDecreasingRearrangement_indicator (A : Set α) (c : ℝ≥0∞) (t : ℝ) :
    μ.integratedDecreasingRearrangement (A.indicator fun _ ↦ c) t =
      c * min (ENNReal.ofReal t) (μ A) := by
  rw [μ.integratedDecreasingRearrangement_apply]
  simp_rw [μ.decreasingRearrangement_indicator]
  have hS : MeasurableSet {s : ℝ | ENNReal.ofReal s < μ A} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hind : (fun s : ℝ ↦ if ENNReal.ofReal s < μ A then c else 0) =
      {s : ℝ | ENNReal.ofReal s < μ A}.indicator fun _ ↦ c := by
    ext s
    simp [Set.indicator_apply]
  rw [hind, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_indicator_const hS,
    Measure.restrict_apply hS]
  congr 1
  rcases eq_or_ne (μ A) ∞ with hA | hA
  · simp [hA]
  have hset : {s : ℝ | ENNReal.ofReal s < μ A} ∩ Ioo 0 t = Ioo 0 t ∩ Iio (μ A).toReal := by
    ext s
    constructor
    · rintro ⟨hs, hs₀, hst⟩
      exact ⟨⟨hs₀, hst⟩, (ENNReal.ofReal_lt_iff_lt_toReal hs₀.le hA).1 hs⟩
    · rintro ⟨⟨hs₀, hst⟩, hs⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hs₀.le hA).2 hs, hs₀, hst⟩
  rw [hset, Ioo_inter_Iio, Real.volume_Ioo, sub_zero, ENNReal.ofReal_min,
    ENNReal.ofReal_toReal hA]

/-! ### Integrated decreasing rearrangements -/

theorem integratedDecreasingRearrangement_congr_ae {f g : α → ℝ≥0∞}
    (h : f =ᵐ[μ] g) (t : ℝ) :
    μ.integratedDecreasingRearrangement f t = μ.integratedDecreasingRearrangement g t := by
  simp only [integratedDecreasingRearrangement_apply, μ.decreasingRearrangement_congr_ae h]

theorem integratedDecreasingRearrangement_mono_ae {f g : α → ℝ≥0∞}
    (h : f ≤ᵐ[μ] g) (t : ℝ) :
    μ.integratedDecreasingRearrangement f t ≤ μ.integratedDecreasingRearrangement g t := by
  simp only [integratedDecreasingRearrangement_apply]
  exact lintegral_mono fun s ↦ μ.decreasingRearrangement_mono_ae h s

theorem integratedDecreasingRearrangement_const_mul (c : ℝ≥0∞) (f : α → ℝ≥0∞) (t : ℝ) :
    μ.integratedDecreasingRearrangement (fun x ↦ c * f x) t =
      c * μ.integratedDecreasingRearrangement f t := by
  simp_rw [integratedDecreasingRearrangement_apply, μ.decreasingRearrangement_const_mul]
  exact lintegral_const_mul _ (μ.measurable_decreasingRearrangement f)

/-- The integrated rearrangement is nondecreasing in the upper cutoff. -/
theorem monotone_integratedDecreasingRearrangement (f : α → ℝ≥0∞) :
    Monotone (μ.integratedDecreasingRearrangement f) := by
  intro s t hst
  simp only [integratedDecreasingRearrangement_apply]
  exact lintegral_mono_set (Ioc_subset_Ioc_right hst)

/-- The integrated rearrangement of the zero function vanishes at every cutoff. -/
@[simp] theorem integratedDecreasingRearrangement_zero_left (t : ℝ) :
    μ.integratedDecreasingRearrangement 0 t = 0 := by
  simp only [integratedDecreasingRearrangement_apply, decreasingRearrangement_zero_left,
    lintegral_zero]

/-- The integrated rearrangement vanishes at nonpositive cutoffs. -/
@[simp] theorem integratedDecreasingRearrangement_of_nonpos (f : α → ℝ≥0∞) (ht : t ≤ 0) :
    μ.integratedDecreasingRearrangement f t = 0 := by
  rw [integratedDecreasingRearrangement_apply, Ioc_eq_empty_of_le ht, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The integrated rearrangement tends to zero at zero from the right if it is
finite at a positive cutoff. -/
theorem tendsto_integratedDecreasingRearrangement_nhdsGT_zero {g : α → ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) (hfin : μ.integratedDecreasingRearrangement g r ≠ ∞) :
    Tendsto (μ.integratedDecreasingRearrangement g) (𝓝[>] 0) (𝓝 0) := by
  rw [μ.integratedDecreasingRearrangement_apply] at hfin
  have hvol : Tendsto (volume.restrict (Ioc (0 : ℝ) r) ∘ Ioc 0) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      fun s => Measure.restrict_apply_le _ _
    simpa [Real.volume_Ioc] using
      (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
  refine (tendsto_setLIntegral_zero hfin hvol).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with s ⟨_, hs⟩
  rw [μ.integratedDecreasingRearrangement_apply, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, min_eq_left hs]

/-- At each cutoff, integration of the rearrangement preserves countable directed suprema. -/
theorem integratedDecreasingRearrangement_iSup_of_ae_directed {ι : Type*} [Countable ι]
    {F : ι → α → ℝ≥0∞} (hF : Directed (fun f g ↦ f ≤ᵐ[μ] g) F) (t : ℝ) :
    μ.integratedDecreasingRearrangement (fun x ↦ ⨆ i, F i x) t =
      ⨆ i, μ.integratedDecreasingRearrangement (F i) t := by
  simp only [integratedDecreasingRearrangement_apply,
    μ.decreasingRearrangement_iSup_of_ae_directed hF]
  refine lintegral_iSup_directed_of_measurable
    (fun i ↦ μ.measurable_decreasingRearrangement (F i)) ?_
  intro i j
  obtain ⟨k, hi, hj⟩ := hF i j
  exact ⟨k, μ.decreasingRearrangement_mono_ae hi, μ.decreasingRearrangement_mono_ae hj⟩

/-- Since `f*` is antitone, `t f* t ≤ ∫₀ᵗ f*` for every `t : ℝ`. -/
theorem mul_decreasingRearrangement_le_integratedDecreasingRearrangement (f : α → ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal t * μ.decreasingRearrangement f t ≤
      μ.integratedDecreasingRearrangement f t := by
  rw [integratedDecreasingRearrangement_apply]
  calc ENNReal.ofReal t * μ.decreasingRearrangement f t
      = ∫⁻ _ in Ioc 0 t, μ.decreasingRearrangement f t := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s :=
        setLIntegral_mono (μ.measurable_decreasingRearrangement f) fun s hs ↦
          μ.antitone_decreasingRearrangement f hs.2

/-- For `t > 0`, the integral `∫₀ᵗ f*` vanishes exactly when `f = 0` almost everywhere. -/
theorem integratedDecreasingRearrangement_eq_zero_iff (ht : 0 < t) :
    μ.integratedDecreasingRearrangement f t = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `s f* s ≤ ∫₀ˢ f* ≤ ∫₀ᵗ f* = 0` makes `f*` vanish on `(0, t]`, so its limit at `0⁺`, the
    -- essential supremum of `f`, vanishes.
    have hzero : ∀ s ∈ Ioc 0 t, μ.decreasingRearrangement f s = 0 := fun s hs ↦ by
      have := (μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement f s).trans
        (((μ.monotone_integratedDecreasingRearrangement f hs.2).trans h.le))
      simpa [hs.1.not_ge] using this
    rw [← ENNReal.essSup_eq_zero_iff]
    exact tendsto_nhds_unique (μ.tendsto_decreasingRearrangement_nhdsGT_zero f)
      (tendsto_const_nhds.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT ht) fun s hs ↦
        (hzero s hs).symm))
  · rw [μ.integratedDecreasingRearrangement_congr_ae h]
    exact μ.integratedDecreasingRearrangement_zero_left t

/-! ### The `K`-functional of `(L¹, L∞)` -/

/-- For every level `c`, `∫₀ᵗ f* ≤ ∫ (f - c) + t c`. -/
theorem integratedDecreasingRearrangement_le_lintegral_sub (hf : AEMeasurable f μ) (t : ℝ)
    (c : ℝ≥0∞) :
    μ.integratedDecreasingRearrangement f t ≤
      ∫⁻ y, (f y - c) ∂μ + ENNReal.ofReal t * c := by
  rw [integratedDecreasingRearrangement_apply]
  calc ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s
      ≤ ∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c + c) :=
        lintegral_mono fun _ ↦ le_tsub_add
    _ = (∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c)) + ENNReal.ofReal t * c := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          mul_comm]
    _ ≤ (∫⁻ s in Ioi 0, (μ.decreasingRearrangement f s - c)) + ENNReal.ofReal t * c := by
        gcongr
        exact Ioc_subset_Ioi_self
    _ = ∫⁻ y, (f y - c) ∂μ + ENNReal.ofReal t * c := by
        simp_rw [← μ.decreasingRearrangement_sub_const f c]
        rw [μ.lintegral_decreasingRearrangement (hf.sub_const c)]

/-- The level `c = f* t` attains `∫₀ᵗ f* = ∫ (f - c) + t c`. -/
theorem integratedDecreasingRearrangement_eq_lintegral_sub (hf : AEMeasurable f μ) (t : ℝ) :
    μ.integratedDecreasingRearrangement f t =
      ∫⁻ y, (f y - μ.decreasingRearrangement f t) ∂μ +
        ENNReal.ofReal t * μ.decreasingRearrangement f t := by
  rcases le_or_gt t 0 with ht | ht
  · -- For `t ≤ 0` both sides vanish, since `f* t` is the essential supremum of `f`.
    rw [μ.integratedDecreasingRearrangement_of_nonpos f ht,
      ENNReal.ofReal_of_nonpos ht, zero_mul, add_zero, μ.decreasingRearrangement_of_nonpos f ht,
      lintegral_congr_ae ((ENNReal.ae_le_essSup f).mono fun y hy ↦ tsub_eq_zero_of_le hy),
      lintegral_zero]
  set c := μ.decreasingRearrangement f t
  have hanti := μ.antitone_decreasingRearrangement f
  -- Beyond `t` the function `f* - c` vanishes, and on `(0, t]` it is `f* - c ≥ 0`.
  have htail : ∫⁻ s in Ioi t, (μ.decreasingRearrangement f s - c) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ 0) fun s (hs : t < s) ↦ tsub_eq_zero_of_le (hanti hs.le), lintegral_zero]
  have hhead : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s =
      (∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement f s - c)) + ENNReal.ofReal t * c := by
    rw [← setLIntegral_congr_fun measurableSet_Ioc
      fun s (hs : s ∈ Ioc 0 t) ↦ tsub_add_cancel_of_le (hanti hs.2),
      lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
      mul_comm]
  rw [integratedDecreasingRearrangement_apply, hhead,
    ← μ.lintegral_decreasingRearrangement (hf.sub_const c), ← Ioc_union_Ioi_eq_Ioi ht.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  simp_rw [μ.decreasingRearrangement_sub_const f c, htail, add_zero]

/-- Once `t` is at least the total mass, `∫₀ᵗ f*` is the full integral of `f`. -/
theorem integratedDecreasingRearrangement_eq_lintegral_of_measure_univ_le
    (hf : AEMeasurable f μ) {t : ℝ} (h : μ univ ≤ ENNReal.ofReal t) :
    μ.integratedDecreasingRearrangement f t = ∫⁻ y, f y ∂μ := by
  simp [μ.integratedDecreasingRearrangement_eq_lintegral_sub hf t,
    μ.decreasingRearrangement_eq_zero_of_measure_univ_le f h]

/-- `∫₀ᵗ f*` is the infimum over levels `c` of `∫ (f - c) + t c`. -/
theorem integratedDecreasingRearrangement_eq_iInf_lintegral_sub (hf : AEMeasurable f μ)
    (t : ℝ) :
    μ.integratedDecreasingRearrangement f t =
      ⨅ c : ℝ≥0∞, ∫⁻ y, (f y - c) ∂μ + ENNReal.ofReal t * c :=
  le_antisymm (le_iInf (μ.integratedDecreasingRearrangement_le_lintegral_sub hf t))
    (iInf_le_of_le _ (μ.integratedDecreasingRearrangement_eq_lintegral_sub hf t).ge)

/-- If `ℓ` is finite and `∫₀ʳ f* ≤ K + r ℓ` for every `r > 0`, then `∫_{(0, r]} (f* - ℓ) ≤ K` for
every `r`. -/
private theorem setLIntegral_Ioc_decreasingRearrangement_sub_le {ℓ K : ℝ≥0∞} (hℓ : ℓ ≠ ∞)
    (h : ∀ r : ℝ, 0 < r → μ.integratedDecreasingRearrangement f r ≤ K + ENNReal.ofReal r * ℓ)
    (r : ℝ) : ∫⁻ s in Ioc 0 r, (μ.decreasingRearrangement f s - ℓ) ≤ K := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Ioc_eq_empty (not_lt.2 hr)]
  -- The integrand vanishes beyond `a = min (r, μ {ℓ < f})`, and on `(0, a)` it is `f* - ℓ` with
  -- `ℓ < f*`, so its integral is `∫₀ᵃ f* - a ℓ ≤ K`.
  set D := μ {y | ℓ < f y}
  set a := (min (ENNReal.ofReal r) D).toReal
  have ha : ENNReal.ofReal a = min (ENNReal.ofReal r) D :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
  have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg
  have har : a ≤ r := ENNReal.toReal_le_of_le_ofReal hr.le (min_le_left _ _)
  have htail : ∫⁻ s in Ioc a r, (μ.decreasingRearrangement f s - ℓ) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun s hs ↦ ?_).trans
      lintegral_zero
    refine tsub_eq_zero_of_le ((μ.decreasingRearrangement_le_iff).2 ?_)
    have has : min (ENNReal.ofReal r) D < ENNReal.ofReal s := by
      rw [← ha, ENNReal.ofReal_lt_ofReal_iff (ha₀.trans_lt hs.1)]
      exact hs.1
    rcases min_lt_iff.1 has with hrs | hDs
    · exact absurd (ENNReal.ofReal_le_ofReal hs.2) hrs.not_ge
    · exact hDs.le
  have hhead : (∫⁻ s in Ioc 0 a, (μ.decreasingRearrangement f s - ℓ)) + ENNReal.ofReal a * ℓ ≤
      μ.integratedDecreasingRearrangement f a := by
    calc (∫⁻ s in Ioc 0 a, (μ.decreasingRearrangement f s - ℓ)) + ENNReal.ofReal a * ℓ
        = ∫⁻ s in Ioo 0 a, (μ.decreasingRearrangement f s - ℓ + ℓ) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
            sub_zero, mul_comm ℓ, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      _ ≤ ∫⁻ s in Ioo 0 a, μ.decreasingRearrangement f s := by
          refine setLIntegral_mono (μ.measurable_decreasingRearrangement f) fun s hs ↦
            (tsub_add_cancel_of_le ((μ.lt_decreasingRearrangement_iff).2 ?_).le).le
          calc ENNReal.ofReal s < ENNReal.ofReal a :=
                (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hs.2)).2 hs.2
            _ ≤ D := ha ▸ min_le_right _ _
      _ = μ.integratedDecreasingRearrangement f a := by
          rw [integratedDecreasingRearrangement_apply, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hK : μ.integratedDecreasingRearrangement f a ≤ K + ENNReal.ofReal a * ℓ := by
    rcases ha₀.eq_or_lt with ha0 | ha0
    · rw [← ha0, μ.integratedDecreasingRearrangement_of_nonpos f le_rfl]
      exact zero_le
    · exact h a ha0
  calc ∫⁻ s in Ioc 0 r, (μ.decreasingRearrangement f s - ℓ)
      ≤ (∫⁻ s in Ioc 0 a, (μ.decreasingRearrangement f s - ℓ)) +
          ∫⁻ s in Ioc a r, (μ.decreasingRearrangement f s - ℓ) := by
        rw [← Ioc_union_Ioc_eq_Ioc ha₀ har]
        exact lintegral_union_le _ _ _
    _ ≤ K := by
        rw [htail, add_zero]
        exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hℓ)
          (hhead.trans hK)

/-- If `∫₀ʳ f* ≤ K + r ℓ` for every `r > 0`, then `∫ (f - ℓ) ≤ K`. This is the converse half of
`integratedDecreasingRearrangement_eq_iInf_lintegral_sub`: `∫ (f - ℓ)` is the supremum of
`∫₀ʳ f* - r ℓ` over `r > 0`. -/
theorem lintegral_sub_le_of_integratedDecreasingRearrangement_le (hf : AEMeasurable f μ)
    {ℓ K : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → μ.integratedDecreasingRearrangement f r ≤ K + ENNReal.ofReal r * ℓ) :
    ∫⁻ y, (f y - ℓ) ∂μ ≤ K := by
  rcases eq_or_ne ℓ ∞ with rfl | hℓ
  · simp
  -- `∫ (f - ℓ) = ∫_{(0, ∞)} (f* - ℓ)` is the supremum of the integrals over `(0, n]`.
  have hmono : Monotone fun n : ℕ ↦ Ioc (0 : ℝ) n := fun m n hmn ↦
    Ioc_subset_Ioc_right (Nat.cast_le.2 hmn)
  rw [← μ.lintegral_decreasingRearrangement (hf.sub_const ℓ)]
  simp_rw [μ.decreasingRearrangement_sub_const]
  rw [← iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x,
    setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le fun n ↦ μ.setLIntegral_Ioc_decreasingRearrangement_sub_le hℓ h n

/-- For a.e. disjoint `f` and `g` and every level `ℓ`,
`∫₀ᵗ (f + g)* ≤ ∫ (f - ℓ) + ∫ (g - ℓ) + t ℓ`: truncating a disjoint sum at `ℓ` truncates each
summand. -/
theorem integratedDecreasingRearrangement_add_le_of_ae_disjoint (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfg : ∀ᵐ y ∂μ, f y = 0 ∨ g y = 0) (t : ℝ) (ℓ : ℝ≥0∞) :
    μ.integratedDecreasingRearrangement (f + g) t ≤
      ∫⁻ y, (f y - ℓ) ∂μ + ∫⁻ y, (g y - ℓ) ∂μ + ENNReal.ofReal t * ℓ := by
  refine (μ.integratedDecreasingRearrangement_le_lintegral_sub (hf.add hg) t ℓ).trans ?_
  rw [← lintegral_add_left' (hf.sub_const ℓ)]
  gcongr ?_ + _
  refine (lintegral_congr_ae (hfg.mono fun y hy ↦ ?_)).le
  rcases hy with hy | hy <;> simp [hy]

/-- For a.e. disjoint functions whose integrated rearrangements admit affine upper bounds
with a common slope, the intercepts add. -/
theorem integratedDecreasingRearrangement_add_le_of_ae_disjoint_of_affine_bound
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hfg : ∀ᵐ y ∂μ, f y = 0 ∨ g y = 0)
    {a b ℓ : ℝ≥0∞}
    (hfa : ∀ r : ℝ, 0 < r → μ.integratedDecreasingRearrangement f r ≤ a + ENNReal.ofReal r * ℓ)
    (hgb : ∀ r : ℝ, 0 < r → μ.integratedDecreasingRearrangement g r ≤ b + ENNReal.ofReal r * ℓ)
    (t : ℝ) : μ.integratedDecreasingRearrangement (f + g) t ≤ a + b + ENNReal.ofReal t * ℓ :=
  (μ.integratedDecreasingRearrangement_add_le_of_ae_disjoint hf hg hfg t ℓ).trans
    (add_le_add (add_le_add
      (μ.lintegral_sub_le_of_integratedDecreasingRearrangement_le hf hfa)
      (μ.lintegral_sub_le_of_integratedDecreasingRearrangement_le hg hgb)) le_rfl)

/-- **Superadditivity across cutoffs.** For a.e. measurable `f` and `g` and cutoffs `s, t ≥ 0`,
`∫₀ˢ f* + ∫₀ᵗ g* ≤ ∫₀^{s + t} (f + g)*`. Compare van den Bosch's thesis, Proposition 5.3 and
Lemma 5.4. -/
theorem le_integratedDecreasingRearrangement_add (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.integratedDecreasingRearrangement f s + μ.integratedDecreasingRearrangement g t ≤
      μ.integratedDecreasingRearrangement (f + g) (s + t) := by
  -- Compare with the truncation formula `∫₀^{s + t} (f + g)* = inf_c (∫ (f + g - c) + (s + t) c)`,
  -- using `(a - c) + (b - c) ≤ a + b - c` pointwise.
  rw [μ.integratedDecreasingRearrangement_eq_iInf_lintegral_sub (hf.add hg)]
  refine le_iInf fun c ↦ ?_
  calc μ.integratedDecreasingRearrangement f s + μ.integratedDecreasingRearrangement g t
      ≤ (∫⁻ y, (f y - c) ∂μ + ENNReal.ofReal s * c) +
          (∫⁻ y, (g y - c) ∂μ + ENNReal.ofReal t * c) :=
        add_le_add (μ.integratedDecreasingRearrangement_le_lintegral_sub hf s c)
          (μ.integratedDecreasingRearrangement_le_lintegral_sub hg t c)
    _ = ∫⁻ y, ((f y - c) + (g y - c)) ∂μ + ENNReal.ofReal (s + t) * c := by
        rw [lintegral_add_left' (hf.sub_const c), ENNReal.ofReal_add hs ht]
        ring
    _ ≤ ∫⁻ y, ((f + g) y - c) ∂μ + ENNReal.ofReal (s + t) * c := by
        gcongr with y
        rcases eq_or_ne c ∞ with rfl | hctop
        · simp
        rcases le_total c (f y) with hc | hc
        · calc f y - c + (g y - c) ≤ f y - c + g y := add_le_add le_rfl tsub_le_self
            _ = (f + g) y - c := ENNReal.sub_add_eq_add_sub hc hctop
        · rw [tsub_eq_zero_of_le hc, zero_add, Pi.add_apply]
          exact tsub_le_tsub_right le_add_self c

/-- **Superadditivity across cutoffs.** For finitely many a.e. measurable functions `h i` and
cutoffs `τ i ≥ 0`, `∑ᵢ ∫₀^{τ i} (h i)* ≤ ∫₀^{∑ᵢ τ i} (∑ᵢ h i)*`. -/
theorem sum_integratedDecreasingRearrangement_le {ι : Type*} {s : Finset ι}
    {h : ι → α → ℝ≥0∞} (hh : ∀ i ∈ s, AEMeasurable (h i) μ) {τ : ι → ℝ}
    (hτ : ∀ i ∈ s, 0 ≤ τ i) :
    ∑ i ∈ s, μ.integratedDecreasingRearrangement (h i) (τ i) ≤
      μ.integratedDecreasingRearrangement (∑ i ∈ s, h i) (∑ i ∈ s, τ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hh hτ
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih hh.2 hτ.2)).trans
      (μ.le_integratedDecreasingRearrangement_add hh.1 (Finset.aemeasurable_sum s hh.2) hτ.1
        (Finset.sum_nonneg hτ.2))

/-- For finitely many a.e. measurable functions `h i`,
`∑ᵢ ∫₀ᵗ (h i)* ≤ ∫₀^{N t} (∑ᵢ h i)*`, where `N` is the number of functions. -/
theorem sum_integratedDecreasingRearrangement_le_card_mul {ι : Type*} {s : Finset ι}
    {h : ι → α → ℝ≥0∞} (hh : ∀ i ∈ s, AEMeasurable (h i) μ) (t : ℝ) :
    ∑ i ∈ s, μ.integratedDecreasingRearrangement (h i) t ≤
      μ.integratedDecreasingRearrangement (∑ i ∈ s, h i) (s.card * t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [μ.integratedDecreasingRearrangement_of_nonpos _ ht]
  simpa [Finset.sum_const, nsmul_eq_mul] using
    μ.sum_integratedDecreasingRearrangement_le hh (τ := fun _ ↦ t) fun _ _ ↦ ht.le

private theorem lintegral_decreasingRearrangement_add_le_of_aemeasurable
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (t : ℝ) :
    μ.integratedDecreasingRearrangement (f + g) t ≤
      μ.integratedDecreasingRearrangement f t + μ.integratedDecreasingRearrangement g t := by
  -- Test the infimum formula for `f + g` at the sum of the levels attaining it for `f` and `g`.
  rw [μ.integratedDecreasingRearrangement_eq_lintegral_sub hf t,
    μ.integratedDecreasingRearrangement_eq_lintegral_sub hg t]
  set a := μ.decreasingRearrangement f t
  set b := μ.decreasingRearrangement g t
  calc μ.integratedDecreasingRearrangement (f + g) t
      ≤ ∫⁻ y, ((f + g) y - (a + b)) ∂μ + ENNReal.ofReal t * (a + b) :=
        μ.integratedDecreasingRearrangement_le_lintegral_sub (hf.add hg) t (a + b)
    _ ≤ ∫⁻ y, ((f y - a) + (g y - b)) ∂μ + ENNReal.ofReal t * (a + b) := by
        gcongr ?_ + _
        exact lintegral_mono fun _ ↦ add_tsub_add_le_tsub_add_tsub
    _ = ∫⁻ y, (f y - a) ∂μ + ENNReal.ofReal t * a +
          (∫⁻ y, (g y - b) ∂μ + ENNReal.ofReal t * b) := by
        rw [lintegral_add_left' (hf.sub_const a), mul_add]
        ring

/-- The integrated decreasing rearrangement is subadditive for arbitrary functions.
Adapted from `GM.thesis_lemma_3_17` in P. van den Bosch's formalization. -/
theorem integratedDecreasingRearrangement_add_le (f g : α → ℝ≥0∞) (t : ℝ) :
    μ.integratedDecreasingRearrangement (f + g) t ≤
      μ.integratedDecreasingRearrangement f t + μ.integratedDecreasingRearrangement g t := by
  obtain ⟨F, hF, hfF, hrf⟩ := μ.exists_measurable_ge_decreasingRearrangement_eq f
  obtain ⟨G, hG, hgG, hrg⟩ := μ.exists_measurable_ge_decreasingRearrangement_eq g
  rw [← μ.integratedDecreasingRearrangement_congr (fun s _ ↦ congrFun hrf s) t,
    ← μ.integratedDecreasingRearrangement_congr (fun s _ ↦ congrFun hrg s) t]
  exact (μ.integratedDecreasingRearrangement_mono_ae (ae_of_all _ (add_le_add hfF hgG)) t).trans
    (μ.lintegral_decreasingRearrangement_add_le_of_aemeasurable hF.aemeasurable hG.aemeasurable t)

/-- For any splitting `f ≤ g + h`, `∫₀ᵗ f* ≤ ∫ g + t ess sup h`: this is the lower bound for the
`K`-functional of `(L¹, L∞)`. -/
theorem integratedDecreasingRearrangement_le_lintegral_add_mul_essSup (hf : AEMeasurable f μ)
    (t : ℝ) {h : α → ℝ≥0∞} (hfg : f ≤ᵐ[μ] g + h) :
    μ.integratedDecreasingRearrangement f t ≤
      ∫⁻ y, g y ∂μ + ENNReal.ofReal t * essSup h μ := by
  refine (μ.integratedDecreasingRearrangement_le_lintegral_sub hf t (essSup h μ)).trans ?_
  gcongr ?_ + _
  refine lintegral_mono_ae ((hfg.and (ENNReal.ae_le_essSup h)).mono fun y hy ↦ ?_)
  exact tsub_le_iff_right.2 (hy.1.trans (add_le_add le_rfl hy.2))

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The `K`-functional of `(L¹, L∞)`.** For an a.e. strongly measurable `f`,
`∫₀ᵗ ‖f‖* = inf {‖f₀‖₁ + t ‖f₁‖_∞ | f₀ + f₁ = f}`, the infimum being attained by the radial
retraction of `f` at the level `‖f‖* t`. -/
theorem integratedDecreasingRearrangement_enorm_eq_iInf_eLpNorm {f : α → E}
    (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t =
      ⨅ (f₀ : α → E) (f₁ : α → E) (_ : f₀ + f₁ = f),
        eLpNorm f₀ 1 μ + ENNReal.ofReal t * eLpNorm f₁ ∞ μ := by
  refine le_antisymm (le_iInf fun f₀ ↦ le_iInf fun f₁ ↦ le_iInf fun hsum ↦ ?_) ?_
  · subst hsum
    by_cases h₀ : AEStronglyMeasurable f₀ μ
    · have h₁ : AEStronglyMeasurable f₁ μ := by simpa using hf.sub h₀
      rw [eLpNorm_one_eq_lintegral_eNorm h₀, eLpNorm_exponent_top h₁,
        eLpNormEssSup_eq_essSup_eNorm]
      exact μ.integratedDecreasingRearrangement_le_lintegral_add_mul_essSup hf.eNorm t
        (ae_of_all _ fun y ↦ eNorm_add_le (f₀ y) (f₁ y))
    · simp [eLpNorm_of_not_aestronglyMeasurable h₀]
  · set c := μ.decreasingRearrangement (‖f ·‖ₑ) t
    rcases eq_or_ne c ∞ with hc | hc
    · -- No truncation: `f₀ = 0` and `f₁ = f`. Here `‖f‖* = ∞` on `(0, t]`.
      refine iInf_le_of_le 0 (iInf_le_of_le f (iInf_le_of_le (zero_add f) ?_))
      rw [eLpNorm_zero, zero_add]
      calc ENNReal.ofReal t * eLpNorm f ∞ μ ≤ ∫⁻ _ in Ioc 0 t, c := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, hc]
            gcongr
            exact le_top
        _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (‖f ·‖ₑ) s :=
            setLIntegral_mono (by fun_prop) fun s hs ↦
              μ.antitone_decreasingRearrangement _ hs.2
    · -- Radial retraction of `f` at the level `c = ‖f‖* t`.
      have hr : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      have hcr : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
      set f₁ : α → E := fun y ↦ TauCeti.radialRetraction c.toReal (f y)
      have hf₁ : AEStronglyMeasurable f₁ μ :=
        (TauCeti.lipschitzWith_radialRetraction hr).continuous.comp_aestronglyMeasurable hf
      refine iInf_le_of_le (f - f₁) (iInf_le_of_le f₁ (iInf_le_of_le (sub_add_cancel f f₁) ?_))
      have htrunc : ∀ y, ‖f y - f₁ y‖ₑ = ‖f y‖ₑ - c ∧ ‖f₁ y‖ₑ ≤ c := fun y ↦ by
        rw [TauCeti.enorm_sub_radialRetraction hr, TauCeti.enorm_radialRetraction hr, hcr]
        exact ⟨rfl, min_le_right _ _⟩
      rw [eLpNorm_one_eq_lintegral_eNorm (hf.sub hf₁), eLpNorm_exponent_top hf₁,
        eLpNormEssSup_eq_essSup_eNorm,
        μ.integratedDecreasingRearrangement_eq_lintegral_sub hf.eNorm t]
      gcongr ?_ + _ * ?_
      · exact (lintegral_congr fun y ↦ (htrunc y).1).le
      · exact essSup_le_of_ae_le c (ae_of_all _ fun y ↦ (htrunc y).2)

end Normed

section Dyadic

/-- A pointwise bound `‖g‖* ≤ M` on `(0, ∞)` for the decreasing rearrangement of `‖g‖` bounds the
`Lʳ` seminorm of `g` by the `Lʳ(0, ∞)` seminorm of `M`. -/
theorem eLpNorm_le_eLpNorm_of_decreasingRearrangement_le {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {g : α → ε} (hg : AEStronglyMeasurable g μ) {M : ℝ → ℝ≥0∞}
    (hM : ∀ u, 0 < u → μ.decreasingRearrangement (‖g ·‖ₑ) u ≤ M u) (r : ℝ≥0∞) :
    eLpNorm g r μ ≤ eLpNorm M r (volume.restrict (Ioi 0)) := by
  rw [← eLpNorm_eNorm _ hg, ← μ.eLpNorm_decreasingRearrangement hg.eNorm]
  refine eLpNorm_mono_eNorm_ae (μ.measurable_decreasingRearrangement _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  simpa only [eNorm_eq_self] using hM u hu

/-- A set `I ⊆ ℝ` of Lebesgue measure `ℓ` has measure at most `ℓ` for Lebesgue measure restricted
to `(0, ∞)`, so its measure raised to `1 / r` is at most `ℓ ^ (1 / r)`. -/
private theorem restrict_Ioi_rpow_le {I : Set ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hI : volume I = .ofReal ℓ)
    (r : ℝ≥0∞) :
    volume.restrict (Ioi 0) I ^ (1 / r.toReal) ≤ ENNReal.ofReal (ℓ ^ (r⁻¹).toReal) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hℓ ENNReal.toReal_nonneg, ENNReal.toReal_inv, ← one_div,
    ← hI]
  gcongr
  exact Measure.restrict_le_self

variable {E : Type*} [NormedAddCommGroup E] {g : α → E} {r : ℝ≥0∞}

/-- The part of `g` above the level `g*(s)` has `Lʳ` seminorm at most
`∑ₙ g*(2⁻¹ ^ (n + 1) s) (2⁻¹ ^ (n + 1) s) ^ (1 / r)`, where `g*` is the decreasing rearrangement of
`‖g‖`. -/
theorem eLpNorm_indicator_setOf_lt_le (hg : AEStronglyMeasurable g μ) (hr : 1 ≤ r) (hs : 0 < s) :
    eLpNorm ({x | μ.decreasingRearrangement (‖g ·‖ₑ) s < ‖g x‖ₑ}.indicator g) r μ ≤
      ∑' n : ℕ, μ.decreasingRearrangement (‖g ·‖ₑ) (2⁻¹ ^ (n + 1) * s) *
        ENNReal.ofReal ((2⁻¹ ^ (n + 1) * s) ^ (r⁻¹).toReal) := by
  set R := μ.decreasingRearrangement (‖g ·‖ₑ)
  set A := {x | R s < ‖g x‖ₑ}
  have hA : NullMeasurableSet A μ := nullMeasurableSet_lt aemeasurable_const hg.eNorm
  -- The rearrangement of `‖g 1_A‖` is at most `g*` and vanishes beyond `s`.
  refine (μ.eLpNorm_le_eLpNorm_of_decreasingRearrangement_le (hg.indicator₀ hA)
    (M := fun u ↦ ∑' n : ℕ,
      (Ioc (2⁻¹ ^ (n + 1) * s) (2⁻¹ ^ n * s)).indicator (fun _ ↦ R (2⁻¹ ^ (n + 1) * s)) u)
    (fun u hu ↦ ?_) r).trans
    ((eLpNorm_tsum_indicator_const_le (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) _ hr).trans
      (tsum_le_tsum fun n ↦ ?_))
  · simp only [eNorm_indicator_eq_indicator_eNorm]
    rcases le_or_gt u s with hus | hsu
    · exact (μ.decreasingRearrangement_mono (indicator_le_self _ _) u).trans
        (((μ.antitone_decreasingRearrangement _).antitoneOn _).le_tsum_indicator_Ioc one_lt_two hu
          hus)
    · exact (μ.decreasingRearrangement_indicator_setOf_lt_eq_zero _ hsu.le).trans_le zero_le
  · gcongr
    refine restrict_Ioi_rpow_le (by positivity) ?_ r
    rw [Real.volume_Ioc, pow_succ]
    ring_nf

/-- The part of `g` at or below the level `g*(s)` has `Lʳ` seminorm at most
`g*(s) s ^ (1 / r) + ∑ₙ g*(2 ^ n s) (2 ^ n s) ^ (1 / r)`, where `g*` is the decreasing rearrangement
of `‖g‖`. -/
theorem eLpNorm_indicator_compl_setOf_lt_le (hg : AEStronglyMeasurable g μ) (hr : 1 ≤ r)
    (hs : 0 < s) :
    eLpNorm ({x | μ.decreasingRearrangement (‖g ·‖ₑ) s < ‖g x‖ₑ}ᶜ.indicator g) r μ ≤
      μ.decreasingRearrangement (‖g ·‖ₑ) s * ENNReal.ofReal (s ^ (r⁻¹).toReal) +
        ∑' n : ℕ, μ.decreasingRearrangement (‖g ·‖ₑ) (2 ^ n * s) *
          ENNReal.ofReal ((2 ^ n * s) ^ (r⁻¹).toReal) := by
  set R := μ.decreasingRearrangement (‖g ·‖ₑ)
  set A := {x | R s < ‖g x‖ₑ}
  have hA : NullMeasurableSet Aᶜ μ := (nullMeasurableSet_lt aemeasurable_const hg.eNorm).compl
  set M₀ : ℝ → ℝ≥0∞ := (Ioc 0 s).indicator fun _ ↦ R s
  set M₁ : ℝ → ℝ≥0∞ := fun u ↦ ∑' n : ℕ,
    (Ico (2 ^ n * s) (2 ^ (n + 1) * s)).indicator (fun _ ↦ R (2 ^ n * s)) u
  -- The rearrangement of `‖g 1_{Aᶜ}‖` is at most `min (g*, g*(s))`.
  refine (μ.eLpNorm_le_eLpNorm_of_decreasingRearrangement_le (hg.indicator₀ hA) (M := M₀ + M₁)
    (fun u hu ↦ ?_) r).trans
    ((eLpNorm_add_le hr).trans (add_le_add ?_ ((eLpNorm_tsum_indicator_const_le
      (fun _ ↦ measurableSet_Ico.nullMeasurableSet) _ hr).trans (tsum_le_tsum fun n ↦ ?_))))
  · simp only [eNorm_indicator_eq_indicator_eNorm]
    have h := μ.decreasingRearrangement_indicator_compl_setOf_lt_le (‖g ·‖ₑ) s u
    rcases le_or_gt u s with hus | hsu
    · exact le_add_right ((h.trans (min_le_right _ _)).trans_eq
        (indicator_of_mem (show u ∈ Ioc 0 s from ⟨hu, hus⟩) fun _ ↦ R s).symm)
    · exact le_add_left ((h.trans (min_le_left _ _)).trans
        (((μ.antitone_decreasingRearrangement _).antitoneOn _).le_tsum_indicator_Ico one_lt_two hs
          hsu.le))
  · refine (eLpNorm_indicator_const_le _ r measurableSet_Ioc.nullMeasurableSet).trans ?_
    rw [eNorm_eq_self]
    gcongr
    exact restrict_Ioi_rpow_le hs.le (by rw [Real.volume_Ioc, sub_zero]) r
  · gcongr
    refine restrict_Ioi_rpow_le (by positivity) ?_ r
    rw [Real.volume_Ico, pow_succ]
    ring_nf

end Dyadic

end MeasureTheory.Measure
