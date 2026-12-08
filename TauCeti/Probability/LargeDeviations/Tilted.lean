/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.LargeDeviations.Varadhan
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Topology.Instances.EReal

/-!
# Exponential tilting of a large deviation principle

Let a family of measures `μ i` satisfy a large deviation principle with inverse speed `ε → 0`
and rate function `I`, and let `F` be a bounded continuous function. Tilting each `μ i` by
`F / ε i` (Mathlib's `MeasureTheory.Measure.tilted`) gives, for finite nonzero `μ i`, the
probability measures with density proportional to `exp (F / ε i)`. They satisfy the large
deviation principle with the rate function `I - F + sup_y (F y - I y)` (Ellis, Theorem II.7.2;
Klenke, Theorem 23.19), which is good when `I` is.

The measure of a set `A` under the tilted law is the ratio of `∫⁻_A exp (F / ε i) dμ i` and the
full exponential moment `∫⁻ exp (F / ε i) dμ i`. By Varadhan's lemma the normalized logarithm of
the denominator tends to `sup_y (F y - I y)`. For a closed set the numerator is bounded by the
upper bound of Varadhan's lemma restricted to the set
(`TauCeti.Probability.HasLDP.limsup_coe_mul_log_setLIntegral_exp_le`), and for an open set by the
restricted lower bound (`TauCeti.Probability.HasLDP.le_liminf_coe_mul_log_setLIntegral_exp`).
Neither goodness of the rate function nor total mass `1` is needed: the upper bound on the whole
space makes the measures eventually finite, and the rate function only has to be finite
somewhere, so that `sup_y (F y - I y)` is a real number.

## Main definitions

* `TauCeti.Probability.tiltedRate I F`: the rate function `I - F + sup (F - I)` of a family
  tilted by `F`.

## Main results

* `TauCeti.Probability.coe_tiltedRate`, `TauCeti.Probability.neg_coe_tiltedRate`,
  `TauCeti.Probability.tiltedRate_eq_top_iff`: when `sup (F - I)` is a real number, the tilted
  rate is `I - F + sup (F - I)` without truncation, and it is `⊤` exactly where `I` is.
* `TauCeti.Probability.lowerSemicontinuous_tiltedRate`,
  `TauCeti.Probability.IsGoodRateFunction.tiltedRate`: for an upper semicontinuous `F`, the tilted
  rate is lower semicontinuous, and it is good when `I` is.
* `TauCeti.Probability.coe_mul_log_tilted_apply`: the normalized logarithm of a tilted measure is
  a difference of normalized logarithms of exponential moments.
* `TauCeti.Probability.HasLDP.tilted`: the tilted family satisfies the large deviation principle
  with rate `tiltedRate I F`.

## Implementation notes

The tilted rate is formed in `EReal` and returned to `ℝ≥0∞` by `EReal.toENNReal`. When
`sup_y (F y - I y)` is a real number `c`, for example when `F` is bounded above and `I` is finite
somewhere (`TauCeti.EReal.exists_iSup_coe_sub_coe_ennreal_eq_coe`), the value `I x - F x + c` is
nonnegative, because `F x - I x ≤ c` for every `x`. Then the truncation changes nothing and the
rate is `⊤` exactly where `I` is. Otherwise the rate is constant: `0` when the supremum is `⊥`
(that is, when `I` is `⊤` everywhere) and `⊤` when the supremum is `⊤`.

## References

* R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer (1985),
  Theorem II.7.2.
* A. Klenke, *Probability Theory*, 3rd ed., Springer (2020), Theorem 23.19.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

variable {ι X : Type*}

section Rate

variable {I : X → ℝ≥0∞} {F : X → ℝ}

/-- The rate function of a family tilted by `F`: `I x - F x + sup_y (F y - I y)`, formed in
`EReal` and truncated into `ℝ≥0∞`. -/
noncomputable def tiltedRate (I : X → ℝ≥0∞) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  ((I x : EReal) - F x + ⨆ y, ((F y : EReal) - I y)).toENNReal

theorem tiltedRate_def (I : X → ℝ≥0∞) (F : X → ℝ) (x : X) :
    tiltedRate I F x = ((I x : EReal) - F x + ⨆ y, ((F y : EReal) - I y)).toENNReal := by
  rw [tiltedRate]

/-- When `sup_y (F y - I y)` is a real number `c`, the tilted rate is `I x - F x + c` without
truncation. -/
theorem coe_tiltedRate {c : ℝ} (hc : ⨆ y, ((F y : EReal) - I y) = c) (x : X) :
    (tiltedRate I F x : EReal) = (I x : EReal) - F x + c := by
  rw [tiltedRate_def, hc]
  by_cases hx : I x = ⊤
  · simp [hx]
  have hle : (F x : EReal) - I x ≤ c := hc ▸ le_iSup (fun y => (F y : EReal) - I y) x
  rw [← EReal.coe_ennreal_toReal hx] at hle ⊢
  norm_cast at hle ⊢
  exact EReal.coe_toENNReal (EReal.coe_nonneg.2 (by linarith))

/-- When `sup_y (F y - I y)` is a real number `c`, the negated tilted rate is `F x - I x - c`. -/
theorem neg_coe_tiltedRate {c : ℝ} (hc : ⨆ y, ((F y : EReal) - I y) = c) (x : X) :
    -(tiltedRate I F x : EReal) = (F x : EReal) - I x + -c := by
  rw [coe_tiltedRate hc]
  by_cases hx : I x = ⊤
  · simp [hx]
  rw [← EReal.coe_ennreal_toReal hx]
  norm_cast
  ring

/-- When `sup_y (F y - I y)` is a real number, the tilted rate is `⊤` exactly where `I` is. -/
theorem tiltedRate_eq_top_iff {c : ℝ} (hc : ⨆ y, ((F y : EReal) - I y) = c) {x : X} :
    tiltedRate I F x = ⊤ ↔ I x = ⊤ := by
  rw [← EReal.coe_ennreal_eq_top_iff, coe_tiltedRate hc]
  by_cases hx : I x = ⊤
  · simp [hx]
  rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_sub, ← EReal.coe_add]
  exact iff_of_false (EReal.coe_ne_top _) hx

variable [TopologicalSpace X]

/-- For a lower semicontinuous `I` and an upper semicontinuous `F`, the tilted rate is lower
semicontinuous. -/
theorem lowerSemicontinuous_tiltedRate (hI : LowerSemicontinuous I)
    (hF : UpperSemicontinuous F) :
    LowerSemicontinuous (tiltedRate I F) := by
  -- If `sup_y (F y - I y)` is `⊥` or `⊤`, the tilted rate is constant, `0` or `⊤`.
  by_cases hbot : ⨆ y, ((F y : EReal) - I y) = ⊥
  · have h0 : tiltedRate I F = fun _ => 0 := funext fun x => by
      rw [tiltedRate_def, hbot, EReal.add_bot, EReal.toENNReal_bot]
    exact h0 ▸ lowerSemicontinuous_const
  by_cases htop : ⨆ y, ((F y : EReal) - I y) = ⊤
  · have h0 : tiltedRate I F = fun _ => ⊤ := funext fun x => by
      rw [tiltedRate_def, htop, EReal.add_top_of_ne_bot, EReal.toENNReal_top]
      rw [sub_eq_add_neg]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩
    exact h0 ▸ lowerSemicontinuous_const
  set c := (⨆ y, ((F y : EReal) - I y)).toReal
  have hc : ⨆ y, ((F y : EReal) - I y) = c := (EReal.coe_toReal htop hbot).symm
  -- `I x - F x + c = I x + (c - F x)`, a sum of two lower semicontinuous terms, the second real.
  have hsum : tiltedRate I F = fun x => ((I x : EReal) + ((c - F x : ℝ) : EReal)).toENNReal := by
    ext x
    rw [tiltedRate_def, hc, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      add_comm (-(F x : EReal))]
  rw [hsum]
  exact EReal.continuous_toENNReal.comp_lowerSemicontinuous
    ((continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hI
      fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff.2).add'
      ((continuous_coe_real_ereal.comp (continuous_sub_left c)).comp_upperSemicontinuous_antitone
        hF fun _ _ h => EReal.coe_le_coe_iff.2 (sub_le_sub_left h c))
      fun x => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
    fun _ _ => EReal.toENNReal_le_toENNReal

/-- For a good rate function `I` that is finite somewhere and an upper semicontinuous `F` bounded
above, the tilted rate is good: its sublevel sets are closed subsets of sublevel sets of `I`. -/
theorem IsGoodRateFunction.tiltedRate (hI : IsGoodRateFunction I) (hF : UpperSemicontinuous F)
    {M : ℝ} (hM : ∀ x, F x ≤ M) (hfin : ∃ x, I x ≠ ⊤) : IsGoodRateFunction (tiltedRate I F) := by
  obtain ⟨c, hc⟩ := TauCeti.EReal.exists_iSup_coe_sub_coe_ennreal_eq_coe hM hfin
  have hlsc := lowerSemicontinuous_tiltedRate hI.lowerSemicontinuous hF
  refine ⟨hlsc, fun α hα => (hI.isCompact_sublevel (α + ENNReal.ofReal (M - c))
    (ENNReal.add_ne_top.2 ⟨hα, ENNReal.ofReal_ne_top⟩)).of_isClosed_subset
      (hlsc.isClosed_preimage α) fun x hx => ?_⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  -- `I x = tiltedRate I F x + F x - c ≤ α + (M - c)`.
  have hJ := neg_coe_tiltedRate hc x
  by_cases hIx : I x = ⊤
  · exact absurd (top_le_iff.1 ((tiltedRate_eq_top_iff hc).2 hIx ▸ hx)) hα
  rw [← EReal.coe_ennreal_toReal hIx, ← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top hα hx)]
    at hJ
  norm_cast at hJ
  rw [← ENNReal.ofReal_toReal hIx, ← ENNReal.ofReal_toReal hα]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [ENNReal.toReal_mono hα hx, hM x]

end Rate

variable [MeasurableSpace X]

/-- The normalized logarithm of the measure of a set `A` under the law tilted by `f / e` is the
normalized logarithm of the exponential moment of `f` over `A`, minus that of the full
exponential moment. -/
theorem coe_mul_log_tilted_apply {ν : Measure X} [SFinite ν] {f : X → ℝ} {e : ℝ≥0}
    (hf : Integrable (fun x => Real.exp (f x / e)) ν) (A : Set X) :
    ((e : ℝ) : EReal) * ENNReal.log (ν.tilted (fun x => f x / e) A) =
      ((e : ℝ) : EReal) * ENNReal.log (∫⁻ x in A, ENNReal.ofReal (Real.exp (f x / e)) ∂ν) +
        -(((e : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / e)) ∂ν)) := by
  rw [TauCeti.tilted_apply_eq_div hf, div_eq_mul_inv (G := ℝ≥0∞), ENNReal.log_mul_add,
    ENNReal.log_inv, EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast e.coe_nonneg)
      (EReal.coe_ne_top _), mul_neg]

variable [TopologicalSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}

/-- **Exponential tilting.** Let measures `μ i` satisfy a large deviation principle with rate
function `I` at an inverse speed tending to `0`, and let `I` be finite somewhere. For a
bounded continuous `F`, the laws `(μ i).tilted (F / ε i)` satisfy the large deviation principle
with rate function `tiltedRate I F = I - F + sup_y (F y - I y)` (Ellis, Theorem II.7.2; Klenke,
Theorem 23.19).

For probability measures along a nontrivial filter, `I` is finite somewhere by
`TauCeti.Probability.HasLDP.iInf_eq_zero`. -/
theorem HasLDP.tilted [OpensMeasurableSpace X]
    (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0)) (hI : ∃ x, I x ≠ ⊤) (F : X →ᵇ ℝ) :
    HasLDP l ε (fun i => (μ i).tilted fun x => F x / ε i) (tiltedRate I F) := by
  obtain ⟨c, hc⟩ := TauCeti.EReal.exists_iSup_coe_sub_coe_ennreal_eq_coe F.apply_le_norm hI
  -- The normalized logarithm of a tilted measure splits into a restricted exponential moment and
  -- the negated normalized logarithm of the full one, which tends to `-c` by Varadhan's lemma.
  have hneg : Tendsto (fun i => -(((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i))) l (𝓝 (-(c : EReal))) :=
    (continuous_neg.tendsto _).comp (hc ▸ (h.laplacePrinciple hε).tendsto F)
  -- The measures are eventually finite, by the upper bound on `univ`.
  have hfin : ∀ᶠ i in l, μ i Set.univ < ⊤ := by
    have hlt := (h.upper_bound Set.univ isClosed_univ).trans_lt
      ((EReal.neg_le.2 (by simpa using EReal.coe_ennreal_nonneg _)).trans_lt EReal.zero_lt_top)
    filter_upwards [eventually_lt_of_limsup_lt hlt, h.eventually_pos] with i hi hpos
    refine lt_top_iff_ne_top.2 fun htop => hi.ne ?_
    rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (NNReal.coe_pos.2 hpos)]
  have hlog (A : Set X) :
      (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((μ i).tilted (fun x => F x / ε i) A)) =ᶠ[l]
        (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x in A, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i)) +
        fun i => -(((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i)) :=
    hfin.mono fun i hi => by
      have : IsFiniteMeasure (μ i) := ⟨hi⟩
      -- `exp (F / ε i)` is bounded by `exp (‖F‖ / ε i)`, hence integrable for a finite measure.
      refine coe_mul_log_tilted_apply (.of_bound
        (F.continuous.div_const _).rexp.measurable.aestronglyMeasurable
        (Real.exp (‖F‖ / ε i)) (ae_of_all _ fun x => ?_)) A
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.apply_le_norm x) (ε i).coe_nonneg)
  have hc₁ : (-(c : EReal)) ≠ ⊤ := by simp
  have hc₂ : (-(c : EReal)) ≠ ⊥ := by simp
  refine ⟨lowerSemicontinuous_tiltedRate h.lowerSemicontinuous F.continuous.upperSemicontinuous,
    fun G hG => ?_, fun C hC => ?_⟩
  · rw [liminf_congr (hlog G), EReal.liminf_add_of_right_tendsto hneg (Or.inr hc₁) (Or.inr hc₂)]
    calc -((⨅ x ∈ G, tiltedRate I F x : ℝ≥0∞) : EReal)
        ≤ (⨆ x ∈ G, ((F x : EReal) - I x)) + -c :=
          TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx =>
            (neg_coe_tiltedRate hc x).trans_le
              (add_le_add (le_iSup₂ (f := fun y _ => (F y : EReal) - I y) x hx) le_rfl)
      _ ≤ _ := add_le_add (h.le_liminf_coe_mul_log_setLIntegral_exp
          F.continuous.lowerSemicontinuous hG) le_rfl
  · rw [limsup_congr (hlog C), EReal.limsup_add_of_right_tendsto hneg (Or.inr hc₁) (Or.inr hc₂)]
    refine (add_le_add (h.limsup_coe_mul_log_setLIntegral_exp_le hε
      F.continuous.upperSemicontinuous F.apply_le_norm hC hC.measurableSet) le_rfl).trans ?_
    -- `sup_{x ∈ C} (F x - I x) - c` is the supremum over `C` of the negated tilted rate.
    rw [← EReal.le_sub_iff_add_le (Or.inl hc₂) (Or.inl hc₁)]
    refine iSup₂_le fun x hx => ?_
    rw [EReal.le_sub_iff_add_le (Or.inl hc₂) (Or.inl hc₁), ← neg_coe_tiltedRate hc x]
    exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (iInf₂_le (f := fun y _ => tiltedRate I F y) x hx))

end TauCeti.Probability
