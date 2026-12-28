/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
-- Proof-only: Hölder's inequality for finitely many functions.
import Mathlib.MeasureTheory.Integral.MeanInequalities
-- Proof-only: the tails of the exponential density.
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
-- Proof-only: the layer-cake formula for `exp (-c f)`.
import TauCeti.MeasureTheory.Integral.LayerCake.Exp

/-!
# Short gaps between successive random times

Let `τ₀ ≤ τ₁ ≤ τ₂ ≤ ⋯` be random times with values in `[0, ∞]`, fix a horizon `T`, and suppose
that each gap after a time before the horizon is short only with small probability:

`μ {τⱼ < T, τⱼ₊₁ - τⱼ < y} ≤ F y` for `y > 0`.

Then for every integer `L ≥ 1` the probability that *some* gap after a time before the horizon is
shorter than `x` is at most

`L F(x) + L e^T ∫_0^∞ e^{-L y} F(y) dy`

(`TauCeti.measure_exists_lt_and_sub_lt_le`). The first `L` gaps are bounded one by one, and the
event that the `L`-th time comes before `T` is bounded through Hölder's inequality: before the
horizon the first `L` gaps add up to less than `T`, while each has small exponential moment
`E [1{τⱼ < T} e^{-L (τⱼ₊₁ - τⱼ)}] ≤ ∫_0^∞ L e^{-L y} F(y) dy`. The measure need not be finite.

Splitting the integral at a level `x₀` gives the cruder bound
`L F(x) + e^T (F(x) + F(x₀) + e^{-L x₀} μ(Ω))`
(`TauCeti.measure_exists_lt_and_sub_lt_le_add`). For a family of probability measures it shows
that if `limsupᵢ Fᵢ(x) → 0` as `x ↓ 0`, then so does the `limsup` of the probability of a short
gap before the horizon (`TauCeti.tendsto_limsup_measure_exists_lt_and_sub_lt`): choose `x₀`, then
`L`, then `x`.

This is the union bound over the successive rises of a rescaled height process in the tightness
argument for the height process of a sequence of Galton–Watson trees, where the bound `F` comes
from the regeneration of the height at the rise times.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Lemma 2.3.3.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Before the horizon, the gaps of a nondecreasing sequence of times add up to less than the
horizon: if `t L < T` then `∑_{j < L} (t (j + 1) - t j) < T`. -/
private theorem sum_toReal_sub_lt {t : ℕ → ℝ≥0∞} (ht : Monotone t) {T : ℝ} {L : ℕ}
    (hL : t L < ENNReal.ofReal T) : ∑ j ∈ range L, (t (j + 1) - t j).toReal < T := by
  have hfin : ∀ j ≤ L, t j ≠ ∞ := fun j hj ↦ ((ht hj).trans_lt hL).ne_top
  have hsum : ∑ j ∈ range L, (t (j + 1) - t j).toReal = (t L).toReal - (t 0).toReal := by
    rw [← sum_range_sub (fun j ↦ (t j).toReal)]
    exact sum_congr rfl fun j hj ↦
      ENNReal.toReal_sub_of_le (ht j.le_succ) (hfin (j + 1) (mem_range.1 hj))
  have hT : 0 < T := by
    by_contra hT
    simp [ENNReal.ofReal_of_nonpos (not_lt.1 hT)] at hL
  have htL : (t L).toReal < T :=
    ((ENNReal.toReal_lt_toReal (hfin L le_rfl) ENNReal.ofReal_ne_top).2 hL).trans_eq
      (ENNReal.toReal_ofReal hT.le)
  linarith [ENNReal.toReal_nonneg (a := t 0)]

/-- Before the horizon `T`, the gaps of a nondecreasing sequence of times satisfy
`1 ≤ e^T ∏_{j < L} (e^{-L (t (j + 1) - t j)})^{1 / L}`. -/
private theorem one_le_ofReal_exp_mul_prod_rpow {t : ℕ → ℝ≥0∞} (ht : Monotone t) {T : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (htL : t L < ENNReal.ofReal T) :
    1 ≤ ENNReal.ofReal (Real.exp T) * ∏ j ∈ range L,
      ENNReal.ofReal (Real.exp (-(L * (t (j + 1) - t j).toReal))) ^ (1 / (L : ℝ)) := by
  have hroot : ∀ j ∈ range L,
      ENNReal.ofReal (Real.exp (-(L * (t (j + 1) - t j).toReal))) ^ (1 / (L : ℝ)) =
        ENNReal.ofReal (Real.exp (-(t (j + 1) - t j).toReal)) := fun j _ ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2
    field_simp
  rw [prod_congr rfl hroot, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add, sum_neg_distrib]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith [sum_toReal_sub_lt ht htL]))

/-- The exponential moment of a gap `t - s` that starts before the horizon `T`, through the
probabilities that it is shorter than `y`, for `y > 0`. -/
private theorem setLIntegral_exp_neg_mul_sub_le {s t : Ω → ℝ≥0∞} (hs : Measurable s)
    (ht : Measurable t) (T : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω in {ω | s ω < ENNReal.ofReal T ∧ t ω ≠ ∞},
        ENNReal.ofReal (Real.exp (-(c * (t ω - s ω).toReal))) ∂μ ≤
      ∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) *
        μ {ω | s ω < ENNReal.ofReal T ∧ t ω - s ω < ENNReal.ofReal y} := by
  have hA : MeasurableSet {ω | s ω < ENNReal.ofReal T ∧ t ω ≠ ∞} :=
    (measurableSet_lt hs measurable_const).inter (measurableSet_eq_fun ht measurable_const).compl
  rw [Measure.lintegral_exp_neg_mul_eq_setLIntegral_measure_lt (f := fun ω ↦ (t ω - s ω).toReal) _
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (ht.sub hs).ennreal_toReal.aemeasurable hc]
  refine setLIntegral_mono' measurableSet_Ioi fun y _ ↦ mul_le_mul_right ?_ _
  rw [Measure.restrict_apply' hA]
  refine measure_mono fun ω ⟨hω, hAω⟩ ↦ ⟨hAω.1, ?_⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.sub_ne_top hAω.2)).2 hω

/-- The exponential-moment part of the union bound: if the first `L ≥ 1` gaps after times before
the horizon `T` are short with probability at most `F`, then the `L`-th time comes before `T`
with probability at most `e^T ∫_0^∞ L e^{-L y} F(y) dy`. -/
private theorem measure_lt_le_exp_mul_lintegral {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ j, Measurable (τ j))
    (hmono : ∀ ω, Monotone fun j ↦ τ j ω) {T : ℝ} {L : ℕ} (hL : 1 ≤ L) {F : ℝ → ℝ≥0∞}
    (hF : ∀ j < L, ∀ y > 0,
      μ {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal y} ≤ F y) :
    μ {ω | τ L ω < ENNReal.ofReal T} ≤ ENNReal.ofReal (Real.exp T) *
      ∫⁻ y in Ioi 0, ENNReal.ofReal (L * Real.exp (-(L * y))) * F y := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  -- The weight `e^{-L (τⱼ₊₁ - τⱼ)}` of the `j`-th gap, on the event `A j` that `τⱼ` comes before
  -- the horizon and `τⱼ₊₁` is finite.
  set A : ℕ → Set Ω := fun j ↦ {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω ≠ ∞}
  set g : ℕ → Ω → ℝ≥0∞ := fun j ↦ (A j).indicator fun ω ↦
    ENNReal.ofReal (Real.exp (-(L * (τ (j + 1) ω - τ j ω).toReal))) with hg
  set I : ℝ≥0∞ := ∫⁻ y in Ioi 0, ENNReal.ofReal (L * Real.exp (-(L * y))) * F y
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦
    (measurableSet_lt (hτ j) measurable_const).inter
      (measurableSet_eq_fun (hτ (j + 1)) measurable_const).compl
  -- Before the horizon, the product of the `L`-th roots of the weights is at least `e^{-T}`.
  have hpt : ∀ ω, {ω | τ L ω < ENNReal.ofReal T}.indicator 1 ω ≤
      ENNReal.ofReal (Real.exp T) * ∏ j ∈ range L, g j ω ^ (1 / (L : ℝ)) := by
    intro ω
    by_cases hω : τ L ω < ENNReal.ofReal T
    swap
    · simp [hω]
    have hgj : ∀ j ∈ range L, g j ω =
        ENNReal.ofReal (Real.exp (-(L * (τ (j + 1) ω - τ j ω).toReal))) := fun j hj ↦
      indicator_of_mem (show ω ∈ A j from ⟨(hmono ω (mem_range.1 hj).le).trans_lt hω,
        ((hmono ω (mem_range.1 hj)).trans_lt hω).ne_top⟩) _
    rw [prod_congr rfl fun j hj ↦ by rw [hgj j hj]]
    simpa [hω] using one_le_ofReal_exp_mul_prod_rpow (hmono ω) hL hω
  calc μ {ω | τ L ω < ENNReal.ofReal T}
      = ∫⁻ ω, {ω | τ L ω < ENNReal.ofReal T}.indicator 1 ω ∂μ :=
        (lintegral_indicator_one (measurableSet_lt (hτ L) measurable_const)).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp T) * ∏ j ∈ range L, g j ω ^ (1 / (L : ℝ)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp T) * ∫⁻ ω, ∏ j ∈ range L, g j ω ^ (1 / (L : ℝ)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp T) * ∏ j ∈ range L, (∫⁻ ω, g j ω ∂μ) ^ (1 / (L : ℝ)) := by
        -- Hölder's inequality with `L` exponents `1 / L`.
        gcongr
        refine ENNReal.lintegral_prod_norm_pow_le _ (fun j _ ↦ ?_) ?_ fun _ _ ↦ by positivity
        · exact (((hτ (j + 1)).sub (hτ j)).ennreal_toReal.const_mul _).neg.exp.ennreal_ofReal
            |>.indicator (hAm j) |>.aemeasurable
        · rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
    _ ≤ ENNReal.ofReal (Real.exp T) * ∏ _j ∈ range L, I ^ (1 / (L : ℝ)) := by
        gcongr with j hj
        rw [hg, lintegral_indicator (hAm j)]
        refine (setLIntegral_exp_neg_mul_sub_le (hτ j) (hτ (j + 1)) T hL0).trans ?_
        exact setLIntegral_mono' measurableSet_Ioi fun y hy ↦
          mul_le_mul_right (hF j (mem_range.1 hj) y hy) _
    _ = ENNReal.ofReal (Real.exp T) * I := by
        rw [prod_const, card_range, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        field_simp
        rw [ENNReal.rpow_one]

/-- **The union bound for short gaps between successive random times** (Duquesne–Le Gall,
Lemma 2.3.3). Let `τ₀ ≤ τ₁ ≤ ⋯` be measurable random times with values in `[0, ∞]`, and let `F`
bound the probability that a gap after one of the first `L ≥ 1` times before the horizon `T` is
short:

`μ {τⱼ < T, τⱼ₊₁ - τⱼ < y} ≤ F y` for `j < L` and `y > 0`.

Then the probability that some gap after a time before the horizon is shorter than `x` is at most

`L F(x) + L e^T ∫_0^∞ e^{-L y} F(y) dy`.

The measure is arbitrary; a gap that starts before the horizon and never ends is not short. -/
theorem measure_exists_lt_and_sub_lt_le {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ j, Measurable (τ j))
    (hmono : ∀ ω, Monotone fun j ↦ τ j ω) {T : ℝ} {L : ℕ} (hL : 1 ≤ L) {F : ℝ → ℝ≥0∞}
    (hF : ∀ j < L, ∀ y > 0,
      μ {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal y} ≤ F y)
    (x : ℝ) :
    μ {ω | ∃ j, τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal x} ≤
      L * F x + L * ENNReal.ofReal (Real.exp T) *
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-(L * y))) * F y := by
  rcases le_or_gt x 0 with hx | hx
  · -- No gap is shorter than a nonpositive length.
    have hempty : {ω | ∃ j, τ j ω < ENNReal.ofReal T ∧
        τ (j + 1) ω - τ j ω < ENNReal.ofReal x} = ∅ := by
      ext ω
      simp [ENNReal.ofReal_of_nonpos hx]
    rw [hempty, measure_empty]
    exact zero_le
  set E : ℕ → Set Ω := fun j ↦
    {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal x}
  -- A short gap after the `L`-th time puts the `L`-th time before the horizon.
  have hsub : {ω | ∃ j, ω ∈ E j} ⊆ (⋃ j ∈ range L, E j) ∪ {ω | τ L ω < ENNReal.ofReal T} := by
    rintro ω ⟨j, hj⟩
    rcases lt_or_ge j L with hjL | hjL
    · exact Or.inl (mem_biUnion (mem_range.2 hjL) hj)
    · exact Or.inr ((hmono ω hjL).trans_lt hj.1)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hint : ∫⁻ y in Ioi 0, ENNReal.ofReal (L * Real.exp (-(L * y))) * F y =
      L * ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-(L * y))) * F y := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top L)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul hL0, ENNReal.ofReal_natCast, mul_assoc]
  calc μ {ω | ∃ j, ω ∈ E j}
      ≤ μ (⋃ j ∈ range L, E j) + μ {ω | τ L ω < ENNReal.ofReal T} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ j ∈ range L, μ (E j) + μ {ω | τ L ω < ENNReal.ofReal T} := by
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range L, F x + ENNReal.ofReal (Real.exp T) *
          ∫⁻ y in Ioi 0, ENNReal.ofReal (L * Real.exp (-(L * y))) * F y := by
        gcongr with j hj
        · exact hF j (mem_range.1 hj) x hx
        · exact measure_lt_le_exp_mul_lintegral hτ hmono hL hF
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, hint, ← mul_assoc,
          mul_comm (ENNReal.ofReal _) (L : ℝ≥0∞)]

/-- The exponential density `c e^{-c y}` on `(0, ∞)` integrates a function bounded by `a`, and by
`a + b` beyond `x₀`, to at most `a + e^{-c x₀} b`. -/
private theorem setLIntegral_mul_exp_neg_mul_le {c : ℝ} (hc : 0 < c) {x₀ : ℝ}
    {G : ℝ → ℝ≥0∞} {a b : ℝ≥0∞} (hG : ∀ y > 0, G y ≤ a + (Ioi x₀).indicator (fun _ ↦ b) y) :
    ∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) * G y ≤
      a + ENNReal.ofReal (Real.exp (-(c * x₀))) * b := by
  calc ∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) * G y
      ≤ ∫⁻ y in Ioi 0, (ENNReal.ofReal (c * Real.exp (-(c * y))) * a +
          (Ioi x₀).indicator (fun y ↦ ENNReal.ofReal (c * Real.exp (-(c * y))) * b) y) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
        rw [indicator_mul_right, ← mul_add]
        exact mul_le_mul_right (hG y hy) _
    _ = (∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y)))) * a +
          ∫⁻ y in Ioi x₀ ∩ Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) * b := by
        rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    _ ≤ (∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y)))) * a +
          (∫⁻ y in Ioi x₀, ENNReal.ofReal (c * Real.exp (-(c * y)))) * b := by
        gcongr _ + ?_
        exact (lintegral_mono_set inter_subset_left).trans_eq (lintegral_mul_const _ (by fun_prop))
    _ = a + ENNReal.ofReal (Real.exp (-(c * x₀))) * b := by
        rw [lintegral_Ioi_ofReal_mul_exp_neg_mul hc, lintegral_Ioi_ofReal_mul_exp_neg_mul hc,
          mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **The union bound for short gaps, with the exponential tail split off.** Under the hypotheses
of `TauCeti.measure_exists_lt_and_sub_lt_le`, for every real `x₀` the probability that some gap
after a time before the horizon `T` is shorter than `x` is at most

`L F(x) + e^T (F(x) + F(x₀) + e^{-L x₀} μ(Ω))`.

Gaps shorter than `x` or `x₀` are controlled by `F`, longer ones only by the total mass; no
monotonicity of `F` is needed. -/
theorem measure_exists_lt_and_sub_lt_le_add {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ j, Measurable (τ j))
    (hmono : ∀ ω, Monotone fun j ↦ τ j ω) {T : ℝ} {L : ℕ} (hL : 1 ≤ L) {F : ℝ → ℝ≥0∞}
    (hF : ∀ j < L, ∀ y > 0,
      μ {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal y} ≤ F y)
    (x₀ x : ℝ) :
    μ {ω | ∃ j, τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal x} ≤
      L * F x + ENNReal.ofReal (Real.exp T) *
        (F x + F x₀ + ENNReal.ofReal (Real.exp (-(L * x₀))) * μ univ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  -- The bound `F` at `x` below `x`, at `x₀` below `x₀`, and the total mass beyond.
  set G : ℝ → ℝ≥0∞ := fun y ↦ if y ≤ x then F x else if y ≤ x₀ then F x₀ else μ univ with hG
  have hEmono : ∀ j {y z : ℝ}, y ≤ z →
      {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal y} ⊆
        {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal z} :=
    fun j y z hyz ω hω ↦ ⟨hω.1, hω.2.trans_le (ENNReal.ofReal_le_ofReal hyz)⟩
  have hGF : ∀ j < L, ∀ y > 0,
      μ {ω | τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal y} ≤ G y := by
    intro j hj y hy
    simp only [hG]
    split_ifs with hyx hyx₀
    · exact (measure_mono (hEmono j hyx)).trans (hF j hj x (hy.trans_le hyx))
    · exact (measure_mono (hEmono j hyx₀)).trans (hF j hj x₀ (hy.trans_le hyx₀))
    · exact measure_mono (subset_univ _)
  -- The exponential density integrates `G` to at most `F x + F x₀ + e^{-L x₀} μ(Ω)`.
  have hint : L * ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-(L * y))) * G y ≤
      F x + F x₀ + ENNReal.ofReal (Real.exp (-(L * x₀))) * μ univ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top L)]
    refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_)
      (setLIntegral_mul_exp_neg_mul_le (G := G) hL0 fun y _ ↦ ?_)
    · rw [ENNReal.ofReal_mul hL0.le, ENNReal.ofReal_natCast, mul_assoc]
    · simp only [hG]
      split_ifs with hyx hyx₀
      · exact le_add_right le_self_add
      · exact le_add_right le_add_self
      · rw [indicator_of_mem (Set.mem_Ioi.2 (not_le.1 hyx₀))]
        exact le_add_self
  calc μ {ω | ∃ j, τ j ω < ENNReal.ofReal T ∧ τ (j + 1) ω - τ j ω < ENNReal.ofReal x}
      ≤ L * G x + L * ENNReal.ofReal (Real.exp T) *
          ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-(L * y))) * G y :=
        measure_exists_lt_and_sub_lt_le hτ hmono hL hGF x
    _ = L * F x + ENNReal.ofReal (Real.exp T) *
          (L * ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-(L * y))) * G y) := by
        have hGx : G x = F x := by simp [hG]
        rw [hGx, mul_comm (L : ℝ≥0∞) (ENNReal.ofReal _), mul_assoc]
    _ ≤ _ := by gcongr

/-- **Short gaps vanish in the limit.** Let `τⁱ` be nondecreasing sequences of measurable random
times under probability measures `μᵢ`, possibly on different sample spaces, and let `Fᵢ` bound the
probabilities of short gaps after times before the horizon `T`. If `limsupᵢ Fᵢ(x) → 0` as `x ↓ 0`,
then the probability that some gap after a time before the horizon is shorter than `x` also has
`limsup` tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_measure_exists_lt_and_sub_lt {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {τ : ∀ i, ℕ → Ω i → ℝ≥0∞}
    (hτ : ∀ i j, Measurable (τ i j)) (hmono : ∀ i ω, Monotone fun j ↦ τ i j ω) {T : ℝ}
    {F : ι → ℝ → ℝ≥0∞}
    (hF : ∀ i j, ∀ y > 0, μ i {ω | τ i j ω < ENNReal.ofReal T ∧
      τ i (j + 1) ω - τ i j ω < ENNReal.ofReal y} ≤ F i y)
    (hlim : Filter.Tendsto (fun x ↦ Filter.limsup (fun i ↦ F i x) l) (𝓝[>] 0) (𝓝 0)) :
    Filter.Tendsto (fun x ↦ Filter.limsup (fun i ↦ μ i {ω | ∃ j, τ i j ω < ENNReal.ofReal T ∧
      τ i (j + 1) ω - τ i j ω < ENNReal.ofReal x}) l) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp T)
  have hC0 : C ≠ ∞ := ENNReal.ofReal_ne_top
  -- With `L F(x) + C (F(x) + F(x₀) + e^{-L x₀})`, choose `x₀` first, then `L`, then `x`.
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + C * (δ + δ + δ) ≤ ε := by
    have hK : 1 + 3 * C ≠ ∞ := by finiteness
    refine ⟨ε / (1 + 3 * C), ENNReal.div_pos hε.ne' hK, ?_⟩
    calc ε / (1 + 3 * C) + C * (ε / (1 + 3 * C) + ε / (1 + 3 * C) + ε / (1 + 3 * C))
        = (1 + 3 * C) * (ε / (1 + 3 * C)) := by ring
      _ ≤ ε := ENNReal.mul_div_le
  obtain ⟨x₀, hFx₀, hx₀⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ0).and
    self_mem_nhdsWithin).exists
  obtain ⟨L, hL1, hLx₀⟩ : ∃ L : ℕ, 1 ≤ L ∧ ENNReal.ofReal (Real.exp (-(L * x₀))) ≤ δ := by
    have hexp : Filter.Tendsto (fun L : ℕ ↦ ENNReal.ofReal (Real.exp (-(L * x₀))))
        Filter.atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Set.mem_Ioi.1 hx₀))))
    exact ((Filter.eventually_ge_atTop 1).and (hexp.eventually (Iic_mem_nhds hδ0))).exists
  have hδL : 0 < δ / L := ENNReal.div_pos hδ0.ne' (ENNReal.natCast_ne_top L)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (δ / L) hδL] with x hFx
  calc Filter.limsup (fun i ↦ μ i {ω | ∃ j, τ i j ω < ENNReal.ofReal T ∧
        τ i (j + 1) ω - τ i j ω < ENNReal.ofReal x}) l
      ≤ Filter.limsup (fun i ↦ L * F i x + C * (F i x + F i x₀ +
          ENNReal.ofReal (Real.exp (-(L * x₀))))) l := by
        refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun i ↦ ?_)
        have h := measure_exists_lt_and_sub_lt_le_add (hτ i) (hmono i) hL1
          (fun j _ ↦ hF i j) x₀ x
        simpa only [measure_univ, mul_one] using h
    _ ≤ L * Filter.limsup (fun i ↦ F i x) l + C * (Filter.limsup (fun i ↦ F i x) l +
          Filter.limsup (fun i ↦ F i x₀) l + ENNReal.ofReal (Real.exp (-(L * x₀)))) := by
        refine (ENNReal.limsup_add_le _ _).trans ?_
        rw [ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top L),
          ENNReal.limsup_const_mul_of_ne_top hC0]
        gcongr
        refine (ENNReal.limsup_add_le _ _).trans (add_le_add (ENNReal.limsup_add_le _ _) ?_)
        exact Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun _ ↦ le_rfl)
    _ ≤ L * (δ / L) + C * (δ / L + δ + δ) := by
        gcongr
    _ ≤ δ + C * (δ + δ + δ) := by
        have hdiv : δ / L ≤ δ := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by
          exact_mod_cast hL1))
        gcongr
        exact ENNReal.mul_div_le
    _ ≤ ε := hδ

end TauCeti
