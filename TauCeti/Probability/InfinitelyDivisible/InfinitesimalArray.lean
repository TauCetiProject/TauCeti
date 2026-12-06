/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform

/-!
# Infinitesimal triangular arrays

A triangular array of real random variables `X n j`, `j < m n`, on probability spaces
`(Ω n, μ n)` is *infinitesimal* (a *null array*) if `max_j P(|X n j| > ε) → 0` for every `ε > 0`
(`TauCeti.IsInfinitesimalArray`). For measurable variables this holds iff the characteristic
functions `φ_{n j}` of the laws of `X n j` satisfy `max_j |1 - φ_{n j}(t)| → 0` for every `t`
(`TauCeti.isInfinitesimalArray_iff_charFun`, Kallenberg, Lemma 6.6).

One direction is the bound `|1 - φ(t)| ≤ |t| ε + 2 P(|X| > ε)`, the modulus of continuity of a
characteristic function at frequency `0`. For the other, the tail bound
`P(|X| > ε) ≤ (ε / 2) |∫_{-2/ε}^{2/ε} (1 - φ(t)) dt|` of `measureReal_abs_gt_le_integral_charFun`
is applied to every `X n j`, and the integrals of `max_j |1 - φ_{n j}|` tend to `0` by dominated
convergence. A row may be empty, and then both maxima are `0`.

The file also defines the truncation `x 1{|x| ≤ 1}` (`TauCeti.truncOne`) used with infinitesimal
arrays and Lévy–Khintchine triplets.

## Main definitions

* `TauCeti.IsInfinitesimalArray μ X`: the array `X` is infinitesimal.
* `TauCeti.truncOne x`: the truncation `x 1{|x| ≤ 1}`.

## Main results

* `TauCeti.tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure` and
  `TauCeti.tendsto_iSup_measure_of_tendsto_iSup_norm_one_sub_charFun`: the two directions of
  the criterion for arrays of probability laws on `ℝ` with rows of any index type, along any
  filter (countably generated for the second).
* `TauCeti.isInfinitesimalArray_iff_charFun`: the characteristic-function form of
  infinitesimality for arrays of almost everywhere measurable variables.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter IV, §1, (1.2),
  p. 63.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, null arrays and
  Lemma 6.6, p. 130.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti

/-! ### The truncation `x 1{|x| ≤ 1}` -/

/-- The truncation `x 1{|x| ≤ 1}`: `x` on `[-1, 1]` and `0` outside. -/
def truncOne (x : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator id x

/-- The defining formula of `truncOne`. -/
theorem truncOne_def (x : ℝ) : truncOne x = (Icc (-1 : ℝ) 1).indicator id x := (rfl)

/-- `truncOne x` is `x` if `|x| ≤ 1` and `0` otherwise. -/
theorem truncOne_eq_ite (x : ℝ) : truncOne x = if |x| ≤ 1 then x else 0 := by
  simp [truncOne_def, indicator_apply, abs_le]

/-- `truncOne x = x` for `|x| ≤ 1`. -/
theorem truncOne_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : truncOne x = x := by
  simp [truncOne_eq_ite, hx]

/-- `truncOne x = 0` for `1 < |x|`. -/
theorem truncOne_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : truncOne x = 0 := by
  simp [truncOne_eq_ite, hx.not_ge]

/-- The truncation is bounded by `1`: `|truncOne x| ≤ 1`. -/
theorem abs_truncOne_le_one (x : ℝ) : |truncOne x| ≤ 1 := by
  rw [truncOne_eq_ite]
  split_ifs with hx
  · exact hx
  · simp

/-- The truncation is measurable. -/
@[fun_prop]
theorem measurable_truncOne : Measurable truncOne :=
  measurable_id.indicator measurableSet_Icc

/-! ### Infinitesimal arrays -/

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}

/-- A triangular array `X n j`, `j < m n`, on `(Ω n, μ n)` is **infinitesimal** (a null array)
if `max_j μ n {|X n j| > ε} → 0` for every `ε > 0`. An empty row has maximum `0`. -/
def IsInfinitesimalArray (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (m n) → Ω n → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < |X n j ω|}) atTop (𝓝 0)

/-- The defining property of `IsInfinitesimalArray`. -/
theorem isInfinitesimalArray_iff {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Fin (m n) → Ω n → ℝ} :
    IsInfinitesimalArray μ X ↔
      ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < |X n j ω|}) atTop (𝓝 0) :=
  Iff.rfl

/-! ### The characteristic-function criterion for arrays of laws -/

section Laws

variable {α : Type*} {l : Filter α} {ι : α → Type*}
  {ν : ∀ a, ι a → Measure ℝ} [∀ a i, IsProbabilityMeasure (ν a i)]

/-- If the probability laws `ν a i` on `ℝ` satisfy `sup_i ν a i {|x| > ε} → 0` along a filter for
every `ε > 0`, then their characteristic functions satisfy `sup_i |1 - φ_{a i}(t)| → 0` for
every `t`. -/
theorem tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure
    (h : ∀ ε > 0, Tendsto (fun a ↦ ⨆ i, ν a i {x | ε < |x|}) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun a ↦ ⨆ i, ‖1 - charFun (ν a i) t‖) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun a ↦
    hb.trans_le (Real.iSup_nonneg fun i ↦ norm_nonneg _), fun δ hδ ↦ ?_⟩
  -- with `ε = δ / (2 (|t| + 1))`, eventually `ν a i {|x| > ε} < δ / 4` for every `i`
  set ε := δ / (2 * (|t| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεt : ε * |t| < δ / 2 := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  filter_upwards [(h ε hε0).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity :
    0 < δ / 4)))] with a ha
  refine lt_of_le_of_lt (Real.iSup_le (fun i ↦ ?_) (by positivity)) (by linarith :
    ε * |t| + 2 * (δ / 4) < δ)
  -- `|1 - φ(t)| ≤ ε |t| + 2 ν {|x| > ε}`, the modulus of continuity of `φ` at `0`
  have hb := (ν a i).norm_charFun_sub_charFun_le hε0.le 0 t
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, zero_sub, norm_neg,
    Real.norm_eq_abs, mul_one] at hb
  have hi : (ν a i).real {x | ε < |x|} ≤ δ / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((le_iSup (fun i ↦ ν a i {x | ε < |x|}) i).trans ha.le)
  linarith

/-- If the characteristic functions of the probability laws `ν a i` on `ℝ` satisfy
`sup_i |1 - φ_{a i}(t)| → 0` along a countably generated filter for every `t`, then
`sup_i ν a i {|x| > ε} → 0` for every `ε > 0`. -/
theorem tendsto_iSup_measure_of_tendsto_iSup_norm_one_sub_charFun [l.IsCountablyGenerated]
    (h : ∀ t, Tendsto (fun a ↦ ⨆ i, ‖1 - charFun (ν a i) t‖) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a ↦ ⨆ i, ν a i {x | ε < |x|}) l (𝓝 0) := by
  set g : α → ℝ → ℝ := fun a t ↦ ⨆ i, ‖1 - charFun (ν a i) t‖
  have hbdd a t : BddAbove (range fun i ↦ ‖1 - charFun (ν a i) t‖) :=
    ⟨2, forall_mem_range.2 fun i ↦ norm_one_sub_charFun_le_two⟩
  -- a pointwise supremum of continuous functions is lower semicontinuous, hence measurable
  have hgm a : Measurable (g a) := (lowerSemicontinuous_ciSup (hbdd a) fun i ↦
    (continuous_const.sub continuous_charFun).norm.lowerSemicontinuous).measurable
  have hg2 a t : ‖g a t‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg _)]
    exact Real.iSup_le (fun i ↦ norm_one_sub_charFun_le_two) (by norm_num)
  have hgi a : IntervalIntegrable (g a) volume (-(2 * ε⁻¹)) (2 * ε⁻¹) :=
    (intervalIntegrable_const (c := (2 : ℝ))).mono_fun (hgm a).aestronglyMeasurable
      (ae_of_all _ fun t ↦ (hg2 a t).trans (by norm_num))
  -- dominated convergence: `∫_{-2/ε}^{2/ε} max_i |1 - φ_{a i}| → 0`
  have hI : Tendsto (fun a ↦ ∫ t in (-(2 * ε⁻¹))..(2 * ε⁻¹), g a t) l (𝓝 0) := by
    simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2)
      (Eventually.of_forall fun a ↦ (hgm a).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ae_of_all _ fun t _ ↦ hg2 a t)
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ h t)
  have hab : -(2 * ε⁻¹) ≤ 2 * ε⁻¹ := by
    have : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
    linarith
  -- the tail bound `ν a i {|x| > ε} ≤ (ε / 2) ∫_{-2/ε}^{2/ε} max_i |1 - φ_{a i}|`
  have hbound a i : ν a i {x | ε < |x|} ≤
      ENNReal.ofReal (2⁻¹ * ε * ∫ t in (-(2 * ε⁻¹))..(2 * ε⁻¹), g a t) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_abs_gt_le_integral_charFun hε).trans ?_)
    rw [neg_mul]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab
        ((continuous_const.sub continuous_charFun).norm.intervalIntegrable _ _) (hgi a)
        fun t _ ↦ ?_)
    exact le_ciSup (hbdd a t) i
  have hlim : Tendsto (fun a ↦ ENNReal.ofReal (2⁻¹ * ε * ∫ t in (-(2 * ε⁻¹))..(2 * ε⁻¹), g a t))
      l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hI.const_mul (2⁻¹ * ε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun a ↦ iSup_le (hbound a)

end Laws

/-- **The characteristic-function form of infinitesimality** (Kallenberg, Lemma 6.6): an array of
almost everywhere measurable variables on probability spaces is infinitesimal iff
`max_j |1 - φ_{n j}(t)| → 0` for every `t`, where `φ_{n j}` is the characteristic function of the
law of `X n j`. -/
theorem isInfinitesimalArray_iff_charFun {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ} (hX : ∀ n j, AEMeasurable (X n j) (μ n)) :
    IsInfinitesimalArray μ X ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun ((μ n).map (X n j)) t‖) atTop (𝓝 0) := by
  -- `μ n {|X n j| > ε}` is the mass of `{|x| > ε}` under the law of `X n j`
  have hm ε n j : (μ n).map (X n j) {x | ε < |x|} = μ n {ω | ε < |X n j ω|} :=
    Measure.map_apply_of_aemeasurable (hX n j)
      (measurableSet_lt measurable_const continuous_abs.measurable)
  simp only [IsInfinitesimalArray, ← hm]
  exact ⟨tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure,
    fun h ε hε ↦ tendsto_iSup_measure_of_tendsto_iSup_norm_one_sub_charFun h hε⟩

end TauCeti
