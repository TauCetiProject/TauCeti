/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OuterMeasure.MinkowskiContent
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
import TauCeti.MeasureTheory.Function.Coarea.MinkowskiContent
import TauCeti.MeasureTheory.Function.LocalLipschitzConstant
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.LayerCake.PositivePart
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Median
import TauCeti.Probability.Moments.Variance.SecondMoment
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# The Cheeger constant of a measure and Cheeger's inequality

The *Cheeger constant* of a Borel measure `μ` on an extended pseudometric space is

`h(μ) = inf μ⁺(A) / min (μ(A), μ(Aᶜ))`,

the infimum over the measurable sets `A` with `μ(A)` and `μ(Aᶜ)` nonzero, where `μ⁺` is the lower
outer Minkowski content. It is an extended nonnegative real. It is large when `μ` cannot be cut
into two substantial parts along a small boundary, and it is `∞` when no measurable set splits `μ`,
as for a Dirac mass.

For a probability measure and a Lipschitz function `f`, **Cheeger's inequality** is

`h(μ)² Var_μ(f) ≤ 4 ∫ |Df|² dμ`,

with `|Df|` the local Lipschitz constant of `f`. Neither a density nor the absence of atoms is
assumed. Let `g` be the positive or the negative part of `f - m`, for a median `m` of `f`. The
square of `g` need not be Lipschitz and need not be integrable, so the proof applies the coarea
inequality to the square of the truncation `w = min (g, N)`, which is bounded and Lipschitz. The
strict superlevel sets of `w²` at nonnegative levels have mass at most one half, so that
`h(μ) ∫ w² dμ ≤ 2 ∫ w |Df| dμ`. By the Cauchy–Schwarz inequality, after division by the finite
number `∫ w² dμ`, this gives `h(μ)² ∫ w² dμ ≤ 4 ∫_{g > 0} |Df|² dμ`. Letting `N` tend to infinity
and adding the bounds for the two parts concludes.

## Main definitions

* `MeasureTheory.Measure.cheegerConstant μ`: the Cheeger constant `h(μ)`.

## Main results

* `MeasureTheory.Measure.le_cheegerConstant_iff_forall_le_div` and
  `MeasurableSet.cheegerConstant_le_div`: the lower bounds on `h(μ)`, and the upper bound given by
  one set `A`, for an arbitrary measure.
* `MeasurableSet.cheegerConstant_mul_min_le`: the isoperimetric inequality
  `h(μ) * min (μ A) (μ Aᶜ) ≤ μ⁺(A)`, for an arbitrary measure.
* `MeasureTheory.Measure.le_cheegerConstant_iff`: for a finite measure, `c ≤ h(μ)` if and only if
  `c * min (μ A) (μ Aᶜ) ≤ μ⁺(A)` for every measurable set `A`.
* `MeasureTheory.Measure.cheegerConstant_eq_iInf_liminf_sub`: the formula
  `h(μ) = inf μ⁺(A) / min (μ(A), 1 - μ(A))` over `0 < μ(A) < 1`, for a probability measure or the
  zero measure.
* `LipschitzWith.cheegerConstant_mul_lintegral_ofReal_le`: the `L¹` form of Cheeger's inequality,
  for a function that is positive on at most half of the mass.
* `LipschitzWith.cheegerConstant_sq_mul_lintegral_eNorm_sub_sq_le`: Cheeger's inequality around a
  median, for a finite measure.
* `LipschitzWith.cheegerConstant_sq_mul_evariance_le`: Cheeger's inequality.

## References

* J. Cheeger, *A lower bound for the smallest eigenvalue of the Laplacian*, Problems in Analysis,
  Princeton Univ. Press (1970), 195--199.
* V. G. Maz'ya, *Sobolev spaces*, Springer (1985).
* S. G. Bobkov, C. Houdré, *Some connections between isoperimetric and Sobolev-type inequalities*,
  Mem. Amer. Math. Soc. 129 (1997), no. 616.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

namespace MeasureTheory.Measure

/-- The *Cheeger constant* `h(μ) = inf μ⁺(A) / min (μ(A), μ(Aᶜ))` of a measure `μ`, where `A` ranges
over the measurable sets such that `μ(A)` and `μ(Aᶜ)` are nonzero and `μ⁺` is the lower outer
Minkowski content. -/
def cheegerConstant (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (s : Set X) (_ : MeasurableSet s) (_ : μ s ≠ 0) (_ : μ sᶜ ≠ 0),
    lowerOuterMinkowskiContent μ s / min (μ s) (μ sᶜ)

/-- The defining formula of the Cheeger constant. -/
theorem cheegerConstant_def (μ : Measure X) :
    cheegerConstant μ = ⨅ (s : Set X) (_ : MeasurableSet s) (_ : μ s ≠ 0) (_ : μ sᶜ ≠ 0),
      lowerOuterMinkowskiContent μ s / min (μ s) (μ sᶜ) :=
  (rfl)

variable {μ : Measure X}

/-- `c ≤ h(μ)` if and only if `c ≤ μ⁺(A) / min (μ(A), μ(Aᶜ))` for every measurable set `A` such that
`μ(A)` and `μ(Aᶜ)` are nonzero. -/
theorem le_cheegerConstant_iff_forall_le_div {c : ℝ≥0∞} :
    c ≤ cheegerConstant μ ↔ ∀ s, MeasurableSet s → μ s ≠ 0 → μ sᶜ ≠ 0 →
      c ≤ lowerOuterMinkowskiContent μ s / min (μ s) (μ sᶜ) := by
  simp only [cheegerConstant_def, le_iInf_iff]

/-- A measurable set `A` such that `μ(A)` and `μ(Aᶜ)` are nonzero gives the upper bound
`h(μ) ≤ μ⁺(A) / min (μ(A), μ(Aᶜ))`. -/
theorem _root_.MeasurableSet.cheegerConstant_le_div {s : Set X} (hs : MeasurableSet s)
    (h0 : μ s ≠ 0) (h1 : μ sᶜ ≠ 0) :
    cheegerConstant μ ≤ lowerOuterMinkowskiContent μ s / min (μ s) (μ sᶜ) :=
  le_cheegerConstant_iff_forall_le_div.1 le_rfl s hs h0 h1

/-- The isoperimetric inequality `h(μ) min (μ(A), μ(Aᶜ)) ≤ μ⁺(A)` for a measurable set `A`. -/
theorem _root_.MeasurableSet.cheegerConstant_mul_min_le {s : Set X} (hs : MeasurableSet s) :
    cheegerConstant μ * min (μ s) (μ sᶜ) ≤ lowerOuterMinkowskiContent μ s := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ sᶜ) 0 with h1 | h1
  · simp [h1]
  exact ENNReal.mul_le_of_le_div (hs.cheegerConstant_le_div h0 h1)

/-- For a finite measure, `c ≤ h(μ)` if and only if `μ` satisfies the isoperimetric inequality
`c * min (μ(A), μ(Aᶜ)) ≤ μ⁺(A)` for every measurable set `A`. -/
theorem le_cheegerConstant_iff [IsFiniteMeasure μ] {c : ℝ≥0∞} :
    c ≤ cheegerConstant μ ↔
      ∀ s, MeasurableSet s → c * min (μ s) (μ sᶜ) ≤ lowerOuterMinkowskiContent μ s := by
  rw [le_cheegerConstant_iff_forall_le_div]
  refine forall₂_congr fun s _ ↦ ?_
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ sᶜ) 0 with h1 | h1
  · simp [h1]
  have hmin : min (μ s) (μ sᶜ) ≠ 0 := by simp [h0, h1]
  have htop : min (μ s) (μ sᶜ) ≠ ∞ := ((min_le_left _ _).trans_lt (measure_lt_top μ s)).ne
  simp only [ne_eq, h0, h1, not_false_eq_true, forall_const,
    ENNReal.le_div_iff_mul_le (.inl hmin) (.inl htop)]

/-- The zero measure has infinite Cheeger constant, since no set has nonzero mass. -/
@[simp]
theorem cheegerConstant_zero : cheegerConstant (0 : Measure X) = ∞ := by
  simp [cheegerConstant_def]

/-- For a probability measure, the Cheeger constant is the infimum of
`μ⁺(A) / min (μ(A), 1 - μ(A))` over the measurable sets `A` with `0 < μ(A) < 1`, where
`μ⁺(A) = liminf_{r → 0⁺} (μ(A_r) - μ(A)) / r` and `A_r` is the open `r`-neighborhood of `A`. For
the zero measure there is no such set and both sides are `∞`. -/
theorem cheegerConstant_eq_iInf_liminf_sub [IsZeroOrProbabilityMeasure μ] :
    cheegerConstant μ = ⨅ (s : Set X) (_ : MeasurableSet s) (_ : 0 < μ s) (_ : μ s < 1),
      liminf (fun r : ℝ ↦ (μ (thickening r s) - μ s) / ENNReal.ofReal r) (𝓝[>] 0) /
        min (μ s) (1 - μ s) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  rw [cheegerConstant_def]
  refine iInf_congr fun s ↦ iInf_congr fun hs ↦ ?_
  rw [hs.nullMeasurableSet.lowerOuterMinkowskiContent_eq_liminf_sub (measure_ne_top μ s),
    prob_compl_eq_one_sub hs]
  simp only [pos_iff_ne_zero, ne_eq, tsub_eq_zero_iff_le, not_le]

/-- A Dirac mass has infinite Cheeger constant, since no measurable set splits it. -/
@[simp]
theorem cheegerConstant_dirac (x : X) : cheegerConstant (dirac x) = ∞ := by
  refine top_unique (le_cheegerConstant_iff.2 fun s hs ↦ ?_)
  by_cases hx : x ∈ s <;> simp [dirac_apply' _ hs, dirac_apply' _ hs.compl, hx]

end MeasureTheory.Measure

open MeasureTheory.Measure

variable [OpensMeasurableSpace X] {μ : Measure X}

namespace LipschitzWith

variable {K : ℝ≥0} {f : X → ℝ}

/-- **Cheeger's inequality in `L¹` form.** If the set where a Lipschitz function `f` is positive has
at most the mass of its complement, then `h(μ) ∫ f⁺ dμ ≤ ∫ |Df| dμ`. -/
theorem cheegerConstant_mul_lintegral_ofReal_le [IsFiniteMeasure μ] (hf : LipschitzWith K f)
    (hpos : μ {x | 0 < f x} ≤ μ {x | 0 < f x}ᶜ) :
    cheegerConstant μ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, localLipschitzConstant f x ∂μ := by
  have hmeas : Measurable fun t : ℝ ↦ μ {x | t < f x} :=
    Antitone.measurable fun s t hst ↦ measure_mono fun x (hx : t < f x) ↦ hst.trans_lt hx
  have hfm : Measurable f := hf.continuous.measurable
  have hlayer : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} := by
    have h := (μ.map f).lintegral_Ioi_measure_Ioi 0
    simp only [sub_zero, Measure.map_apply hfm measurableSet_Ioi] at h
    rw [lintegral_map ENNReal.measurable_ofReal hfm] at h
    exact h.symm
  calc cheegerConstant μ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      = ∫⁻ t in Ioi (0 : ℝ), cheegerConstant μ * μ {x | t < f x} := by
        rw [lintegral_const_mul _ hmeas, hlayer]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), lowerOuterMinkowskiContent μ {x | t < f x} := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hsub : {x | t < f x} ⊆ {x | 0 < f x} := fun x hx ↦ ht.trans hx
        have hle : μ {x | t < f x} ≤ μ {x | t < f x}ᶜ :=
          (measure_mono hsub).trans (hpos.trans (measure_mono (compl_subset_compl.2 hsub)))
        have h := (isOpen_lt continuous_const hf.continuous :
          IsOpen {x | t < f x}).measurableSet.cheegerConstant_mul_min_le (μ := μ)
        rwa [min_eq_left hle] at h
    _ ≤ ∫⁻ t : ℝ, lowerOuterMinkowskiContent μ {x | t < f x} := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, localLipschitzConstant f x ∂μ := hf.lintegral_lowerOuterMinkowskiContent_le

/-- The bounded case of `LipschitzWith.cheegerConstant_sq_mul_lintegral_ofReal_sq_le`: the
conclusion for the truncation of `f` to `[0, N]`. -/
private theorem cheegerConstant_sq_mul_lintegral_truncation_sq_le [IsFiniteMeasure μ]
    (hf : LipschitzWith K f) (hpos : μ {x | 0 < f x} ≤ μ {x | 0 < f x}ᶜ) {N : ℝ≥0} (hN : 0 < N) :
    cheegerConstant μ ^ 2 * ∫⁻ x, ENNReal.ofReal (min (max (f x) 0) N) ^ 2 ∂μ ≤
      4 * ∫⁻ x in {x | 0 < f x}, localLipschitzConstant f x ^ 2 ∂μ := by
  set w : X → ℝ := fun x ↦ min (max (f x) 0) N with hw
  have hw0 (x : X) : 0 ≤ w x := by positivity
  have hwc : Continuous w := (hf.continuous.max continuous_const).min continuous_const
  have hposw : {x | 0 < w x * w x} = {x | 0 < f x} := by
    ext x
    have hN' : (0 : ℝ) < N := NNReal.coe_pos.2 hN
    rw [mem_ofPred_eq, mul_self_pos, ← (hw0 x).lt_iff_ne']
    simp [hw, hN']
  have hS : MeasurableSet {x | 0 < f x} :=
    (isOpen_lt continuous_const hf.continuous).measurableSet
  have hDm := hf.continuous.measurable_localLipschitzConstant
  set a := ∫⁻ x, ENNReal.ofReal (w x) ^ 2 ∂μ with ha
  have hatop : a ≠ ∞ := by
    refine ((lintegral_mono fun x ↦ ?_ : a ≤ ∫⁻ _, (N : ℝ≥0∞) ^ 2 ∂μ).trans_lt ?_).ne
    · gcongr
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_coe_nnreal)
    · simpa using ENNReal.mul_lt_top (by finiteness) (measure_lt_top μ univ)
  have h1 : cheegerConstant μ * a ≤
      ∫⁻ x, 2 * ENNReal.ofReal (w x) * localLipschitzConstant f x ∂μ := by
    have h := cheegerConstant_mul_lintegral_ofReal_le (μ := μ) (f := fun x ↦ w x * w x)
      ((lipschitzWith_min_max_zero_mul_self N).comp hf) (by rw [hposw]; exact hpos)
    refine (le_of_eq ?_).trans (h.trans
      (lintegral_mono fun x ↦ localLipschitzConstant_min_max_zero_mul_self_le
        ((hf.localLipschitzConstant_le x).trans_lt ENNReal.coe_lt_top).ne N))
    simp only [ha, ENNReal.ofReal_mul (hw0 _), sq]
  have h2 : (∫⁻ x, 2 * ENNReal.ofReal (w x) * localLipschitzConstant f x ∂μ) ^ 2 ≤
      a * (4 * ∫⁻ x in {x | 0 < f x}, localLipschitzConstant f x ^ 2 ∂μ) := by
    rw [← lintegral_const_mul _ (hDm.pow_const 2), ← lintegral_indicator hS]
    refine sq_lintegral_le (hwc.measurable.ennreal_ofReal.pow_const 2).aemeasurable
      (((hDm.pow_const 2).const_mul 4).indicator hS).aemeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < f x
    · rw [indicator_of_mem (s := {x | 0 < f x}) hx]
      exact le_of_eq (by ring)
    · simp [hw, not_lt.1 hx]
  rcases eq_or_ne a 0 with h0 | h0
  · simp [h0]
  refine (ENNReal.mul_le_mul_iff_right h0 hatop).1 ?_
  calc a * (cheegerConstant μ ^ 2 * a) = (cheegerConstant μ * a) ^ 2 := by ring
    _ ≤ _ := (pow_le_pow_left h1 2).trans h2

/-- **Cheeger's inequality on half of the mass.** If the set where a Lipschitz function `f` is
positive has at most the mass of its complement, then
`h(μ)² ∫ (f⁺)² dμ ≤ 4 ∫_{f > 0} |Df|² dμ`. -/
theorem cheegerConstant_sq_mul_lintegral_ofReal_sq_le [IsFiniteMeasure μ]
    (hf : LipschitzWith K f) (hpos : μ {x | 0 < f x} ≤ μ {x | 0 < f x}ᶜ) :
    cheegerConstant μ ^ 2 * ∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂μ ≤
      4 * ∫⁻ x in {x | 0 < f x}, localLipschitzConstant f x ^ 2 ∂μ := by
  have hg : Measurable fun x ↦ ENNReal.ofReal (f x) := hf.continuous.measurable.ennreal_ofReal
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂μ ≤
      ⨆ n : ℕ, ∫⁻ x, min (ENNReal.ofReal (f x)) (n : ℝ≥0) ^ 2 ∂μ := by
    have h := μ.tendsto_lintegral_mul_min_rpow hg le_rfl two_pos
    simp only [ENNReal.rpow_zero, one_mul, zero_add, ENNReal.rpow_two] at h
    exact le_of_tendsto' h (le_iSup fun n : ℕ ↦
      ∫⁻ x, min (ENNReal.ofReal (f x)) (n : ℝ≥0) ^ 2 ∂μ)
  refine (mul_le_mul_right hle _).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simpa [ENNReal.ofReal_min] using
    hf.cheegerConstant_sq_mul_lintegral_truncation_sq_le hpos (N := n) (by exact_mod_cast hn)

/-- **Cheeger's inequality around a median.** If `f` is Lipschitz and each of the sets `{f > m}` and
`{f < m}` has at most the mass of its complement, then
`h(μ)² ∫ (f - m)² dμ ≤ 4 ∫ |Df|² dμ`. -/
theorem cheegerConstant_sq_mul_lintegral_eNorm_sub_sq_le [IsFiniteMeasure μ]
    (hf : LipschitzWith K f) {m : ℝ} (hgt : μ {x | m < f x} ≤ μ {x | m < f x}ᶜ)
    (hlt : μ {x | f x < m} ≤ μ {x | f x < m}ᶜ) :
    cheegerConstant μ ^ 2 * ∫⁻ x, ‖f x - m‖ₑ ^ 2 ∂μ ≤
      4 * ∫⁻ x, localLipschitzConstant f x ^ 2 ∂μ := by
  have hD1 (x : X) : localLipschitzConstant (fun x ↦ f x - m) x ≤ localLipschitzConstant f x := by
    simpa [Function.comp_def] using
      (LipschitzWith.id.sub (.const m)).localLipschitzConstant_comp_le f x
  have hD2 (x : X) : localLipschitzConstant (fun x ↦ m - f x) x ≤ localLipschitzConstant f x := by
    simpa [Function.comp_def] using
      ((LipschitzWith.const m).sub .id).localLipschitzConstant_comp_le f x
  have h1 := (hf.sub (.const m)).cheegerConstant_sq_mul_lintegral_ofReal_sq_le (μ := μ)
    (by simpa only [sub_pos] using hgt)
  have h2 := ((LipschitzWith.const m).sub hf).cheegerConstant_sq_mul_lintegral_ofReal_sq_le (μ := μ)
    (by simpa only [sub_pos] using hlt)
  simp only [sub_pos] at h1 h2
  have hsplit (x : X) :
      ‖f x - m‖ₑ ^ 2 = ENNReal.ofReal (f x - m) ^ 2 + ENNReal.ofReal (m - f x) ^ 2 := by
    rcases le_total (f x) m with h | h
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), ← Real.eNorm_of_nonneg (sub_nonneg.2 h),
        ← eNorm_neg, neg_sub]
      simp
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), ← Real.eNorm_of_nonneg (sub_nonneg.2 h)]
      simp
  calc cheegerConstant μ ^ 2 * ∫⁻ x, ‖f x - m‖ₑ ^ 2 ∂μ
      = cheegerConstant μ ^ 2 * ∫⁻ x, ENNReal.ofReal (f x - m) ^ 2 ∂μ +
          cheegerConstant μ ^ 2 * ∫⁻ x, ENNReal.ofReal (m - f x) ^ 2 ∂μ := by
        simp_rw [hsplit]
        rw [lintegral_add_left ((hf.continuous.measurable.sub_const m).ennreal_ofReal.pow_const 2),
          mul_add]
    _ ≤ 4 * ∫⁻ x in {x | m < f x}, localLipschitzConstant f x ^ 2 ∂μ +
          4 * ∫⁻ x in {x | f x < m}, localLipschitzConstant f x ^ 2 ∂μ := by
        refine add_le_add (h1.trans ?_) (h2.trans ?_)
        · gcongr with x
          exact hD1 x
        · gcongr with x
          exact hD2 x
    _ = 4 * ∫⁻ x in {x | m < f x} ∪ {x | f x < m}, localLipschitzConstant f x ^ 2 ∂μ := by
        rw [lintegral_union (isOpen_lt hf.continuous continuous_const).measurableSet
          (disjoint_left.2 fun x (h : m < f x) ↦ not_lt_of_gt h), mul_add]
    _ ≤ 4 * ∫⁻ x, localLipschitzConstant f x ^ 2 ∂μ := by
        gcongr
        exact Measure.restrict_le_self

/-- **Cheeger's inequality.** For a probability measure `μ` and a Lipschitz function `f`,
`h(μ)² Var_μ(f) ≤ 4 ∫ |Df|² dμ`, where `h(μ)` is the Cheeger constant and `|Df|` the local Lipschitz
constant. The function need not be square-integrable, and `μ` may also be the zero measure. -/
theorem cheegerConstant_sq_mul_evariance_le [IsZeroOrProbabilityMeasure μ]
    (hf : LipschitzWith K f) :
    cheegerConstant μ ^ 2 * evariance f μ ≤ 4 * ∫⁻ x, localLipschitzConstant f x ^ 2 ∂μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have hfm : Measurable f := hf.continuous.measurable
  obtain ⟨m, hgt, hlt⟩ := μ.exists_measureReal_lt_le_half hfm.aemeasurable
  have hhalf {s : Set X} (hs : MeasurableSet s) (h : μ.real s ≤ 2⁻¹) : μ s ≤ μ sᶜ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def, probReal_compl_eq_one_sub hs]
    linarith
  calc cheegerConstant μ ^ 2 * evariance f μ
      ≤ cheegerConstant μ ^ 2 * ∫⁻ x, ‖f x - m‖ₑ ^ 2 ∂μ := by
        gcongr
        exact hfm.aestronglyMeasurable.evariance_le_lintegral_eNorm_sub_sq m
    _ ≤ 4 * ∫⁻ x, localLipschitzConstant f x ^ 2 ∂μ :=
        hf.cheegerConstant_sq_mul_lintegral_eNorm_sub_sq_le
          (hhalf (measurableSet_lt measurable_const hfm) hgt)
          (hhalf (measurableSet_lt hfm measurable_const) hlt)

end LipschitzWith
