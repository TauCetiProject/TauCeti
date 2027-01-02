/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OuterMeasure.MinkowskiContent
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Function.Coarea.MinkowskiContent
import TauCeti.MeasureTheory.Function.LocalLipschitzConstant
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Median
import TauCeti.Probability.Moments.Variance.SecondMoment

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
assumed. The proof applies the coarea inequality to the squares of the positive and the negative
part of `f - m`, for a median `m` of `f`: all their superlevel sets have mass at most one half, so
that `h(μ) ∫ (f - m)² dμ ≤ 2 ∫ |f - m| |Df| dμ`, and the Cauchy–Schwarz inequality concludes.

## Main definitions

* `MeasureTheory.Measure.cheegerConstant μ`: the Cheeger constant `h(μ)`.

## Main results

* `MeasureTheory.Measure.le_cheegerConstant_iff`: for a finite measure, `c ≤ h(μ)` if and only if
  `c * min (μ A) (μ Aᶜ) ≤ μ⁺(A)` for every measurable set `A`.
* `MeasureTheory.Measure.cheegerConstant_eq_iInf_liminf_sub`: the formula
  `h(μ) = inf μ⁺(A) / min (μ(A), 1 - μ(A))` over `0 < μ(A) < 1`, for a probability measure.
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

/-- For a finite measure, `c ≤ h(μ)` if and only if `μ` satisfies the isoperimetric inequality
`c * min (μ(A), μ(Aᶜ)) ≤ μ⁺(A)` for every measurable set `A`. -/
theorem le_cheegerConstant_iff [IsFiniteMeasure μ] {c : ℝ≥0∞} :
    c ≤ cheegerConstant μ ↔
      ∀ s, MeasurableSet s → c * min (μ s) (μ sᶜ) ≤ lowerOuterMinkowskiContent μ s := by
  simp only [cheegerConstant_def, le_iInf_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ sᶜ) 0 with h1 | h1
  · simp [h1]
  have hmin : min (μ s) (μ sᶜ) ≠ 0 := by simp [h0, h1]
  have htop : min (μ s) (μ sᶜ) ≠ ∞ := ((min_le_left _ _).trans_lt (measure_lt_top μ s)).ne
  simp only [ne_eq, h0, h1, not_false_eq_true, forall_const,
    ENNReal.le_div_iff_mul_le (.inl hmin) (.inl htop)]

/-- The isoperimetric inequality `h(μ) min (μ(A), μ(Aᶜ)) ≤ μ⁺(A)` of a finite measure. -/
theorem cheegerConstant_mul_min_le [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    cheegerConstant μ * min (μ s) (μ sᶜ) ≤ lowerOuterMinkowskiContent μ s :=
  le_cheegerConstant_iff.1 le_rfl s hs

/-- For a probability measure, the Cheeger constant is the infimum of
`μ⁺(A) / min (μ(A), 1 - μ(A))` over the measurable sets `A` with `0 < μ(A) < 1`, where
`μ⁺(A) = liminf_{r → 0⁺} (μ(A_r) - μ(A)) / r` and `A_r` is the open `r`-neighborhood of `A`. -/
theorem cheegerConstant_eq_iInf_liminf_sub [IsProbabilityMeasure μ] :
    cheegerConstant μ = ⨅ (s : Set X) (_ : MeasurableSet s) (_ : 0 < μ s) (_ : μ s < 1),
      liminf (fun r : ℝ ↦ (μ (thickening r s) - μ s) / ENNReal.ofReal r) (𝓝[>] 0) /
        min (μ s) (1 - μ s) := by
  rw [cheegerConstant_def]
  refine iInf_congr fun s ↦ iInf_congr fun hs ↦ ?_
  rw [lowerOuterMinkowskiContent_eq_liminf_sub hs.nullMeasurableSet (measure_ne_top μ s),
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
  calc cheegerConstant μ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      = cheegerConstant μ * ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ := by simp
    _ = ∫⁻ t in Ioi (0 : ℝ), cheegerConstant μ * μ {x | t < f x} := by
        rw [lintegral_const_mul _ hmeas, lintegral_eq_lintegral_meas_lt μ
          (f := fun x ↦ max (f x) 0) (.of_forall fun x ↦ le_max_right _ _)
          (hf.continuous.max continuous_const).measurable.aemeasurable]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp [lt_max_iff, ht.not_gt]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), lowerOuterMinkowskiContent μ {x | t < f x} := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hsub : {x | t < f x} ⊆ {x | 0 < f x} := fun x hx ↦ ht.trans hx
        have hle : μ {x | t < f x} ≤ μ {x | t < f x}ᶜ :=
          (measure_mono hsub).trans (hpos.trans (measure_mono (compl_subset_compl.2 hsub)))
        have h := cheegerConstant_mul_min_le (μ := μ)
          (isOpen_lt continuous_const hf.continuous : IsOpen {x | t < f x}).measurableSet
        rwa [min_eq_left hle] at h
    _ ≤ ∫⁻ t : ℝ, lowerOuterMinkowskiContent μ {x | t < f x} := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, localLipschitzConstant f x ∂μ := hf.lintegral_lowerOuterMinkowskiContent_le

/-- The square of the truncation of a real number to `[0, N]` is a Lipschitz function. -/
private theorem lipschitzWith_truncation_sq (N : ℝ≥0) :
    LipschitzWith (2 * N) fun s : ℝ ↦ min (max s 0) N * min (max s 0) N := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have h0 (s : ℝ) : 0 ≤ min (max s 0) (N : ℝ) := by positivity
  have hN (s : ℝ) : min (max s 0) (N : ℝ) ≤ N := min_le_right _ _
  have h1 := ((LipschitzWith.id.max_const (0 : ℝ)).min_const (N : ℝ)).dist_le_mul s t
  simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq] at h1 ⊢
  rw [mul_self_sub_mul_self, abs_mul, abs_of_nonneg (add_nonneg (h0 s) (h0 t))]
  push_cast
  exact mul_le_mul (by linarith [hN s, hN t]) h1 (abs_nonneg _) (by positivity)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The chain rule for the square of the truncation of `f` to `[0, N]`. -/
private theorem localLipschitzConstant_truncation_sq_le (hf : LipschitzWith K f) (N : ℝ≥0) (x : X) :
    localLipschitzConstant (fun x ↦ min (max (f x) 0) N * min (max (f x) 0) N) x ≤
      2 * ENNReal.ofReal (min (max (f x) 0) N) * localLipschitzConstant f x := by
  have hT : LipschitzWith 1 fun s : ℝ ↦ min (max s 0) (N : ℝ) :=
    (LipschitzWith.id.max_const 0).min_const _
  set w : X → ℝ := fun x ↦ min (max (f x) 0) N
  have hw0 : 0 ≤ w x := by positivity
  have hwL : LipschitzWith (1 * K) w := hT.comp hf
  have hD : localLipschitzConstant w x ≤ localLipschitzConstant f x := by
    have h := hT.localLipschitzConstant_comp_le f x
    rwa [ENNReal.coe_one, one_mul] at h
  refine (localLipschitzConstant_mul_le hwL.continuous.continuousAt
    ((hwL.localLipschitzConstant_le x).trans_lt ENNReal.coe_lt_top).ne).trans ?_
  rw [Real.eNorm_of_nonneg hw0, mul_comm (localLipschitzConstant w x), ← two_mul, mul_assoc]
  gcongr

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
    have hN' : (0 : ℝ) < N := hN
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
      ((lipschitzWith_truncation_sq N).comp hf) (by rw [hposw]; exact hpos)
    refine (le_of_eq ?_).trans (h.trans
      (lintegral_mono (hf.localLipschitzConstant_truncation_sq_le N)))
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
  set w : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (min (max (f x) 0) ((n : ℝ≥0) + 1 : ℝ≥0)) ^ 2
  have hmono : Monotone w := fun m n hmn x ↦ by
    simp only [w]
    gcongr
  have hlim (x : X) : ENNReal.ofReal (f x) ^ 2 = ⨆ n, w n x := by
    refine (iSup_eq_of_tendsto (fun m n hmn ↦ hmono hmn x)
      (tendsto_const_nhds.congr' ?_)).symm
    obtain ⟨n, hn⟩ := exists_nat_ge (max (f x) 0)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hmn : max (f x) 0 ≤ ((m : ℝ≥0) + 1 : ℝ≥0) := by
      push_cast
      have : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    simp only [w]
    rw [min_eq_left hmn, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  simp_rw [hlim]
  rw [lintegral_iSup (fun n ↦ ((((hf.continuous.max continuous_const).min
    continuous_const).measurable).ennreal_ofReal.pow_const 2)) hmono, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ hf.cheegerConstant_sq_mul_lintegral_truncation_sq_le hpos (by positivity)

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
constant. The function need not be square-integrable. -/
theorem cheegerConstant_sq_mul_evariance_le [IsProbabilityMeasure μ] (hf : LipschitzWith K f) :
    cheegerConstant μ ^ 2 * evariance f μ ≤ 4 * ∫⁻ x, localLipschitzConstant f x ^ 2 ∂μ := by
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
