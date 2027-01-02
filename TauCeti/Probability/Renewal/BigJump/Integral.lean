/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Smoothing the big-jump integral in the strong renewal theorem

For a gap law with tail `T`, a jump of size `p` leaves distance `y = x - p` to the target.
The big-jump criterion weights the gap law by `1 / (y T(y)²)` for `1 ≤ y ≤ δx`.
Its smoothed version uses only masses of windows `(x - z, x]`, which are often easier to
estimate directly.

* `MeasureTheory.Measure.bigJumpIntegral_le_four_mul_smoothedBigJumpIntegral` bounds the
  original integral by the smoothed one at twice the cutoff.
* `MeasureTheory.Measure.isAsymptoticallyNegligible_bigJumpIntegral_of_smoothed` transfers
  negligibility to the original integral.
* `MeasureTheory.Measure.isAsymptoticallyNegligible_bigJumpIntegral_iff_smoothed` gives
  equivalence for regularly varying tails of index `-α` with `α < 1/2`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*,
  Electron. J. Probab. 24 (2019), paper 72, Definition 1.3, Proposition 1.11 and §9.3.
-/

public noncomputable section

open Filter Set TauCeti
open scoped NNReal Topology

namespace MeasureTheory.Measure

/-- Negligibility at scale `1 / (x T(x)^k)` for a nonnegative quantity `J δ x`. The threshold
in `x` may depend on the cutoff `δ`. Here `T` is the tail of the gap law `F`. -/
def IsAsymptoticallyNegligible (F : Measure ℝ≥0) (k : ℕ) (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ᶠ x in atTop,
    x * tailFn F x ^ k * J δ x ≤ ε

/-- The big-jump integral of Caravenna and Doney, with both endpoints included. -/
def bigJumpIntegral (F : Measure ℝ≥0) (δ x : ℝ) : ℝ :=
  ∫ p in {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x}, (tailFn F (x - p))⁻¹ ^ 2 / (x - p) ∂F

/-- The smoothed big-jump integral, weighted by the mass of a window ending at `x`. -/
def smoothedBigJumpIntegral (F : Measure ℝ≥0) (δ x : ℝ) : ℝ :=
  ∫ z in Icc 1 (δ * x), F.real {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} *
    ((tailFn F z)⁻¹ ^ 2 / z ^ 2)

variable {F : Measure ℝ≥0} {k : ℕ} {J : ℝ → ℝ → ℝ}

/-- The cutoff and threshold quantifiers in the definition of negligibility. -/
theorem isAsymptoticallyNegligible_def :
    F.IsAsymptoticallyNegligible k J ↔
      ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ᶠ x in atTop,
        x * tailFn F x ^ k * J δ x ≤ ε :=
  Iff.rfl

/-- Filter formulation of negligibility, with the limit in `x` taken first. -/
theorem isAsymptoticallyNegligible_iff :
    F.IsAsymptoticallyNegligible k J ↔
      ∀ ε > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ x in atTop, x * tailFn F x ^ k * J δ x ≤ ε := by
  simp only [isAsymptoticallyNegligible_def, (nhdsGT_basis (0 : ℝ)).eventually_iff]

/-- Negligibility passes to a quantity that is eventually smaller for every sufficiently
small positive cutoff. -/
theorem IsAsymptoticallyNegligible.mono {J' : ℝ → ℝ → ℝ}
    (h : F.IsAsymptoticallyNegligible k J')
    (hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ x in atTop, J δ x ≤ J' δ x) :
    F.IsAsymptoticallyNegligible k J := by
  refine isAsymptoticallyNegligible_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hle, isAsymptoticallyNegligible_iff.mp h ε hε] with δ hδ hδ'
  filter_upwards [hδ, hδ', eventually_ge_atTop (0 : ℝ)] with x hx hx' hx0
  exact (mul_le_mul_of_nonneg_left hx (mul_nonneg hx0 (pow_nonneg (tailFn_nonneg F x) k))).trans hx'

/-- Multiplication by a nonnegative constant preserves negligibility. -/
theorem IsAsymptoticallyNegligible.const_mul (h : F.IsAsymptoticallyNegligible k J)
    {c : ℝ} (hc : 0 ≤ c) : F.IsAsymptoticallyNegligible k (fun δ x ↦ c * J δ x) := by
  intro ε hε
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨1, one_pos, fun _ _ ↦ Eventually.of_forall fun _ ↦ by simpa using hε.le⟩
  obtain ⟨d, hd, hδ⟩ := h (ε / c) (div_pos hε hc)
  refine ⟨d, hd, fun δ hδ' ↦ ?_⟩
  filter_upwards [hδ δ hδ'] with x hx
  rw [mul_comm c, ← mul_assoc]
  exact (le_div_iff₀ hc).mp hx

/-- Rescaling the cutoff by a positive constant preserves negligibility. -/
theorem IsAsymptoticallyNegligible.comp_const_mul (h : F.IsAsymptoticallyNegligible k J)
    {c : ℝ} (hc : 0 < c) : F.IsAsymptoticallyNegligible k (fun δ x ↦ J (c * δ) x) := by
  intro ε hε
  obtain ⟨d, hd, hδ⟩ := h ε hε
  refine ⟨d / c, div_pos hd hc, fun δ hδ' ↦ hδ _ ⟨mul_pos hc hδ'.1, ?_⟩⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hc).mp hδ'.2

/-- The sum of two negligible quantities is negligible at the same scale. -/
theorem IsAsymptoticallyNegligible.add {J' : ℝ → ℝ → ℝ}
    (h : F.IsAsymptoticallyNegligible k J) (h' : F.IsAsymptoticallyNegligible k J') :
    F.IsAsymptoticallyNegligible k (fun δ x ↦ J δ x + J' δ x) := by
  rw [isAsymptoticallyNegligible_iff] at *
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with δ hδ hδ'
  filter_upwards [hδ, hδ'] with x hx hx'
  rw [mul_add]
  exact (add_le_add hx hx').trans_eq (add_halves ε)

/-- Integral formula for the original criterion. -/
theorem bigJumpIntegral_def (F : Measure ℝ≥0) (δ x : ℝ) :
    F.bigJumpIntegral δ x =
      ∫ p in {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x}, (tailFn F (x - p))⁻¹ ^ 2 / (x - p) ∂F :=
  (rfl)

/-- Window-mass formula for the smoothed criterion. -/
theorem smoothedBigJumpIntegral_def (F : Measure ℝ≥0) (δ x : ℝ) :
    F.smoothedBigJumpIntegral δ x =
      ∫ z in Icc 1 (δ * x), F.real {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} *
        ((tailFn F z)⁻¹ ^ 2 / z ^ 2) :=
  (rfl)

/-- The big-jump integral is nonnegative. -/
theorem bigJumpIntegral_nonneg (F : Measure ℝ≥0) (δ x : ℝ) : 0 ≤ F.bigJumpIntegral δ x := by
  rw [bigJumpIntegral_def]
  refine setIntegral_nonneg (by measurability) fun p hp ↦ ?_
  exact div_nonneg (sq_nonneg _) (zero_le_one.trans hp.1)

/-- The smoothed big-jump integral is nonnegative. -/
theorem smoothedBigJumpIntegral_nonneg (F : Measure ℝ≥0) (δ x : ℝ) :
    0 ≤ F.smoothedBigJumpIntegral δ x := by
  rw [smoothedBigJumpIntegral_def]
  exact integral_nonneg fun _ ↦ mul_nonneg measureReal_nonneg
    (div_nonneg (sq_nonneg _) (sq_nonneg _))

variable [IsFiniteMeasure F]

/-- Integrability of the big-jump weight when the tail is positive at the cutoff. -/
theorem integrableOn_bigJumpIntegral {δ x : ℝ} (hT : 0 < tailFn F (δ * x)) :
    IntegrableOn (fun p : ℝ≥0 ↦ (tailFn F (x - p))⁻¹ ^ 2 / (x - p))
      {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x} F := by
  refine integrableOn_of_bounded (measure_ne_top _ _)
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (M := (tailFn F (δ * x))⁻¹ ^ 2) ?_
  filter_upwards [ae_restrict_mem (by measurability)] with p hp
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans hp.1))]
  exact (div_le_self (sq_nonneg _) hp.1).trans
    (pow_le_pow_left₀ (inv_nonneg.mpr (tailFn_nonneg F _))
      (monotoneOn_inv_tailFn hT hp.2 le_rfl hp.2) 2)

private theorem smoothing_fubini {δ x : ℝ} (hT : 0 < tailFn F (δ * x)) :
    let g := fun p : ℝ≥0 ↦ if (p : ℝ) ≤ x then
      ∫ z in Ioc (max 1 (x - p)) (δ * x), (tailFn F z)⁻¹ ^ 2 / z ^ 2 else 0
    Integrable g F ∧ F.smoothedBigJumpIntegral δ x = (∫ p, g p ∂F) ∧
      IntegrableOn (fun z ↦ F.real {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} *
        ((tailFn F z)⁻¹ ^ 2 / z ^ 2)) (Icc 1 (δ * x)) := by
  let w := fun z ↦ (tailFn F z)⁻¹ ^ 2 / z ^ 2
  let f := fun (p : ℝ≥0) (z : ℝ) ↦ if x - z < p ∧ (p : ℝ) ≤ x then w z else 0
  have hi : Integrable (Function.uncurry f) (F.prod (volume.restrict (Ioc 1 (δ * x)))) := by
    have hs : MeasurableSet {q : ℝ≥0 × ℝ | x - q.2 < q.1 ∧ (q.1 : ℝ) ≤ x} := by measurability
    have hm : MonotoneOn (fun z ↦ (tailFn F z)⁻¹ ^ 2) (Icc 1 (δ * x)) :=
      pow_left_monotoneOn.comp ((monotoneOn_inv_tailFn hT).mono Icc_subset_Iic_self)
        fun z _ ↦ inv_nonneg.mpr (tailFn_nonneg F z)
    have hw := hm.integrableOn_div_sq (μ := volume) one_pos
    refine ((hw.comp_snd F).indicator hs).congr ?_
    filter_upwards with q
    simp [Function.uncurry, f, w, Set.indicator]
  have heq (p : ℝ≥0) : (∫ z in Ioc 1 (δ * x), f p z) =
      if (p : ℝ) ≤ x then ∫ z in Ioc (max 1 (x - p)) (δ * x), w z else 0 := by
    by_cases hp : (p : ℝ) ≤ x
    · rw [ite_eq_left hp, ← Ioc_inter_Ioi,
        ← setIntegral_indicator measurableSet_Ioi]
      simp only [f, hp, and_true, Set.indicator, mem_Ioi, sub_lt_comm]
    · simp [f, hp]
  have hwin (z : ℝ) : (∫ p, f p z ∂F) =
      F.real {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} * w z := by
    have hs : MeasurableSet {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} := by measurability
    simpa only [Set.indicator, mem_ofPred_eq, smul_eq_mul, f] using
      integral_indicator_const (μ := F) (w z) hs
  dsimp only
  unfold w at heq hwin
  rw [smoothedBigJumpIntegral_def, integral_Icc_eq_integral_Ioc,
    integrableOn_Icc_iff_integrableOn_Ioc]
  simp_rw [← heq, ← hwin]
  exact ⟨hi.integral_prod_left, (integral_integral_swap hi).symm, hi.integral_prod_right⟩

/-- Integrability of the weighted window masses when the tail is positive at the cutoff. -/
theorem integrableOn_smoothedBigJumpIntegral {δ x : ℝ} (hT : 0 < tailFn F (δ * x)) :
    IntegrableOn (fun z ↦ F.real {p : ℝ≥0 | x - z < p ∧ (p : ℝ) ≤ x} *
      ((tailFn F z)⁻¹ ^ 2 / z ^ 2)) (Icc 1 (δ * x)) :=
  (smoothing_fubini hT).2.2

/-- Fubini formula for the smoothed criterion. Only jumps at most `x` contribute and the
lower endpoint is the larger of one and the distance left by the jump. -/
theorem smoothedBigJumpIntegral_eq_integral {δ x : ℝ} (hT : 0 < tailFn F (δ * x)) :
    F.smoothedBigJumpIntegral δ x = ∫ p : ℝ≥0, (if (p : ℝ) ≤ x then
      ∫ z in Ioc (max 1 (x - p)) (δ * x), (tailFn F z)⁻¹ ^ 2 / z ^ 2 else 0) ∂F :=
  (smoothing_fubini hT).2.1

/-- Smoothing at twice the cutoff controls the original integral if the tail is
positive there. -/
theorem bigJumpIntegral_le_four_mul_smoothedBigJumpIntegral {δ x : ℝ}
    (hT : 0 < tailFn F (2 * δ * x)) :
    F.bigJumpIntegral δ x ≤ 4 * F.smoothedBigJumpIntegral (2 * δ) x := by
  by_cases hx : δ * x < 1
  · have he : {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x} = ∅ :=
      eq_empty_of_forall_notMem fun _ hp ↦ hx.not_ge (hp.1.trans hp.2)
    rw [bigJumpIntegral_def, he, setIntegral_empty]
    exact mul_nonneg (by norm_num) (F.smoothedBigJumpIntegral_nonneg _ _)
  have ht := hT.trans_le (antitone_tailFn F (by linarith : δ * x ≤ 2 * δ * x))
  obtain ⟨hi, he, _⟩ := smoothing_fubini hT
  rw [bigJumpIntegral_def, he, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x})
    (hi.const_mul 4) (Eventually.of_forall fun p ↦ ?_))
  · refine setIntegral_mono_on (integrableOn_bigJumpIntegral ht)
      (hi.const_mul 4).integrableOn (by measurability) fun p hp ↦ ?_
    have hy := hp.1
    rw [ite_eq_left (by linarith : (p : ℝ) ≤ x), max_eq_right hy]
    have hm : MonotoneOn (fun z ↦ (tailFn F z)⁻¹ ^ 2) (Icc (x - p) (2 * δ * x)) :=
      pow_left_monotoneOn.comp ((monotoneOn_inv_tailFn hT).mono Icc_subset_Iic_self)
        fun z _ ↦ inv_nonneg.mpr (tailFn_nonneg F z)
    exact hm.div_le_four_mul_setIntegral (one_pos.trans_le hy) (sq_nonneg _) (by linarith [hp.2])
  · apply mul_nonneg (by norm_num)
    split
    · exact integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl

/-- For every finite measure, negligibility of the smoothed integral suffices for the
big-jump criterion, even if the tail vanishes above some threshold. -/
theorem isAsymptoticallyNegligible_bigJumpIntegral_of_smoothed
    (h : F.IsAsymptoticallyNegligible k F.smoothedBigJumpIntegral) :
    F.IsAsymptoticallyNegligible k F.bigJumpIntegral := by
  refine ((h.comp_const_mul two_pos).const_mul (by norm_num : (0 : ℝ) ≤ 4)).mono ?_
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨1 / 3, by norm_num, fun δ hδ ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rcases (tailFn_nonneg F (2 * δ * x)).eq_or_lt with hzero | hT
  · -- Every contributing jump lies strictly above the zero-tail threshold.
    rw [tailFn_def, eq_comm, measureReal_eq_zero_iff] at hzero
    have hnull : F {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x} = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_) hzero
      simp only [mem_ofPred_eq]
      linarith [hp.2, mul_lt_mul_of_pos_right hδ.2 hx]
    rw [bigJumpIntegral_def, setIntegral_measure_zero _ hnull]
    exact mul_nonneg (by norm_num) (F.smoothedBigJumpIntegral_nonneg _ _)
  exact bigJumpIntegral_le_four_mul_smoothedBigJumpIntegral hT

variable {α : ℝ}

/-- Below index one half the smoothed integral is bounded by a constant times the original
integral at `x + 1`, for any cutoff covering the shifted distances. The shift includes the
whole last unit interval, even an atom at `x`. -/
theorem exists_smoothedBigJumpIntegral_le_mul_bigJumpIntegral_add_one
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hα : α < 1 / 2) :
    ∃ C > 0, ∀ δ δ' x : ℝ, δ * x + 1 ≤ δ' * (x + 1) →
      F.smoothedBigJumpIntegral δ x ≤ C * F.bigJumpIntegral δ' (x + 1) := by
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  have hU : IsRegularlyVarying (α * 2) (fun z ↦ (tailFn F z)⁻¹ ^ 2) := by
    simpa only [neg_neg, Real.rpow_two] using hF.inv.rpow 2
  have hmono : Monotone (fun z ↦ (tailFn F z)⁻¹ ^ 2) :=
    fun a b hab ↦ pow_le_pow_left₀ (inv_pos.mpr (hT a)).le
      (monotoneOn_inv_tailFn (hT b) hab le_rfl hab) 2
  obtain ⟨K, hK, h⟩ := hU.exists_setIntegral_div_sq_le_of_monotone hmono one_pos
    (pow_pos (inv_pos.mpr (hT 1)) 2) (by linarith)
  refine ⟨K * 2, by positivity, fun δ δ' x hδ ↦ ?_⟩
  obtain ⟨hi, he, _⟩ := smoothing_fubini (hT (δ * x))
  let s := {p : ℝ≥0 | 1 ≤ x + 1 - p ∧ x + 1 - p ≤ δ' * (x + 1)}
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) ?_,
    bigJumpIntegral_def, ← integral_const_mul]
  · refine setIntegral_mono_on hi.integrableOn
      ((integrableOn_bigJumpIntegral (hT (δ' * (x + 1)))).const_mul _) (by unfold s; measurability)
      fun p hp ↦ ?_
    have hp' : (p : ℝ) ≤ x := by linarith [hp.1]
    rw [ite_eq_left hp']
    let y := max 1 (x - p)
    have hy : 1 ≤ y := le_max_left _ _
    have hy' : y ≤ x + 1 - p := max_le hp.1 (by linarith)
    have hy'' : x + 1 - p ≤ 2 * y := by linarith [le_max_right 1 (x - p)]
    refine (h y (δ * x) hy).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < y) (by linarith : 0 < x + 1 - p)]
    calc
      _ ≤ (tailFn F (x + 1 - p))⁻¹ ^ 2 * (2 * y) :=
        mul_le_mul (hmono hy') hy'' (by linarith) (sq_nonneg _)
      _ = _ := by ring
  · intro p hp
    split
    next hpx =>
      have hlt : δ * x ≤ x - p := by
        by_contra! hlt
        exact hp ⟨by linarith, by linarith⟩
      rw [Ioc_eq_empty_of_le (hlt.trans (le_max_right _ _)), setIntegral_empty]
    next => rfl

/-- For tails regularly varying with index `-α`, `α < 1/2`, smoothing preserves the
big-jump criterion. In the strong renewal theorem the normalization uses `k = 1`. -/
theorem isAsymptoticallyNegligible_bigJumpIntegral_iff_smoothed
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hα : α < 1 / 2) :
    F.IsAsymptoticallyNegligible k F.bigJumpIntegral ↔
      F.IsAsymptoticallyNegligible k F.smoothedBigJumpIntegral := by
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  refine ⟨fun h ↦ ?_, isAsymptoticallyNegligible_bigJumpIntegral_of_smoothed⟩
  obtain ⟨C, hC, hbound⟩ :=
    exists_smoothedBigJumpIntegral_le_mul_bigJumpIntegral_add_one hF hα
  -- The shift costs at most a constant factor in the normalization.
  obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF one_half_pos
  have h' := (h.comp_const_mul two_pos).const_mul (by positivity : 0 ≤ K ^ k * C)
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := h' ε hε
  refine ⟨d, hd, fun δ hδ ↦ ?_⟩
  have ht : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  filter_upwards [ht.eventually (hd' δ hδ), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 / δ)] with x hx hx1 hxδ
  have hx' : tailFn F x ≤ K * tailFn F (x + 1) :=
    (antitone_tailFn F (by linarith : 1 / 2 * (x + 1) ≤ x)).trans (htail (x + 1))
  have hcut : δ * x + 1 ≤ 2 * δ * (x + 1) := by
    linarith [(div_le_iff₀ hδ.1).mp hxδ, hδ.1]
  have ht0 := hT x
  have hs := F.smoothedBigJumpIntegral_nonneg δ x
  calc
    _ ≤ (x + 1) * (K * tailFn F (x + 1)) ^ k * (C * F.bigJumpIntegral (2 * δ) (x + 1)) := by
      have := hT (x + 1)
      gcongr
      · linarith
      · exact hbound δ (2 * δ) x hcut
    _ = (x + 1) * tailFn F (x + 1) ^ k *
        (K ^ k * C * F.bigJumpIntegral (2 * δ) (x + 1)) := by rw [mul_pow]; ring
    _ ≤ ε := hx

end MeasureTheory.Measure
