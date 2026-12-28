/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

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

/-- Filter formulation of negligibility, with the limit in `x` taken first. -/
theorem isAsymptoticallyNegligible_iff :
    F.IsAsymptoticallyNegligible k J ↔
      ∀ ε > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ x in atTop, x * tailFn F x ^ k * J δ x ≤ ε := by
  simp only [IsAsymptoticallyNegligible, (nhdsGT_basis (0 : ℝ)).eventually_iff]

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

private theorem inv_tailFn_sq_le {a b : ℝ} (hb : 0 < tailFn F b) (hab : a ≤ b) :
    (tailFn F a)⁻¹ ^ 2 ≤ (tailFn F b)⁻¹ ^ 2 :=
  pow_le_pow_left₀ (inv_nonneg.mpr (tailFn_nonneg F a))
    (inv_anti₀ hb (antitone_tailFn F hab)) 2

/-- Integrability of the big-jump weight when the tail is positive at the cutoff. -/
theorem integrableOn_bigJumpIntegral {δ x : ℝ} (hT : 0 < tailFn F (δ * x)) :
    IntegrableOn (fun p : ℝ≥0 ↦ (tailFn F (x - p))⁻¹ ^ 2 / (x - p))
      {p : ℝ≥0 | 1 ≤ x - p ∧ x - p ≤ δ * x} F := by
  refine integrableOn_of_bounded (measure_ne_top _ _)
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (M := (tailFn F (δ * x))⁻¹ ^ 2) ?_
  filter_upwards [ae_restrict_mem (by measurability)] with p hp
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans hp.1))]
  exact (div_le_self (sq_nonneg _) hp.1).trans (inv_tailFn_sq_le hT hp.2)

private theorem integrableOn_smoothingWeight {b : ℝ} (hT : 0 < tailFn F b) :
    IntegrableOn (fun z ↦ (tailFn F z)⁻¹ ^ 2 / z ^ 2) (Ioc 1 b) := by
  refine integrableOn_of_bounded measure_Ioc_lt_top.ne
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (M := (tailFn F b)⁻¹ ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (div_le_self (sq_nonneg _) (one_le_pow₀ hz.1.le)).trans (inv_tailFn_sq_le hT hz.2)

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
    refine (((integrableOn_smoothingWeight hT).comp_snd F).indicator hs).congr ?_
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

private theorem smoothingWeight_lower {y b : ℝ} (hT : 0 < tailFn F b)
    (hy : 1 ≤ y) (hb : 2 * y ≤ b) :
    (tailFn F y)⁻¹ ^ 2 / y ≤
      4 * ∫ z in Ioc y b, (tailFn F z)⁻¹ ^ 2 / z ^ 2 := by
  have hy' := zero_lt_one.trans_le hy
  have hi := (integrableOn_smoothingWeight hT).mono_set (Ioc_subset_Ioc_left hy)
  calc
    _ = 4 * ∫ _z in Ioc y (2 * y), (tailFn F y)⁻¹ ^ 2 / (2 * y) ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      field_simp
      ring
    _ ≤ 4 * ∫ z in Ioc y (2 * y), (tailFn F z)⁻¹ ^ 2 / z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hi.mono_set (Ioc_subset_Ioc_right hb)) measurableSet_Ioc fun z hz ↦ ?_
      have hz' := hy'.trans hz.1
      have ht := hT.trans_le (antitone_tailFn F (hz.2.trans hb))
      exact div_le_div₀ (sq_nonneg _) (inv_tailFn_sq_le ht hz.1.le) (by positivity)
        (pow_le_pow_left₀ hz'.le hz.2 2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set hi (Eventually.of_forall fun _ ↦
        div_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall (Ioc_subset_Ioc_right hb))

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
    exact smoothingWeight_lower hT hy (by linarith [hp.2])
  · apply mul_nonneg (by norm_num)
    split
    · exact integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl

/-- Negligibility of the smoothed integral suffices for the big-jump criterion, with no
restriction on the index of regular variation. -/
theorem isAsymptoticallyNegligible_bigJumpIntegral_of_smoothed (hT : ∀ y, 0 < tailFn F y)
    (h : F.IsAsymptoticallyNegligible k F.smoothedBigJumpIntegral) :
    F.IsAsymptoticallyNegligible k F.bigJumpIntegral := by
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := h (ε / 4) (by positivity)
  refine ⟨d / 2, by positivity, fun δ hδ ↦ ?_⟩
  filter_upwards [hd' (2 * δ) (by constructor <;> linarith [hδ.1, hδ.2]),
    eventually_ge_atTop (0 : ℝ)] with x hx hx'
  have ht := tailFn_nonneg F x
  calc
    _ ≤ x * tailFn F x ^ k * (4 * F.smoothedBigJumpIntegral (2 * δ) x) :=
      mul_le_mul_of_nonneg_left (bigJumpIntegral_le_four_mul_smoothedBigJumpIntegral (hT _))
        (by positivity)
    _ ≤ ε := by linarith

variable {α : ℝ}

-- Apply Potter directly to the squared inverse tail so that only the power of z
-- in the denominator remains to be subtracted from the exponent.
private theorem exists_inv_tailFn_sq_le_mul_rpow (hF : IsRegularlyVarying (-α) (tailFn F))
    {β : ℝ} (hβ : 2 * α < β) :
    ∃ C > 0, ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      (tailFn F z)⁻¹ ^ 2 ≤ C * (z / y) ^ β * (tailFn F y)⁻¹ ^ 2 := by
  let U := fun y ↦ (tailFn F y)⁻¹ ^ 2
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  have hU : IsRegularlyVarying (2 * α) U := by
    simpa only [U, neg_neg, Real.rpow_two, mul_comm α] using hF.inv.rpow 2
  have hpos (y : ℝ) : 0 < U y := pow_pos (inv_pos.mpr (hT y)) _
  have hb (M : ℝ) : ∃ B, ∀ y ∈ Icc 1 M, |Real.log (U y)| ≤ B := by
    refine ⟨max (-Real.log (U 1)) (Real.log (U M)), fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [neg_le]
      exact (neg_le_neg (Real.log_le_log (hpos 1) (inv_tailFn_sq_le (hT _) hy.1))).trans
        (le_max_left _ _)
    · exact (Real.log_le_log (hpos y) (inv_tailFn_sq_le (hT _) hy.2)).trans (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := hU.potter_bound_of_abs_log_le (by unfold U; fun_prop)
    zero_lt_one hb (sub_pos.mpr hβ)
  refine ⟨C, hC, fun y z hy hz ↦ (div_le_iff₀ (hpos y)).mp ?_⟩
  have hzy := (one_le_div (zero_lt_one.trans_le hy)).mpr hz
  have hh := (le_abs_self _).trans (h y z hy (hy.trans hz))
  rwa [max_eq_left (Real.rpow_le_rpow_of_exponent_le hzy (by linarith)), add_sub_cancel] at hh

-- The exponent β - 2 is strictly below -1, so the bound is uniform in b.
private theorem exists_integral_smoothingWeight_le (hF : IsRegularlyVarying (-α) (tailFn F))
    (hα : α < 1 / 2) :
    ∃ K > 0, ∀ y b : ℝ, 1 ≤ y →
      (∫ z in Ioc y b, (tailFn F z)⁻¹ ^ 2 / z ^ 2) ≤ K * ((tailFn F y)⁻¹ ^ 2 / y) := by
  obtain ⟨β, hlo, hhi⟩ := exists_between (by linarith : 2 * α < 1)
  obtain ⟨C, hC, h⟩ := exists_inv_tailFn_sq_le_mul_rpow hF hlo
  refine ⟨C / (1 - β), div_pos hC (sub_pos.mpr hhi), fun y b hy ↦ ?_⟩
  have hy' := zero_lt_one.trans_le hy
  have hr : β - 2 < -1 := by linarith
  let A := C * (tailFn F y)⁻¹ ^ 2 / y ^ β
  have hA : 0 ≤ A := by unfold A; positivity
  have hi := (integrableOn_Ioi_rpow_of_lt hr hy').const_mul A
  have hs : Ioc y b ⊆ Ioi y := Ioc_subset_Ioi_self
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  calc
    _ ≤ ∫ z in Ioc y b, A * z ^ (β - 2) := by
      refine setIntegral_mono_on ((integrableOn_smoothingWeight (hT b)).mono_set
        (Ioc_subset_Ioc_left hy)) (IntegrableOn.mono_set hi hs) measurableSet_Ioc fun z hz ↦ ?_
      have hz' := hy'.trans hz.1
      refine (div_le_div_of_nonneg_right (h y z hy hz.1.le) (sq_nonneg z)).trans_eq ?_
      rw [Real.div_rpow hz'.le hy'.le, Real.rpow_sub hz' β 2, Real.rpow_two]
      unfold A
      ring
    _ ≤ ∫ z in Ioi y, A * z ^ (β - 2) := by
      refine setIntegral_mono_set hi ?_ (Eventually.of_forall hs)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg hA (Real.rpow_nonneg (hy'.trans hz).le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hr hy',
        show β - 2 + 1 = β - 1 by ring, Real.rpow_sub_one hy'.ne']
      unfold A
      have hne := sub_ne_zero.mpr hhi.ne
      field_simp
      ring

/-- Below index one half the smoothed integral is bounded by a constant times the original
integral at `x + 1`, for any cutoff covering the shifted distances. The shift includes the
whole last unit interval, even an atom at `x`. -/
theorem exists_smoothedBigJumpIntegral_le_mul_bigJumpIntegral_add_one
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hα : α < 1 / 2) :
    ∃ C > 0, ∀ δ δ' x : ℝ, δ * x + 1 ≤ δ' * (x + 1) →
      F.smoothedBigJumpIntegral δ x ≤ C * F.bigJumpIntegral δ' (x + 1) := by
  obtain ⟨K, hK, h⟩ := exists_integral_smoothingWeight_le hF hα
  refine ⟨K * 2, by positivity, fun δ δ' x hδ ↦ ?_⟩
  have hT := hF.pos_of_antitone (antitone_tailFn F)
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
        mul_le_mul (inv_tailFn_sq_le (hT _) hy') hy'' (by linarith) (sq_nonneg _)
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
  refine ⟨fun h ε hε ↦ ?_, isAsymptoticallyNegligible_bigJumpIntegral_of_smoothed hT⟩
  obtain ⟨C, hC, hbound⟩ :=
    exists_smoothedBigJumpIntegral_le_mul_bigJumpIntegral_add_one hF hα
  -- The shift costs at most a constant factor in the normalization.
  obtain ⟨c, hc, hc'⟩ := exists_between (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α))
  have hshift : ∀ᶠ x in atTop, tailFn F x ≤ c⁻¹ * tailFn F (x + 1) := by
    filter_upwards [(hF.tendsto_div 2 two_pos).eventually_const_lt hc',
      eventually_ge_atTop (1 : ℝ)] with x hx hx'
    exact (le_inv_mul_iff₀ hc).mpr (((lt_div_iff₀ (hT x)).mp hx).le.trans
      (antitone_tailFn F (by linarith)))
  obtain ⟨d, hd, hd'⟩ := h (ε / (c⁻¹ ^ k * C)) (by positivity)
  refine ⟨d / 2, by positivity, fun δ hδ ↦ ?_⟩
  have hδ' := hd' (2 * δ) (by constructor <;> linarith [hδ.1, hδ.2])
  have ht : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  filter_upwards [ht.eventually hδ', hshift, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (1 / δ)] with x hx hx' hx0 hxδ
  have hcut : δ * x + 1 ≤ 2 * δ * (x + 1) := by
    linarith [(div_le_iff₀ hδ.1).mp hxδ, hδ.1]
  have ht0 := hT x
  have hs := F.smoothedBigJumpIntegral_nonneg δ x
  calc
    _ ≤ (x + 1) * (c⁻¹ * tailFn F (x + 1)) ^ k * (C * F.bigJumpIntegral (2 * δ) (x + 1)) := by
      have := hT (x + 1)
      gcongr
      · linarith
      · exact hbound δ (2 * δ) x hcut
    _ = (x + 1) * tailFn F (x + 1) ^ k * F.bigJumpIntegral (2 * δ) (x + 1) *
        (c⁻¹ ^ k * C) := by rw [mul_pow]; ring
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < c⁻¹ ^ k * C)).mp hx

end MeasureTheory.Measure
