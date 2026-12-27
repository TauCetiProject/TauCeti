/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Lévy–Khintchine triplets

We define `LevyTriplet` on the real line, using Mathlib's measures and Lebesgue integral.

For `c : ℝ≥0` and a triplet `T = (b, σ², ν)`, the triplet `c • T = (c b, c σ², c ν)` is again a
triplet: `c ν` has no atom at `0`, and `∫ min 1 x² d(c ν) = c ∫ min 1 x² dν` is finite. This is
the triplet of the law at time `c` of a Lévy process whose law at time `1` has triplet `T`.

Triplets are also added componentwise, `T + S = (b + b', σ² + σ'², ν + ν')`: this is the triplet of
the convolution of a law with triplet `T` and a law with triplet `S`. With these operations and the
zero triplet `(0, 0, 0)`, the triplets form a module over `ℝ≥0`.

## Main definitions

* `TauCeti.LevyTriplet`: a real Lévy–Khintchine triplet `(b, σ², ν)`.
* `TauCeti.LevyTriplet.instAddCommMonoid`: the componentwise addition of triplets.
* `TauCeti.LevyTriplet.instModule`: the componentwise action of `ℝ≥0` on triplets.
* `TauCeti.LevyTriplet.restrict T s`: the triplet `(b, σ², ν|_s)`.

## Main results

* `TauCeti.LevyTriplet.measure_abs_ge_lt_top`: `ν {x | r ≤ |x|} < ∞` for `r > 0`, so that
  `T.restrict {x | r ≤ |x|}` has a finite Lévy measure
  (`TauCeti.LevyTriplet.isFiniteMeasure_restrict_levyMeasure`).
* `TauCeti.LevyTriplet.tendsto_measureReal_abs_gt_atTop`: `ν {x | r < |x|} → 0` as `r → ∞`.
* `TauCeti.LevyTriplet.levyMeasure_eq_of_measureReal_eq`: a Lévy measure is determined by its
  masses on the rays `(x, ∞)` and `(-∞, -x)`, `x > 0`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A real Lévy–Khintchine triplet with truncation `x * 1_{|x| ≤ 1}`
(Kallenberg, *Foundations of Modern Probability*, Corollary 7.6). The Lévy-measure
conditions are those of Klenke, *Probability Theory*, Definition 16.16. -/
@[ext]
structure LevyTriplet where
  /-- The drift coefficient for the chosen truncation. -/
  drift : ℝ
  /-- The Gaussian variance. -/
  gaussVar : ℝ≥0
  /-- The jump measure on `ℝ`. -/
  levyMeasure : Measure ℝ
  /-- The jump measure has no atom at `0`. This is independent of the moment bound:
`δ₀` satisfies the bound but not this field. -/
  measure_zero : levyMeasure {0} = 0
  /-- The jump measure integrates `min 1 (x ^ 2)`. Counting measure on the positive
integers has no atom at `0` but violates this bound. -/
  lintegral_min_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂levyMeasure < ∞

namespace LevyTriplet

/-- The triplet `c • T = (c b, c σ², c ν)` of a nonnegative multiple. -/
instance : SMul ℝ≥0 LevyTriplet where
  smul c T :=
    { drift := c * T.drift
      gaussVar := c * T.gaussVar
      levyMeasure := c • T.levyMeasure
      measure_zero := by simp [T.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top T.lintegral_min_lt_top }

variable (c : ℝ≥0) (T : LevyTriplet)

/-- The drift of `c • T` is `c` times the drift of `T`. -/
@[simp]
theorem smul_drift : (c • T).drift = c * T.drift :=
  (rfl)

/-- The Gaussian variance of `c • T` is `c` times the Gaussian variance of `T`. -/
@[simp]
theorem smul_gaussVar : (c • T).gaussVar = c * T.gaussVar :=
  (rfl)

/-- The Lévy measure of `c • T` is `c` times the Lévy measure of `T`. -/
@[simp]
theorem smul_levyMeasure : (c • T).levyMeasure = c • T.levyMeasure :=
  (rfl)

/-- The zero triplet `(0, 0, 0)`, the triplet of the Dirac mass at `0`. -/
instance : Zero LevyTriplet where
  zero :=
    { drift := 0
      gaussVar := 0
      levyMeasure := 0
      measure_zero := by simp
      lintegral_min_lt_top := by simp }

/-- The drift of the zero triplet is `0`. -/
@[simp]
theorem zero_drift : (0 : LevyTriplet).drift = 0 :=
  (rfl)

/-- The Gaussian variance of the zero triplet is `0`. -/
@[simp]
theorem zero_gaussVar : (0 : LevyTriplet).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the zero triplet is `0`. -/
@[simp]
theorem zero_levyMeasure : (0 : LevyTriplet).levyMeasure = 0 :=
  (rfl)

/-- The componentwise sum `(b + b', σ² + σ'², ν + ν')` of two triplets. -/
instance : Add LevyTriplet where
  add T S :=
    { drift := T.drift + S.drift
      gaussVar := T.gaussVar + S.gaussVar
      levyMeasure := T.levyMeasure + S.levyMeasure
      measure_zero := by simp [T.measure_zero, S.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_add_measure]
        exact ENNReal.add_lt_top.2 ⟨T.lintegral_min_lt_top, S.lintegral_min_lt_top⟩ }

variable (S : LevyTriplet)

/-- The drift of `T + S` is the sum of the drifts. -/
@[simp]
theorem add_drift : (T + S).drift = T.drift + S.drift :=
  (rfl)

/-- The Gaussian variance of `T + S` is the sum of the Gaussian variances. -/
@[simp]
theorem add_gaussVar : (T + S).gaussVar = T.gaussVar + S.gaussVar :=
  (rfl)

/-- The Lévy measure of `T + S` is the sum of the Lévy measures. -/
@[simp]
theorem add_levyMeasure : (T + S).levyMeasure = T.levyMeasure + S.levyMeasure :=
  (rfl)

/-- Triplets form a commutative monoid under componentwise addition. -/
instance instAddCommMonoid : AddCommMonoid LevyTriplet where
  add_assoc T S R := by ext1 <;> simp [add_assoc]
  add_comm T S := by ext1 <;> simp [add_comm]
  zero_add T := by ext1 <;> simp
  add_zero T := by ext1 <;> simp
  nsmul := nsmulRec

/-- Triplets form a module over the nonnegative reals, with the componentwise operations. -/
instance instModule : Module ℝ≥0 LevyTriplet where
  one_smul T := by ext1 <;> simp
  mul_smul c d T := by ext1 <;> simp [mul_assoc, mul_smul]
  smul_zero c := by ext1 <;> simp
  smul_add c T S := by ext1 <;> simp [mul_add]
  add_smul c d T := by ext1 <;> simp [add_mul, add_smul]
  zero_smul T := by ext1 <;> simp

/-- A Lévy measure gives finite mass to `{x | r ≤ |x|}` for every `r > 0`, since `min 1 x²` is
at least `min 1 r² > 0` there. -/
theorem measure_abs_ge_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r ≤ |x|} < ∞ := by
  have hpos : ENNReal.ofReal (min 1 (r ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_min one_pos (by positivity))).ne'
  have hsub : {x : ℝ | r ≤ |x|} ⊆
      {x | ENNReal.ofReal (min 1 (r ^ 2)) ≤ ENNReal.ofReal (min 1 (x ^ 2))} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs x]
    gcongr
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top T.lintegral_min_lt_top.ne
    ((mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (by fun_prop) _))) hpos

/-- A Lévy measure gives finite mass to `{x | r < |x|}` for every `r > 0`. -/
theorem measure_abs_gt_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r < |x|} < ∞ :=
  (measure_mono fun _ hx ↦ (Set.mem_ofPred.1 hx).le).trans_lt (T.measure_abs_ge_lt_top hr)

/-- A Lévy measure gives finite mass to `(r, ∞)` for every `r > 0`. -/
theorem measure_Ioi_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure (Set.Ioi r) < ∞ :=
  (measure_mono fun _ hx ↦ lt_abs.2 (Or.inl hx)).trans_lt (T.measure_abs_gt_lt_top hr)

/-- A Lévy measure gives finite mass to `(-∞, -r)` for every `r > 0`. -/
theorem measure_Iio_neg_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure (Set.Iio (-r)) < ∞ :=
  (measure_mono fun _ hx ↦ lt_abs.2 (Or.inr (lt_neg_of_lt_neg hx))).trans_lt
    (T.measure_abs_gt_lt_top hr)

/-- For `r > 0`, the mass of `{x | r < |x|}` is the sum of the masses of the two rays `(r, ∞)` and
`(-∞, -r)`. -/
theorem measureReal_abs_gt_eq_add (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure.real {x | r < |x|} =
      T.levyMeasure.real (Set.Ioi r) + T.levyMeasure.real (Set.Iio (-r)) := by
  rw [Set.setOf_lt_abs, measureReal_union (Set.Iio_disjoint_Ioi_of_le (neg_le_self hr.le))
    measurableSet_Ioi (T.measure_Iio_neg_lt_top hr).ne (T.measure_Ioi_lt_top hr).ne, add_comm]

/-- The tail `ν {x | r < |x|}` of a Lévy measure tends to `0` as `r → ∞`. -/
theorem tendsto_measureReal_abs_gt_atTop (T : LevyTriplet) :
    Tendsto (fun r ↦ T.levyMeasure.real {x | r < |x|}) atTop (𝓝 0) := by
  have hempty : ⋂ r : ℝ, {x : ℝ | r < |x|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl |x| (Set.mem_iInter.1 hx |x|)
  have h := tendsto_measure_iInter_atTop (μ := T.levyMeasure) (s := fun r : ℝ ↦ {x | r < |x|})
    (fun r ↦ (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet)
    (fun r r' hr x hx ↦ hr.trans_lt hx) ⟨1, (T.measure_abs_gt_lt_top one_pos).ne⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- **A Lévy measure is determined by its tails.** Let `ν` have no atom at `0` and finite mass on
`(x, ∞)` and `(-∞, -x)` for every `x > 0`. If the Lévy measure of `T` has the same mass as `ν` on
all these rays, it is equal to `ν`. -/
theorem levyMeasure_eq_of_measureReal_eq (T : LevyTriplet) {ν : Measure ℝ} (hν0 : ν {0} = 0)
    (hν_Ioi : ∀ x, 0 < x → ν (Set.Ioi x) ≠ ∞) (hν_Iio : ∀ x, 0 < x → ν (Set.Iio (-x)) ≠ ∞)
    (hIoi : ∀ x, 0 < x → T.levyMeasure.real (Set.Ioi x) = ν.real (Set.Ioi x))
    (hIio : ∀ x, 0 < x → T.levyMeasure.real (Set.Iio (-x)) = ν.real (Set.Iio (-x))) :
    T.levyMeasure = ν := by
  have hneg (x : ℝ) (hx : 0 < x) : T.levyMeasure (Set.Iio (-x)) = ν (Set.Iio (-x)) :=
    (measureReal_eq_measureReal_iff (T.measure_Iio_neg_lt_top hx).ne (hν_Iio x hx)).1 (hIio x hx)
  refine Measure.ext_of_Iio_of_Ioi 0 (by rw [T.measure_zero, hν0]) (fun x hx ↦ ?_)
    (fun x hx ↦ (T.measure_Ioi_lt_top hx).ne) (fun x hx ↦ ?_) fun x hx ↦
      (measureReal_eq_measureReal_iff (T.measure_Ioi_lt_top hx).ne (hν_Ioi x hx)).1 (hIoi x hx)
  · simpa using (T.measure_Iio_neg_lt_top (neg_pos.2 hx)).ne
  · simpa using hneg (-x) (neg_pos.2 hx)

/-- A nonzero Lévy measure charges `{y | x < |y|}` for some `x > 0`. -/
theorem exists_measureReal_abs_gt_pos {T : LevyTriplet} (h : T.levyMeasure ≠ 0) :
    ∃ x, 0 < x ∧ 0 < T.levyMeasure.real {y | x < |y|} := by
  by_contra! hcon
  have hzero {x : ℝ} (hx : 0 < x) {s : Set ℝ} (hs : s ⊆ {y | x < |y|}) :
      T.levyMeasure.real s = (0 : Measure ℝ).real s := by
    rw [measureReal_zero_apply]
    exact ((measureReal_mono hs (T.measure_abs_gt_lt_top hx).ne).trans (hcon x hx)).antisymm
      measureReal_nonneg
  exact h (T.levyMeasure_eq_of_measureReal_eq (by simp) (by simp) (by simp)
    (fun x hx ↦ hzero hx fun _ hy ↦ lt_abs.2 (Or.inl hy))
    fun x hx ↦ hzero hx fun _ hy ↦ lt_abs.2 (Or.inr (lt_neg_of_lt_neg hy)))

/-- Every Lévy measure is σ-finite, since it is finite away from zero and has no atom there. -/
instance : SigmaFinite T.levyMeasure := by
  refine ⟨⟨⟨fun n ↦ {0} ∪ {x | 1 / (n + 1 : ℝ) ≤ |x|}, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · exact measure_union_lt_top (by simp [T.measure_zero]) (T.measure_abs_ge_lt_top (by positivity))
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact ⟨n, Or.inr hn.le⟩

/-- The triplet `(b, σ², ν|_s)`: the Lévy measure of `T` restricted to `s`, with the same drift
and Gaussian variance. -/
def restrict (T : LevyTriplet) (s : Set ℝ) : LevyTriplet where
  drift := T.drift
  gaussVar := T.gaussVar
  levyMeasure := T.levyMeasure.restrict s
  measure_zero := nonpos_iff_eq_zero.1 (T.measure_zero ▸ Measure.restrict_apply_le s {0})
  lintegral_min_lt_top :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt T.lintegral_min_lt_top

variable (s : Set ℝ)

/-- The drift of `T.restrict s` is the drift of `T`. -/
@[simp]
theorem restrict_drift : (T.restrict s).drift = T.drift :=
  (rfl)

/-- The Gaussian variance of `T.restrict s` is the Gaussian variance of `T`. -/
@[simp]
theorem restrict_gaussVar : (T.restrict s).gaussVar = T.gaussVar :=
  (rfl)

/-- The Lévy measure of `T.restrict s` is the restriction of the Lévy measure of `T`. -/
@[simp]
theorem restrict_levyMeasure : (T.restrict s).levyMeasure = T.levyMeasure.restrict s :=
  (rfl)

/-- Restricting the zero triplet gives the zero triplet. -/
@[simp]
theorem restrict_zero : (0 : LevyTriplet).restrict s = 0 := by
  ext1 <;> simp

/-- Restriction is additive, with drifts and Gaussian variances added as in `T + S`. -/
@[simp]
theorem restrict_add : (T + S).restrict s = T.restrict s + S.restrict s := by
  ext1 <;> simp

/-- Restriction commutes with nonnegative multiples. -/
@[simp]
theorem restrict_smul : (c • T).restrict s = c • T.restrict s := by
  ext1 <;> simp

/-- Restricting a triplet to `{x | r ≤ |x|}`, `r > 0`, leaves a finite Lévy measure. -/
theorem isFiniteMeasure_restrict_levyMeasure {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (T.restrict {x | r ≤ |x|}).levyMeasure :=
  ⟨by
    rw [restrict_levyMeasure, Measure.restrict_apply_univ]
    exact T.measure_abs_ge_lt_top hr⟩

end LevyTriplet

end TauCeti
