/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Negative exponential on the extended nonnegative reals

`ENNReal.expNeg` takes values in `ℝ≥0`, agrees with the negative exponential at finite
arguments, and vanishes at infinity. It is continuous, strictly antitone, and converts addition
into multiplication, also for infinite sums and products. It is a closed embedding, so convergence
in `[0, ∞]` can be tested on negative exponentials. The value at infinity permits
Laplace functionals of measures without assuming that every test integral is finite.

The construction uses Mathlib's `EReal.exp`, including its continuity at minus infinity.
-/

public section

noncomputable section

open Topology
open scoped ENNReal NNReal

namespace ENNReal

/-- The negative exponential, with value zero at infinity. -/
def expNeg (x : ℝ≥0∞) : ℝ≥0 := (EReal.exp (-x.toEReal)).toNNReal

/-- Compatibility with the extended-real exponential. -/
theorem coe_expNeg (x : ℝ≥0∞) : (expNeg x : ℝ≥0∞) = EReal.exp (-x.toEReal) :=
  coe_toNNReal (by simp)

/-- An infinite argument contributes zero. -/
@[simp] theorem expNeg_top : expNeg ∞ = 0 := by simp [expNeg]

/-- At finite arguments this is the ordinary negative exponential. -/
@[simp] theorem expNeg_coe (x : ℝ≥0) : expNeg (x : ℝ≥0∞) = Real.toNNReal (Real.exp (-x)) := by
  simp [expNeg, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ENNReal.ofReal]

/-- At a finite argument, the coercion of `expNeg` is `ENNReal.ofReal` of the real negative
exponential. -/
theorem coe_expNeg_coe_eq_ofReal (t : ℝ≥0) :
    (expNeg (t : ℝ≥0∞) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [expNeg_coe, ofNNReal_toNNReal]

/-- For finite `x`, the extended negative exponential agrees with the real one at `x.toReal`. -/
theorem coe_expNeg_eq_ofReal {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (expNeg x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  lift x to ℝ≥0 using hx
  simpa only [ENNReal.coe_toReal] using coe_expNeg_coe_eq_ofReal x

/-- At a nonnegative real argument, the negative exponential agrees with the real formula. -/
theorem coe_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, expNeg_coe, Real.coe_toNNReal _ hx, ofNNReal_toNNReal]

/-- The negative exponential at zero is one. -/
@[simp] theorem expNeg_zero : expNeg 0 = 1 := by simp [expNeg]

/-- At a real argument, the complement of the negative exponential agrees with the real formula.
Both sides are zero when `x ≤ 0`. -/
theorem one_sub_expNeg_ofReal (x : ℝ) :
    1 - (expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  rcases le_total 0 x with hx | hx
  · rw [coe_expNeg_ofReal hx, ofReal_sub _ (Real.exp_nonneg _), ofReal_one]
  · simp [ofReal_of_nonpos, hx]

/-- Only an infinite argument contributes zero. -/
@[simp] theorem expNeg_eq_zero_iff {x : ℝ≥0∞} : expNeg x = 0 ↔ x = ∞ := by
  rw [← coe_eq_zero, coe_expNeg]
  simp

/-- The extended negative exponential is strictly antitone, including at infinity. -/
theorem strictAnti_expNeg : StrictAnti expNeg := by
  intro x y h
  rw [← coe_lt_coe, coe_expNeg, coe_expNeg]
  exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h))

/-- The extended negative exponential is antitone, including at infinity. -/
theorem antitone_expNeg : Antitone expNeg := strictAnti_expNeg.antitone

/-- All values of the negative exponential lie in the unit interval. -/
theorem expNeg_le_one (x : ℝ≥0∞) : expNeg x ≤ 1 := by
  simpa using antitone_expNeg (a := 0) (b := x) bot_le

/-- A nonzero argument has negative exponential strictly less than one, including at infinity. -/
theorem expNeg_lt_one {x : ℝ≥0∞} (hx : x ≠ 0) : (expNeg x : ℝ≥0∞) < 1 := by
  rw [coe_expNeg, EReal.exp_lt_one_iff]
  exact EReal.neg_lt_zero.mpr (EReal.coe_ennreal_pos_iff_ne_zero.mpr hx)

/-- The complement of the negative exponential is monotone, including at infinity. -/
theorem monotone_one_sub_expNeg : Monotone fun x => 1 - (expNeg x : ℝ≥0∞) := by
  intro x y h
  exact tsub_le_tsub_left (coe_le_coe.mpr (antitone_expNeg h)) 1

/-- The gap `1 - expNeg x` is at most `min x 1`, also at `x = ∞`. -/
theorem one_sub_expNeg_le_min (x : ℝ≥0∞) : 1 - (expNeg x : ℝ≥0∞) ≤ min x 1 := by
  refine le_min ?_ tsub_le_self
  induction x using ENNReal.recTopCoe with
  | top => exact le_top
  | coe t =>
    rw [coe_expNeg_coe_eq_ofReal]
    have hreal : 1 - Real.exp (-t) ≤ t := by
      linarith [Real.one_sub_le_exp_neg (t : ℝ)]
    simpa [ofReal_sub, Real.exp_nonneg] using ofReal_le_ofReal hreal

/-- The inequality `1 - e^{-x} ≤ x`, also at `x = ∞`. -/
theorem one_sub_expNeg_le (x : ℝ≥0∞) : 1 - (expNeg x : ℝ≥0∞) ≤ x :=
  (one_sub_expNeg_le_min x).trans (min_le_left _ _)

/-- Addition becomes multiplication, even when an argument is infinite. -/
@[simp] theorem expNeg_add (x y : ℝ≥0∞) : expNeg (x + y) = expNeg x * expNeg y := by
  simp only [expNeg, EReal.coe_ennreal_add,
    EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)),
    sub_eq_add_neg, EReal.exp_add, toNNReal_mul]

/-- The square of the negative exponential at the midpoint of `x` and `y` is the product of its
values at `x` and `y`. Both points may be infinite. -/
theorem expNeg_midpoint_sq (x y : ℝ≥0∞) :
    expNeg (2⁻¹ * x + 2⁻¹ * y) ^ 2 = expNeg x * expNeg y := by
  rw [sq, ← expNeg_add, ← expNeg_add, add_add_add_comm, ← add_mul, ← add_mul, inv_two_add_inv_two,
    one_mul, one_mul]

/-- A natural multiple becomes a power, including at infinity. -/
@[simp] theorem expNeg_mul_natCast (x : ℝ≥0∞) (n : ℕ) :
    expNeg (x * n) = expNeg x ^ n := by
  induction n with
  | zero => simp
  | succ n hn => simp [Nat.cast_add, mul_add, hn, pow_succ]

/-- Multiplying `e^r` by the negative exponential of a finite `b` gives `e^{r - b}`. -/
theorem ofReal_exp_mul_expNeg (r : ℝ) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    ENNReal.ofReal (Real.exp r) * expNeg b = ENNReal.ofReal (Real.exp (r - b.toReal)) := by
  lift b to ℝ≥0 using hb
  rw [expNeg_coe, ofNNReal_toNNReal, coe_toReal, ← ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    sub_eq_add_neg]

/-- At a finite argument, the negative exponential is the inverse of `e^a`. -/
theorem ofReal_exp_toReal_mul_expNeg_self {a : ℝ≥0∞} (ha : a ≠ ∞) :
    ENNReal.ofReal (Real.exp a.toReal) * expNeg a = 1 := by
  rw [ofReal_exp_mul_expNeg _ ha, sub_self, Real.exp_zero, ofReal_one]

/-- Continuity includes convergence to zero when the argument tends to infinity. -/
@[fun_prop] theorem continuous_expNeg : Continuous expNeg := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (tendsto_toNNReal (by simp : EReal.exp (-x.toEReal) ≠ ∞)).comp
    (continuous_exp.continuousAt.comp (continuous_coe_ennreal_ereal.continuousAt.neg))

/-- The negative exponential identifies `[0, ∞]` with a closed subset of `[0, ∞)`. Hence a family in
`[0, ∞]` converges as soon as its negative exponentials converge. -/
theorem isClosedEmbedding_expNeg : IsClosedEmbedding expNeg :=
  continuous_expNeg.isClosedEmbedding strictAnti_expNeg.injective

/-- A finite sum becomes a product, including infinite summands. -/
theorem expNeg_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    expNeg (∑ i ∈ s, a i) = ∏ i ∈ s, expNeg (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The negative exponential of an extended nonnegative series is the infinite product
of the negative exponentials. Divergent series give a zero product. -/
theorem coe_expNeg_tsum {ι : Type*} (a : ι → ℝ≥0∞) :
    (expNeg (∑' i, a i) : ℝ≥0∞) = ∏' i, (expNeg (a i) : ℝ≥0∞) := by
  have h := (continuous_coe.comp continuous_expNeg).continuousAt.tendsto.comp
    (CompleteLattice.summable.hasSum (f := a))
  simp only [Function.comp_def, expNeg_sum, ofNNReal_finsetProd] at h
  exact tendsto_nhds_unique h (multipliable_of_le_one
    (fun i ↦ coe_le_one_iff.mpr (expNeg_le_one (a i)))).hasProd

/-- The inequality `x e^{-x} ≤ 1 - e^{-x}`; at `x = ∞` the left side is `0` and the right side
is `1`. -/
theorem mul_expNeg_le_one_sub_expNeg (x : ℝ≥0∞) :
    x * (expNeg x : ℝ≥0∞) ≤ 1 - (expNeg x : ℝ≥0∞) := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rw [← ofReal_toReal hx, coe_expNeg_ofReal toReal_nonneg, ← ofReal_one,
    ← ofReal_sub _ (Real.exp_nonneg _), ← ofReal_mul toReal_nonneg]
  refine ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x.toReal) (Real.exp_nonneg (-x.toReal))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

open Filter Topology in
/-- As nonzero `s` tend to zero, `x` is at most the liminf of `(1 - e^{-s x}) / s`,
including when `x = ∞`. -/
theorem le_liminf_inv_mul_one_sub_expNeg {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : ι → ℝ≥0∞} (hS₀ : ∀ᶠ n in l, S n ≠ 0)
    (hS : Tendsto S l (𝓝 0)) (x : ℝ≥0∞) :
    x ≤ liminf (fun n ↦ (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * x) : ℝ≥0∞))) l := by
  rcases eq_or_ne x ∞ with rfl | hx
  · refine (show ∞ ≤ liminf (fun n ↦ (S n)⁻¹) l from
      (tendsto_inv_iff.2 hS).liminf_eq.ge.trans' (by simp)).trans (liminf_le_liminf ?_)
    filter_upwards [hS₀] with n hn
    simp [ENNReal.mul_top hn]
  have h₁ : Tendsto (fun n ↦ x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)) l (𝓝 x) := by
    have h₂ : Tendsto (fun n ↦ S n * x) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hS (Or.inr hx)
    have h₃ := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp h₂
    simpa using ENNReal.Tendsto.const_mul h₃ (Or.inr hx)
  refine h₁.liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [hS₀, hS.eventually (gt_mem_nhds zero_lt_one)] with n hn₀ hn
  calc x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)
      = (S n)⁻¹ * (S n * x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel_left hn₀ (ne_top_of_lt hn)]
    _ ≤ _ := by gcongr; exact ENNReal.mul_expNeg_le_one_sub_expNeg _

/-- Measurability of the extended negative exponential. -/
@[fun_prop] theorem measurable_expNeg : Measurable expNeg := continuous_expNeg.measurable

/-- Exponentiating the negated extended-real logarithm recovers any argument at most one,
including zero (where `-log 0 = ∞` maps to `0`) and one. -/
theorem coe_expNeg_toENNReal_neg_log {x : ℝ≥0∞} (hx : x ≤ 1) :
    (expNeg (-log x).toENNReal : ℝ≥0∞) = x := by
  have hnn : 0 ≤ -log x := EReal.neg_nonneg.mpr (log_le_zero_iff.mpr hx)
  rw [coe_expNeg]
  -- `((-log x).toENNReal).toEReal` is the coercion `((-log x).toENNReal : EReal)`.
  rw [show ((-log x).toENNReal).toEReal = ((-log x).toENNReal : EReal) from rfl,
    EReal.coe_toENNReal hnn, neg_neg, exp_log]

/-- The extended-real logarithm of the coerced negative exponential negates the argument,
including at `∞` (`log 0 = ⊥ = -(∞ : EReal)`). -/
@[simp] theorem log_coe_expNeg (x : ℝ≥0∞) : log (expNeg x : ℝ≥0∞) = -(x : EReal) := by
  rw [coe_expNeg, EReal.log_exp]

/-- The extended negative exponential is injective, including at infinity. -/
theorem expNeg_injective : Function.Injective expNeg := fun x y h ↦ by
  simpa using congrArg (fun r : ℝ≥0 ↦ log (r : ℝ≥0∞)) h

end ENNReal
