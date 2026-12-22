/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.PeanoKernel
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# The composite midpoint rule

The composite midpoint rule on `[a, b]` with `n` subintervals samples the function at the
midpoint of each subinterval. Its error, integral minus rule, is
`(b - a) * ((b - a) / n) ^ 2 / 24` times the second derivative within `[a, b]`
at some point of that interval, for a `C²` function and `0 < n`.

The one-panel Peano kernel is nonnegative. Applying its mean value formula on each panel
using `TauCeti.exists_integral_sub_sum_eq_of_peanoKernel_sign`,
and using the intermediate value property of the second derivative gives the composite formula.
The constant `1 / 24` is sharp, as witnessed by quadratic functions.
-/

public section

open MeasureTheory Set Polynomial intervalIntegral

namespace TauCeti

/-- The composite midpoint rule with `n` equal subintervals of `[a, b]`.
For `n = 0` its value is zero. -/
noncomputable def midpointRule (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (b - a) / n * ∑ j ∈ Finset.range n, f (a + ((j : ℝ) + 1 / 2) * ((b - a) / n))

/-- The defining formula of the composite midpoint rule. -/
theorem midpointRule_def (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    midpointRule f n a b =
      (b - a) / n * ∑ j ∈ Finset.range n,
        f (a + ((j : ℝ) + 1 / 2) * ((b - a) / n)) := (rfl)

/-- A rule with no panels is zero. -/
@[simp] theorem midpointRule_zero (f : ℝ → ℝ) (a b : ℝ) :
    midpointRule f 0 a b = 0 := by simp [midpointRule]

/-- The rule on a degenerate interval is zero. -/
@[simp] theorem midpointRule_same (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    midpointRule f n a a = 0 := by simp [midpointRule]

/-- With one panel, the rule is the interval length times the value at its midpoint. -/
@[simp] theorem midpointRule_one (f : ℝ → ℝ) (a b : ℝ) :
    midpointRule f 1 a b = (b - a) * f ((a + b) / 2) := by
  simp only [midpointRule, Nat.cast_one, div_one, Finset.sum_range_one, Nat.cast_zero, zero_add]
  congr 2
  ring

/-- The midpoint rule integrates constants exactly whenever at least one panel is used. -/
@[simp] theorem midpointRule_const (c a b : ℝ) {n : ℕ} (hn : 0 < n) :
    midpointRule (fun _ => c) n a b = (b - a) * c := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [midpointRule, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- The midpoint rule vanishes on the zero function. -/
@[simp] theorem midpointRule_zero_fun (n : ℕ) (a b : ℝ) :
    midpointRule (fun _ => 0) n a b = 0 := by simp [midpointRule]

/-- The midpoint rule is additive in the integrand. -/
theorem midpointRule_add (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    midpointRule (f + g) n a b = midpointRule f n a b + midpointRule g n a b := by
  simp [midpointRule, Finset.sum_add_distrib, mul_add]

/-- Multiplying the integrand by a constant multiplies the midpoint rule by that constant. -/
theorem midpointRule_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    midpointRule (fun x => c * f x) n a b = c * midpointRule f n a b := by
  simp only [midpointRule, ← Finset.mul_sum]
  ring

/-- A midpoint panel integrates every affine polynomial exactly. -/
theorem integral_eq_midpointRule_one_of_natDegree_le_one {p : ℝ[X]} (hp : p.natDegree ≤ 1)
    (a b : ℝ) :
    (∫ y in a..b, p.eval y) = midpointRule p.eval 1 a b := by
  rw [midpointRule_one]
  obtain ⟨c, d, rfl⟩ := p.exists_eq_X_add_C_of_natDegree_le_one hp
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have hc : Continuous (fun y : ℝ => c * y) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- On `[a, b]`, the order-one Peano kernel of a single midpoint panel is nonnegative. -/
private theorem peanoKernel_midpoint_nonneg {a b t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ peanoKernel a b (fun _ : Fin 1 => b - a) (fun _ => (a + b) / 2) 1 t := by
  rw [peanoKernel_of_mem_Icc _ _ _ ht]
  simp only [Fin.sum_univ_one, pow_one]
  norm_num only
  split_ifs with h
  · nlinarith [sq_nonneg (t - a)]
  · nlinarith [sq_nonneg (b - t)]

/-- The error of one midpoint panel on a `C²` function is `(b - a) ^ 3 / 24` times its
second derivative at some point of `[a, b]`, with derivatives taken within that interval. -/
theorem exists_integral_sub_midpointRule_one_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ y in a..b, f y) - midpointRule f 1 a b =
      (b - a) ^ 3 / 24 * iteratedDerivWithin 2 f (Icc a b) ξ := by
  have hx : ∀ _i : Fin 1, (a + b) / 2 ∈ Icc a b := fun _ => ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ, herr⟩ := exists_integral_sub_sum_eq_of_peanoKernel_sign
    (w := fun _ : Fin 1 => b - a) hx
    (fun p hp => by
      simpa only [midpointRule_one, Fin.sum_univ_one] using
        integral_eq_midpointRule_one_of_natDegree_le_one hp a b) hf
    (Or.inl fun _ ht => peanoKernel_midpoint_nonneg ht)
  refine ⟨ξ, hξ, ?_⟩
  simp only [Fin.sum_univ_one, midpointRule_one] at herr ⊢
  norm_num [integral_pow] at herr
  convert herr using 1
  ring

/-- The sum of single-panel midpoint rules on adjacent equal intervals is the composite rule. -/
theorem sum_midpointRule_one_adjacent_intervals (f : ℝ → ℝ) (n : ℕ) (a h : ℝ) :
    (∑ i ∈ Finset.range n, midpointRule f 1 (a + i * h) (a + (i + 1) * h)) =
      midpointRule f n a (a + n * h) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hwidth : (a + n * h - a) / n = h := by field_simp; ring
  simp only [midpointRule_one]
  simp only [midpointRule_def, hwidth, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  congr 1
  · ring
  · congr 1
    ring

/-- A panel mean value formula, expressed with the derivative within the containing interval. -/
private theorem exists_midpoint_panel_error_eq {f : ℝ → ℝ} {a b u v : ℝ}
    (huv : u < v) (hsub : Icc u v ⊆ Icc a b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ y in u..v, f y) - midpointRule f 1 u v =
      (v - u) ^ 3 / 24 * iteratedDerivWithin 2 f (Icc a b) ξ := by
  have hab : a < b :=
    (hsub ⟨le_rfl, huv.le⟩).1.trans_lt (huv.trans_le (hsub ⟨huv.le, le_rfl⟩).2)
  obtain ⟨ξ, hξ, herr⟩ := exists_integral_sub_midpointRule_one_eq huv.le (hf.mono hsub)
  refine ⟨ξ, hsub hξ, ?_⟩
  rwa [hf.iteratedDerivWithin_eq_of_subset (by norm_num) hsub
    (uniqueDiffOn_Icc huv) (uniqueDiffOn_Icc hab) hξ] at herr

/-- The composite error is the sum of panel errors, with one derivative value per panel. -/
private theorem exists_midpoint_error_eq_sum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {n : ℕ} (hn : 0 < n) :
    ∃ ξ : Fin n → ℝ, (∀ i, ξ i ∈ Icc a b) ∧
      (∫ y in a..b, f y) - midpointRule f n a b =
        ((b - a) / n) ^ 3 / 24 * ∑ i, iteratedDerivWithin 2 f (Icc a b) (ξ i) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let h := (b - a) / n
  let u := fun i : ℕ => a + i * h
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hnR
  have hend : u n = b := by dsimp [u, h]; field_simp; ring
  have hsub (i : Fin n) : Icc (u i) (u (i + 1)) ⊆ Icc a b := by
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    intro x hx
    obtain ⟨hl, hr⟩ := hx
    dsimp [u] at hl hr hend
    push_cast at hr
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg i.val) hh.le,
      mul_le_mul_of_nonneg_right hi hh.le]
  have hstep (i : Fin n) : u i < u (i + 1) := by dsimp [u]; push_cast; nlinarith
  choose ξ hξ herr using fun i : Fin n =>
    exists_midpoint_panel_error_eq (hstep i) (hsub i) hf
  refine ⟨ξ, hξ, ?_⟩
  have hint (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (u i) (u (i + 1)) :=
    (hf.continuousOn.mono (hsub ⟨i, hi⟩)).intervalIntegrable_of_Icc (hstep ⟨i, hi⟩).le
  have hsum := sum_integral_adjacent_intervals hint
  have hmid := sum_midpointRule_one_adjacent_intervals f n a h
  have hzero : u 0 = a := by simp [u]
  rw [hzero, hend] at hsum
  have hend' : a + n * h = b := hend
  rw [hend'] at hmid
  rw [← hsum, ← hmid, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  have hw : u (i + 1) - u i = h := by dsimp [u]; push_cast; ring
  have he := herr i
  rw [hw] at he
  simpa only [u, Nat.cast_add, Nat.cast_one] using he

/-- **Composite midpoint error, mean value form.** For a `C²` function on `[a, b]` and `n > 0`,
the integral minus the midpoint rule is `(b - a) * ((b - a) / n) ^ 2 / 24` times the second
derivative within `[a, b]` at some point of that interval. -/
theorem exists_integral_sub_midpointRule_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {n : ℕ} (hn : 0 < n) :
    ∃ ξ ∈ Icc a b, (∫ y in a..b, f y) - midpointRule f n a b =
      (b - a) * ((b - a) / n) ^ 2 / 24 * iteratedDerivWithin 2 f (Icc a b) ξ := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨ξ, hξ, herr⟩ := exists_midpoint_error_eq_sum hab hf hn
  let d := iteratedDerivWithin 2 f (Icc a b)
  have hd : ContinuousOn d (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hconv : Convex ℝ (d '' Icc a b) := (isPreconnected_Icc.image d hd).convex
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean := hconv.centerMass_mem (t := Finset.univ) (w := fun _ : Fin n => (1 : ℝ))
    (fun _ _ => zero_le_one) (by simpa using hnR)
    (fun i _ => mem_image_of_mem d (hξ i))
  obtain ⟨x, hx, hdx⟩ := hmean
  refine ⟨x, hx, ?_⟩
  simp only [Finset.centerMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, smul_eq_mul, one_mul] at hdx
  rw [herr]
  have hsum : (∑ i, d (ξ i)) = n * d x := by
    rw [hdx]
    field_simp
  rw [hsum]
  dsimp [d]
  field_simp

/-- On `x ↦ x²`, the midpoint error attains the coefficient in the composite mean value formula. -/
theorem integral_sub_midpointRule_sq (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ y in a..b, y ^ 2) - midpointRule (fun y => y ^ 2) n a b =
      (b - a) * ((b - a) / n) ^ 2 / 12 := by
  have hsum (h : ℝ) (m : ℕ) :
      (∑ i ∈ Finset.range m, (a + ((i : ℝ) + 1 / 2) * h) ^ 2) =
        m * a ^ 2 + m ^ 2 * a * h + m * (4 * (m : ℝ) ^ 2 - 1) * h ^ 2 / 12 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [integral_pow, midpointRule_def, hsum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end TauCeti
