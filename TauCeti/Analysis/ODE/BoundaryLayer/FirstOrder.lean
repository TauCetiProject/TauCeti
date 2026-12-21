/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# A first-order boundary-layer estimate

Let `ε w' + a w = h` on `(0, 1)` with `a ≥ β > α ≥ 0` and `h` bounded by a constant plus a layer
term `Q ε⁻¹ e^{-α x/ε}`. Then `w` is bounded by a constant plus a multiple of the layer function
`e^{-α x/ε}` (`TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`). The factor in front of the layer
function depends on the value of `w` at a base point `ξ ≤ ε`, which need not be the endpoint `0`:
this is what is available when `w` is a derivative, controlled at one point by the mean value
theorem.

The proof compares `w` with the barrier `P/β + Q/(ε (β - α)) e^{-α x/ε}`, forward from `ξ`
(`TauCeti.abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le`) and backward to `0`
(`TauCeti.abs_le_add_mul_exp_of_abs_mul_deriv_add_mul_le`).

## Main results

* `TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`: the first-order layer estimate.

## References

* H.-G. Roos, M. Stynes, L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.3, pp. 21–22.
-/

public section

open Set Real

namespace TauCeti

/-- The barrier `v = P/β + Q/(ε (β - α)) e^{-α x/ε}` of the first-order layer estimate satisfies
`P + Q ε⁻¹ e^{-α x/ε} ≤ ε v' + a v` wherever `a ≥ β`. -/
private theorem add_mul_exp_le_barrier {ε α β P Q a t : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hαβ : α < β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : β ≤ a) :
    P + Q * ε⁻¹ * exp (-α * t / ε) ≤
      ε * (Q / (ε * (β - α)) * (exp (-α * t / ε) * (-α / ε))) +
        a * (P / β + Q / (ε * (β - α)) * exp (-α * t / ε)) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have heq : ε * (Q / (ε * (β - α)) * (exp (-α * t / ε) * (-α / ε))) +
      a * (P / β + Q / (ε * (β - α)) * exp (-α * t / ε)) =
      P * (a / β) + Q * ε⁻¹ * exp (-α * t / ε) * ((a - α) / (β - α)) := by field_simp; ring
  rw [heq]
  refine add_le_add ?_ ?_
  · exact le_mul_of_one_le_right hP ((one_le_div hβ).2 ha)
  · exact le_mul_of_one_le_right (by positivity) ((one_le_div hβα).2 (by linarith))

/-- The comparisons of `w` with the barrier `v = P/β + Q/(ε (β - α)) e^{-α x/ε}` on
`[p, q] ⊆ [0, 1]`, forward and backward, under the hypotheses of
`abs_le_of_abs_mul_deriv_add_mul_le` with only the lower bound `β ≤ a`. -/
private theorem abs_le_barrier {ε α β P Q : ℝ} {a w w' : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hαβ : α < β) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hac : ContinuousOn a (Ioo 0 1)) (haInt : IntervalIntegrable a MeasureTheory.volume 0 1)
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, β ≤ a x)
    (hw : ContinuousOn w (Icc 0 1)) (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, |ε * w' x + a x * w x| ≤ P + Q * ε⁻¹ * exp (-α * x / ε))
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    |w q - w p * exp (-(∫ t in p..q, a t) / ε)| ≤
        P / β + Q / (ε * (β - α)) * exp (-α * q / ε) -
          (P / β + Q / (ε * (β - α)) * exp (-α * p / ε)) * exp (-(∫ t in p..q, a t) / ε) ∧
      |w p| ≤ (|w q| + (P / β + Q / (ε * (β - α)) * exp (-α * q / ε))) *
        exp ((∫ t in p..q, a t) / ε) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have hsub : Ioo p q ⊆ Ioo 0 1 := Ioo_subset_Ioo hp hq
  have hcc : Icc p q ⊆ Icc 0 1 := Icc_subset_Icc hp hq
  have hint : IntervalIntegrable a MeasureTheory.volume p q := haInt.mono_set (by
    rw [uIcc_of_le (zero_le_one' ℝ), uIcc_of_le hpq]; exact hcc)
  have hv' (t : ℝ) : HasDerivAt (fun t ↦ P / β + Q / (ε * (β - α)) * exp (-α * t / ε))
      (Q / (ε * (β - α)) * (exp (-α * t / ε) * (-α / ε))) t := by
    have he : HasDerivAt (fun t ↦ exp (-α * t / ε)) (exp (-α * t / ε) * (-α / ε)) t := by
      simpa using (((hasDerivAt_id t).const_mul (-α)).div_const ε).exp
    exact (he.const_mul _).const_add _
  have hle (t : ℝ) (ht : t ∈ Ioo p q) := (hL t (hsub ht)).trans
    (add_mul_exp_le_barrier hε hβ hαβ hP hQ (ha t (hsub ht)))
  have hvc : ContinuousOn (fun t ↦ P / β + Q / (ε * (β - α)) * exp (-α * t / ε)) (Icc p q) :=
    fun t _ ↦ (hv' t).continuousAt.continuousWithinAt
  exact ⟨abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le hε hpq (hw.mono hcc) hvc
      (hac.mono hsub) hint (fun t ht ↦ hw' t (hsub ht)) (fun t _ ↦ hv' t) hle,
    abs_le_add_mul_exp_of_abs_mul_deriv_add_mul_le hε hpq (hw.mono hcc) hvc
      (hac.mono hsub) hint (fun t ht ↦ hw' t (hsub ht)) (fun t _ ↦ hv' t) hle (by positivity)⟩

/-- The layer function is at most `1` on `[0, ∞)`. -/
private theorem exp_neg_mul_div_le_one {ε α x : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hx : 0 ≤ x) :
    exp (-α * x / ε) ≤ 1 := by
  rw [exp_le_one_iff, neg_mul, neg_div]
  exact neg_nonpos.2 (by positivity)

/-- The layer function based at a point `ξ ≤ ε` is at most `e^α` times the one based at `0`. -/
private theorem exp_neg_mul_sub_div_le {ε α ξ x : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hξε : ξ ≤ ε) :
    exp (-α * (x - ξ) / ε) ≤ exp α * exp (-α * x / ε) := by
  rw [← exp_add, exp_le_exp, div_le_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
  nlinarith [mul_le_mul_of_nonneg_left hξε hα]

/-- **A first-order layer estimate.** Let `ε > 0` and `0 ≤ α < β`, and let `a` be continuous on
`(0, 1)` and interval integrable on `[0, 1]` with `β ≤ a ≤ M` on `(0, 1)`. Let `w` be continuous on
`[0, 1]` with derivative `w'` on `(0, 1)`, and suppose `|ε w' + a w| ≤ P + Q ε⁻¹ e^{-α x/ε}` on
`(0, 1)` with `P, Q ≥ 0`. Then for every base point `ξ ∈ [0, 1]` with `ξ ≤ ε` and every
`x ∈ [0, 1]`, `|w x| ≤ P/β + e^{M + α} (|w ξ| + P/β + Q/(ε (β - α))) e^{-α x/ε}`. -/
theorem abs_le_of_abs_mul_deriv_add_mul_le {ε α β M P Q ξ : ℝ} {a w w' : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hαβ : α < β) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hac : ContinuousOn a (Ioo 0 1)) (haInt : IntervalIntegrable a MeasureTheory.volume 0 1)
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M)
    (hw : ContinuousOn w (Icc 0 1)) (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, |ε * w' x + a x * w x| ≤ P + Q * ε⁻¹ * exp (-α * x / ε))
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hξε : ξ ≤ ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |w x| ≤ P / β + exp (M + α) * (|w ξ| + P / β + Q / (ε * (β - α))) * exp (-α * x / ε) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have hm := ha 2⁻¹ ⟨by norm_num, by norm_num⟩
  have hM : 0 ≤ M := hβ.le.trans (hm.1.trans hm.2)
  set c := Q / (ε * (β - α))
  have hc : 0 ≤ c := div_nonneg hQ (mul_nonneg hε.le (sub_pos.2 hαβ).le)
  set v : ℝ → ℝ := fun t ↦ P / β + c * exp (-α * t / ε)
  have hv0 (t : ℝ) : 0 ≤ v t := by positivity
  have hvle {t : ℝ} (ht : 0 ≤ t) : v t ≤ P / β + c :=
    add_le_add_right (mul_le_of_le_one_right hc (exp_neg_mul_div_le_one hε hα ht)) _
  have hint {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
      IntervalIntegrable a MeasureTheory.volume p q :=
    haInt.mono_set (by rw [uIcc_of_le (zero_le_one' ℝ), uIcc_of_le hpq]; exact Icc_subset_Icc hp hq)
  have hcmp {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :=
    abs_le_barrier hε hα hαβ hP hQ hac haInt (fun t ht ↦ (ha t ht).1) hw hw' hL hp hpq hq
  have hY : 0 < exp (-α * x / ε) := exp_pos _
  have hPβ : 0 ≤ P / β := div_nonneg hP hβ.le
  -- The layer function at `x` against `e^{-α (x - ξ)/ε}`, for `ξ ≤ ε`.
  have hshift := exp_neg_mul_sub_div_le (x := x) hε hα hξε
  rw [exp_add]
  rcases le_total ξ x with h | h
  · -- Forward: `|w x| ≤ |w ξ| E + v x` with `E = e^{-(∫ a)/ε} ≤ e^α e^{-α x/ε}`.
    have hE := (exp_neg_integral_div_le hε h (hint hξ.1 h hx.2) (β := α) fun t ht ↦
      hαβ.le.trans (ha t ⟨hξ.1.trans_lt ht.1, ht.2.trans_le hx.2⟩).1).trans hshift
    have hwx := (abs_sub_abs_le_abs_sub _ _).trans (hcmp hξ.1 h hx.2).1
    rw [abs_mul, abs_of_pos (exp_pos _)] at hwx
    calc |w x| ≤ |w ξ| * (exp α * exp (-α * x / ε)) + v x := by
          nlinarith [mul_le_mul_of_nonneg_left hE (abs_nonneg (w ξ)),
            mul_nonneg (hv0 ξ) (exp_pos (-(∫ t in ξ..x, a t) / ε)).le]
      _ ≤ P / β + 1 * exp α * (|w ξ| + P / β + c) * exp (-α * x / ε) := by
          have h1 := mul_le_mul_of_nonneg_right (one_le_exp hα) (mul_nonneg hc hY.le)
          nlinarith [mul_nonneg (exp_pos α).le (mul_nonneg hPβ hY.le)]
      _ ≤ _ := by gcongr; exact one_le_exp hM
  · -- Backward: `|w x| ≤ (|w ξ| + v ξ) e^{(∫ a)/ε}` with `∫ a ≤ M ε`, and `e^α e^{-α x/ε} ≥ 1`.
    have hE : exp ((∫ t in x..ξ, a t) / ε) ≤ exp M := by
      have h' := exp_neg_integral_div_le hε h (a := fun t ↦ -a t) (hint hx.1 h hξ.2).neg
        (β := -M) fun t ht ↦ neg_le_neg (ha t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hξ.2⟩).2
      simp only [intervalIntegral.integral_neg, neg_neg] at h'
      exact h'.trans (exp_le_exp.2 (by
        rw [div_le_iff₀ hε]; exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hM))
    have h1 : 1 ≤ exp α * exp (-α * x / ε) := (one_le_exp (div_nonneg (by nlinarith) hε.le)).trans
      hshift
    have hwx' : |w x| ≤ (|w ξ| + P / β + c) * exp ((∫ t in x..ξ, a t) / ε) :=
      (hcmp hx.1 h hξ.2).2.trans
        (mul_le_mul_of_nonneg_right (by linarith [hvle hξ.1]) (exp_pos _).le)
    calc |w x| ≤ (|w ξ| + P / β + c) * exp M := hwx'.trans (by gcongr)
      _ ≤ (|w ξ| + P / β + c) * exp M * (exp α * exp (-α * x / ε)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = exp M * exp α * (|w ξ| + P / β + c) * exp (-α * x / ε) := by ring
      _ ≤ _ := le_add_of_nonneg_left hPβ

end TauCeti
