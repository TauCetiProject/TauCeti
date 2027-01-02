/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity

/-!
# Natural cubic splines as combinations of the kernels `|yᵢ - t|³`

For sites `yᵢ` and coefficients `bᵢ`, `c₀`, `c₁` let `g(t) = ∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t`. This
function is of class `C²`, and a cubic polynomial between consecutive sites. Under the side
conditions `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0` the cubic and the quadratic terms cancel to the left and to
the right of all the sites, so that `g` is affine there. For increasing sites it is then a natural
cubic spline.

## Main results

* `TauCeti.contDiff_sum_mul_abs_sub_pow_three`: `g` is of class `C²`.
* `TauCeti.sum_mul_abs_sub_pow_three_of_forall_le`,
  `TauCeti.sum_mul_abs_sub_pow_three_of_forall_ge`: under the side conditions, the values of
  `∑ᵢ bᵢ |yᵢ - t|³` to the left and to the right of all the sites, which are affine in `t`.
* `TauCeti.isCubicSpline_sum_mul_abs_sub_pow_three`: for increasing sites, `g` is a cubic spline.
* `TauCeti.eqOn_Iic_sum_mul_abs_sub_pow_three`, `TauCeti.eqOn_Ici_sum_mul_abs_sub_pow_three`: for
  increasing sites and under the side conditions, `g` is affine to the left of the first and to the
  right of the last site.
* `TauCeti.holds_natural_sum_mul_abs_sub_pow_three`: for increasing sites and under the side
  conditions, `g` satisfies the natural end condition.
-/

public section

open Polynomial Set

namespace TauCeti

/-! ### Combinations of cubic kernels -/

section Kernel

variable {ι : Type*} [Fintype ι] {b y : ι → ℝ}

/-- A combination of cubic kernels plus an affine function, `∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t`, is of
class `C²` in `t`. -/
theorem contDiff_sum_mul_abs_sub_pow_three (b y : ι → ℝ) (c₀ c₁ : ℝ) :
    ContDiff ℝ 2 fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t := by
  have h : ContDiff ℝ 2 fun x : ℝ ↦ |x| ^ 3 := by
    simpa only [Real.rpow_ofNat, Nat.cast_ofNat] using
      contDiff_abs_rpow_of_lt (k := 2) (p := 3) (by norm_num)
  exact ((ContDiff.sum fun i _ ↦ contDiff_const.mul (h.comp (contDiff_const.sub contDiff_id))).add
    contDiff_const).add (contDiff_const.mul contDiff_id)

/-- The expansion of `∑ᵢ bᵢ (t - yᵢ)³` in powers of `t`. The side conditions `∑ bᵢ = 0` and
`∑ bᵢ yᵢ = 0` remove its cubic and its quadratic term. -/
private theorem sum_mul_sub_pow_three (b y : ι → ℝ) (t : ℝ) :
    ∑ i, b i * (t - y i) ^ 3 = (∑ i, b i) * t ^ 3 - 3 * (∑ i, b i * y i) * t ^ 2 +
      3 * (∑ i, b i * y i ^ 2) * t - ∑ i, b i * y i ^ 3 := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, then `∑ᵢ bᵢ |yᵢ - t|³ = ∑ bᵢ yᵢ³ - 3 (∑ bᵢ yᵢ²) t` for every
`t` to the left of all the sites `yᵢ`. -/
theorem sum_mul_abs_sub_pow_three_of_forall_le (h0 : ∑ i, b i = 0) (h1 : ∑ i, b i * y i = 0)
    {t : ℝ} (ht : ∀ i, t ≤ y i) :
    ∑ i, b i * |y i - t| ^ 3 = ∑ i, b i * y i ^ 3 - 3 * (∑ i, b i * y i ^ 2) * t := by
  have h : ∑ i, b i * |y i - t| ^ 3 = -∑ i, b i * (t - y i) ^ 3 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.2 (ht i))]
    ring
  rw [h, sum_mul_sub_pow_three, h0, h1]
  ring

/-- If `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, then `∑ᵢ bᵢ |yᵢ - t|³ = 3 (∑ bᵢ yᵢ²) t - ∑ bᵢ yᵢ³` for every
`t` to the right of all the sites `yᵢ`. -/
theorem sum_mul_abs_sub_pow_three_of_forall_ge (h0 : ∑ i, b i = 0) (h1 : ∑ i, b i * y i = 0)
    {t : ℝ} (ht : ∀ i, y i ≤ t) :
    ∑ i, b i * |y i - t| ^ 3 = 3 * (∑ i, b i * y i ^ 2) * t - ∑ i, b i * y i ^ 3 := by
  have h : ∑ i, b i * |y i - t| ^ 3 = ∑ i, b i * (t - y i) ^ 3 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ht i))]
  rw [h, sum_mul_sub_pow_three, h0, h1]
  ring

end Kernel

/-! ### Increasing sites -/

section Increasing

variable {n : ℕ} {b y : Fin (n + 1) → ℝ}

/-- For increasing sites `y₀ ≤ ⋯ ≤ yₙ`, the function `∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` is a cubic
spline on the breakpoints `yᵢ`. -/
theorem isCubicSpline_sum_mul_abs_sub_pow_three (hy : Monotone y) (b : Fin (n + 1) → ℝ)
    (c₀ c₁ : ℝ) : IsCubicSpline y fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t := by
  refine isCubicSpline_iff.2 ⟨(contDiff_sum_mul_abs_sub_pow_three b y c₀ c₁).contDiffOn, fun k ↦
    ⟨∑ i, C (if i ≤ k.castSucc then b i else -b i) * (X - C (y i)) ^ 3 + C c₀ + C c₁ * X,
      ?_, fun t ht ↦ ?_⟩⟩
  · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_) ?_) ?_ <;> compute_degree <;> norm_num
  · simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((hy hi).trans ht.1))]
    · have hki : t ≤ y i := ht.2.trans (hy (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hi)))
      rw [abs_of_nonneg (sub_nonneg.2 hki)]
      ring

/-- If `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, then `∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` is affine to the left of the
increasing sites `y₀ ≤ ⋯ ≤ yₙ`. -/
theorem eqOn_Iic_sum_mul_abs_sub_pow_three (hy : Monotone y) (h0 : ∑ i, b i = 0)
    (h1 : ∑ i, b i * y i = 0) (c₀ c₁ : ℝ) :
    EqOn (fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t)
      (fun t ↦ (c₀ + ∑ i, b i * y i ^ 3) + (c₁ - 3 * ∑ i, b i * y i ^ 2) * t) (Iic (y 0)) := by
  intro t ht
  simp only [sum_mul_abs_sub_pow_three_of_forall_le h0 h1 fun i ↦
    (mem_Iic.1 ht).trans (hy (Fin.zero_le i))]
  ring

/-- If `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, then `∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` is affine to the right of
the increasing sites `y₀ ≤ ⋯ ≤ yₙ`. -/
theorem eqOn_Ici_sum_mul_abs_sub_pow_three (hy : Monotone y) (h0 : ∑ i, b i = 0)
    (h1 : ∑ i, b i * y i = 0) (c₀ c₁ : ℝ) :
    EqOn (fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t)
      (fun t ↦ (c₀ - ∑ i, b i * y i ^ 3) + (c₁ + 3 * ∑ i, b i * y i ^ 2) * t)
      (Ici (y (Fin.last n))) := by
  intro t ht
  simp only [sum_mul_abs_sub_pow_three_of_forall_ge h0 h1 fun i ↦
    (hy (Fin.le_last i)).trans (mem_Ici.1 ht)]
  ring

/-- If `∑ bᵢ = 0` and `∑ bᵢ yᵢ = 0`, then for increasing sites `y₀ ≤ ⋯ ≤ yₙ` the function
`∑ᵢ bᵢ |yᵢ - t|³ + c₀ + c₁ t` satisfies the natural end condition on `[y₀, yₙ]`. -/
theorem holds_natural_sum_mul_abs_sub_pow_three (hy : Monotone y) (h0 : ∑ i, b i = 0)
    (h1 : ∑ i, b i * y i = 0) (c₀ c₁ : ℝ) :
    EndCondition.natural.Holds (y 0) (y (Fin.last n))
      fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t := by
  rcases (hy (Fin.zero_le (Fin.last n))).eq_or_lt with heq | hn
  · -- On a single point every derivative within the interval is `0`.
    rw [← heq]
    simp
  set g : ℝ → ℝ := fun t ↦ ∑ i, b i * |y i - t| ^ 3 + c₀ + c₁ * t
  have hg : ContDiff ℝ 2 g := contDiff_sum_mul_abs_sub_pow_three b y c₀ c₁
  -- The second derivative vanishes at the end points, since `g` is affine on one side of each.
  have key {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {x p q : ℝ} (hx : x ∈ s)
      (hxI : x ∈ Icc (y 0) (y (Fin.last n))) (h : EqOn g (fun t ↦ p + q * t) s) :
      iteratedDerivWithin 2 g (Icc (y 0) (y (Fin.last n))) x = 0 := by
    have haff : ContDiff ℝ 2 fun t : ℝ ↦ p + q * t := by fun_prop
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hn) hg.contDiffAt hxI,
      ← iteratedDerivWithin_eq_iteratedDeriv hs hg.contDiffAt hx, iteratedDerivWithin_congr h hx,
      iteratedDerivWithin_eq_iteratedDeriv hs haff.contDiffAt hx]
    simp [iteratedDeriv_succ]
  exact EndCondition.holds_natural.2
    ⟨key (uniqueDiffOn_Iic (y 0)) self_mem_Iic (left_mem_Icc.2 hn.le)
      (eqOn_Iic_sum_mul_abs_sub_pow_three hy h0 h1 c₀ c₁),
    key (uniqueDiffOn_Ici (y (Fin.last n))) self_mem_Ici (right_mem_Icc.2 hn.le)
      (eqOn_Ici_sum_mul_abs_sub_pow_three hy h0 h1 c₀ c₁)⟩

end Increasing

end TauCeti
