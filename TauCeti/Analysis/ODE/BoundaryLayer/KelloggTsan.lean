/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.BoundaryLayer.FirstOrder
import TauCeti.Analysis.ODE.SecondOrder.Comparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Kellogg–Tsan derivative bounds

For `ε > 0` consider `ε u'' + a u' + b u = f` on `(0, 1)` (`TauCeti.bvpOperator`) with
`a > α ≥ 0` on `[0, 1]`. A solution may then have a boundary layer at `x = 0`, and the estimates
below control it. For data `a`, `b`, `f` of class `C¹` on `[0, 1]` there are `K` and `ε₀ > 0` such
that for `0 < ε < ε₀` every solution `u` that is `C²` on `[0, 1]`, satisfies the equation on
`(0, 1)` and has prescribed boundary values `u 0 = A₀`, `u 1 = A₁` satisfies

`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`.

The constants depend on `α`, `A₀`, `A₁` and the data, but not on `ε` or `u`; `b` may have either
sign. The proof follows Roos, Stynes and Tobiska. The stability estimate
`TauCeti.abs_le_of_convection_of_small` bounds `u` for small `ε`. The first-order equation
`ε w' + a w = f - b u` for `w = u'` is then estimated by the first-order layer estimate
(`TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`) from a base point `ξ ∈ (0, ε)` given by the mean
value theorem, where `|u'(ξ)| ≤ 2 sup |u| / ε`. For `u''` the equation is differentiated once
(`TauCeti.hasDerivAt_iteratedDeriv_two_of_bvpOperator_eventuallyEq`) and the same estimate is
applied to `w = u''`, whose right-hand side now carries the layer term of `u'`; the strict gap
between `a` and `α` absorbs it.

## Main results

* `TauCeti.abs_derivWithin_le_kelloggTsan`: the Kellogg–Tsan bounds for `u'` and `u''` within
  `[0, 1]`, for `u` of class `C²` on `[0, 1]`.
* `TauCeti.abs_deriv_le_kelloggTsan`: the same for the derivatives on the line, for `u` of class
  `C²` at every point of `[0, 1]`.

## References

* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.3, Lemma 1.8, pp. 21–22. They
  assume `b ≤ 0` (in the present sign convention) and smooth data, and write out the case of `u'`.
* R. B. Kellogg and A. Tsan, *Analysis of some difference approximations for a singular
  perturbation problem without turning points*, Math. Comp. 32 (1978), 1025–1039.
-/

public section

open Set Real

namespace TauCeti

/-- A function whose values at `0` and `ε` are bounded by `C` has a derivative bounded by `2 C / ε`
at some point of `(0, ε)`. -/
private theorem exists_abs_deriv_le_of_abs_le {v v' : ℝ → ℝ} {ε C : ℝ} (hε : 0 < ε)
    (hv : ∀ y, HasDerivAt v (v' y) y) (h0 : |v 0| ≤ C) (h1 : |v ε| ≤ C) :
    ∃ ξ ∈ Ioo 0 ε, |v' ξ| ≤ 2 * C / ε := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope v v' hε
    (fun y _ ↦ (hv y).continuousAt.continuousWithinAt) fun y _ ↦ hv y
  refine ⟨ξ, hξ, ?_⟩
  rw [hξeq, sub_zero, abs_div, abs_of_pos hε]
  gcongr
  linarith [abs_sub (v ε) (v 0)]

/-- The derivative of `u'` for a `C²` function `u` of one variable. -/
private theorem hasDerivAt_deriv_of_contDiff_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (y : ℝ) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u y) y := by
  simpa only [iteratedDeriv_one] using hu.hasDerivAt_iteratedDeriv (r := 1) (by norm_num) y

/-- The constant of the first-derivative bound, for `β ≤ a ≤ M`, `|b| ≤ B`, `|f| ≤ F` and
`|u| ≤ C₀`. -/
private noncomputable def kelloggTsanConstOne (α β M B F C₀ : ℝ) : ℝ :=
  (F + B * C₀) / β + exp (M + α) * (2 * C₀ + (F + B * C₀) / β)

/-- The constant of the second-derivative bound, for moreover `|a'| ≤ Da`, `|b'| ≤ Db`, `|f'| ≤ Df`
and `|u'| ≤ K₁ (1 + ε⁻¹ e^{-α x/ε})`. -/
private noncomputable def kelloggTsanConstTwo (α β M B C₀ K₁ Da Db Df : ℝ) : ℝ :=
  (Df + Db * C₀ + (Da + B) * K₁) / β + exp (M + α) *
    (4 * K₁ + (Df + Db * C₀ + (Da + B) * K₁) / β + (Da + B) * K₁ / (β - α))

/-- The first-derivative bound of the Kellogg–Tsan estimates, for one value of `ε ≤ 1`. -/
private theorem abs_deriv_le_of_bvpOperator_eq {ε α β M B F C₀ : ℝ} {a b f u : ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 ≤ α) (hαβ : α < β)
    (hac : ContinuousOn a (Icc 0 1))
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ F) (hu : ContDiff ℝ 2 u)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x)
    (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv u x| ≤ kelloggTsanConstOne α β M B F C₀ * (1 + ε⁻¹ * exp (-α * x / ε)) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hu₀ 0 h01)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 h01)
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0 h01)
  have hεI : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hε1
  obtain ⟨ξ, hξ, hwξ⟩ := exists_abs_deriv_le_of_abs_le hε
    (fun y ↦ (hu.differentiable two_ne_zero y).hasDerivAt) (hu₀ 0 h01)
    (hu₀ ε (hεI (right_mem_Icc.2 hε.le)))
  have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := hεI (Ioo_subset_Icc_self hξ)
  have hP : 0 ≤ F + B * C₀ := by positivity
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le (Q := 0) hε hα hαβ hP le_rfl hac ha
    (w := deriv u) (w' := iteratedDeriv 2 u)
    (fun y _ ↦ (hasDerivAt_deriv_of_contDiff_two hu y).continuousAt.continuousWithinAt)
    (fun y _ ↦ hasDerivAt_deriv_of_contDiff_two hu y)
    (fun y hy ↦ by
      have hy' := Ioo_subset_Icc_self hy
      have heq : ε * iteratedDeriv 2 u y + a y * deriv u y = f y - b y * u y := by
        rw [← hL y hy, bvpOperator_def, add_sub_cancel_right]
      simp only [heq, zero_mul, add_zero]
      refine (abs_sub _ _).trans (add_le_add (hf y hy') ?_)
      rw [abs_mul]
      exact mul_le_mul (hb y hy') (hu₀ y hy') (abs_nonneg _) hB) hξ1 hξ.2.le hx
  have hY : 0 ≤ ε⁻¹ * exp (-α * x / ε) := by positivity
  have hεinv : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hp : 0 ≤ (F + B * C₀) / β := div_nonneg hP hβ.le
  have hq : 0 ≤ exp (M + α) * (2 * C₀ + (F + B * C₀) / β) := by positivity
  rw [zero_div, add_zero] at hlay
  rw [kelloggTsanConstOne]
  calc |deriv u x|
      ≤ (F + B * C₀) / β + exp (M + α) * (2 * C₀ * ε⁻¹ + (F + B * C₀) / β * ε⁻¹) *
          exp (-α * x / ε) := by
        refine hlay.trans ?_
        gcongr
        · rwa [← div_eq_mul_inv]
        · exact le_mul_of_one_le_right hp hεinv
    _ = (F + B * C₀) / β + exp (M + α) * (2 * C₀ + (F + B * C₀) / β) *
          (ε⁻¹ * exp (-α * x / ε)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hp hY]

/-- The right-hand side of the differentiated equation `ε u''' + a u'' = f' - a' u' - b' u - b u'`,
bounded through bounds on `u`, `u'` and on the coefficients and their derivatives. -/
private theorem abs_mul_deriv_iteratedDeriv_two_add_mul_le
    {ε α B C₀ K₁ Da Db Df : ℝ} {a b f u : ℝ → ℝ} (hε : 0 < ε)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (ha' : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv a x| ≤ Da) (hb' : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv b x| ≤ Db)
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv f x| ≤ Df) (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K₁ * (1 + ε⁻¹ * exp (-α * x / ε)))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    |ε * ((deriv f y - deriv a y * deriv u y - a y * iteratedDeriv 2 u y - deriv b y * u y -
        b y * deriv u y) / ε) + a y * iteratedDeriv 2 u y| ≤
      Df + Db * C₀ + (Da + B) * K₁ + (Da + B) * K₁ * ε⁻¹ * exp (-α * y / ε) := by
  have hy' := Ioo_subset_Icc_self hy
  have heq : ε * ((deriv f y - deriv a y * deriv u y - a y * iteratedDeriv 2 u y -
      deriv b y * u y - b y * deriv u y) / ε) + a y * iteratedDeriv 2 u y =
      deriv f y - deriv b y * u y - (deriv a y + b y) * deriv u y := by field_simp; ring
  rw [heq]
  have h1 : |deriv b y * u y| ≤ Db * C₀ := by
    rw [abs_mul]
    exact mul_le_mul (hb' y hy) (hu₀ y hy') (abs_nonneg _) ((abs_nonneg _).trans (hb' y hy))
  have hab : |deriv a y + b y| ≤ Da + B :=
    (abs_add_le _ _).trans (add_le_add (ha' y hy) (hb y hy'))
  have h2 : |(deriv a y + b y) * deriv u y| ≤ (Da + B) * (K₁ * (1 + ε⁻¹ * exp (-α * y / ε))) := by
    rw [abs_mul]
    exact mul_le_mul hab (hu₁ y hy') (abs_nonneg _) ((abs_nonneg _).trans hab)
  have h3 : (Da + B) * (K₁ * (1 + ε⁻¹ * exp (-α * y / ε))) =
      (Da + B) * K₁ + (Da + B) * K₁ * ε⁻¹ * exp (-α * y / ε) := by ring
  have h4 := (abs_sub _ _).trans (add_le_add_left (abs_sub (deriv f y) (deriv b y * u y))
    |(deriv a y + b y) * deriv u y|)
  linarith [hf' y hy, h3]

/-- The second-derivative bound of the Kellogg–Tsan estimates, for one value of `ε ≤ 1`, from
the first-derivative bound `|u'| ≤ K₁ (1 + ε⁻¹ e^{-α x/ε})`. -/
private theorem abs_iteratedDeriv_two_le_of_bvpOperator_eq {ε α β M B C₀ K₁ Da Db Df : ℝ}
    {a b f u : ℝ → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 ≤ α) (hαβ : α < β)
    (hac : ContinuousOn a (Icc 0 1))
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (ha' : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ Da)
    (hb' : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ b x ∧ |deriv b x| ≤ Db)
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ Df)
    (hu : ContDiff ℝ 2 u) (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x)
    (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K₁ * (1 + ε⁻¹ * exp (-α * x / ε)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 u x| ≤
      kelloggTsanConstTwo α β M B C₀ K₁ Da Db Df * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hu₀ 0 h01)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 h01)
  have hDa : 0 ≤ Da := (abs_nonneg _).trans (ha' _ hm).2
  have hDb : 0 ≤ Db := (abs_nonneg _).trans (hb' _ hm).2
  have hDf : 0 ≤ Df := (abs_nonneg _).trans (hf' _ hm).2
  have hK₁ : 0 ≤ K₁ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hu₁ 0 h01)) (by positivity)
  have hεinv : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hεI : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hε1
  have hu' (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |deriv u y| ≤ 2 * K₁ * ε⁻¹ := by
    have : exp (-α * y / ε) ≤ 1 := exp_le_one_iff.2 (by
      rw [neg_mul, neg_div]; exact neg_nonpos.2 (by have := hy.1; positivity))
    nlinarith [hu₁ y hy, mul_le_mul_of_nonneg_left this (mul_nonneg hK₁ (by positivity : 0 ≤ ε⁻¹))]
  obtain ⟨ξ, hξ, hwξ⟩ := exists_abs_deriv_le_of_abs_le hε (hasDerivAt_deriv_of_contDiff_two hu)
    (hu' 0 h01) (hu' ε (hεI (right_mem_Icc.2 hε.le)))
  have hQ : 0 ≤ (Da + B) * K₁ := by positivity
  have hP : 0 ≤ Df + Db * C₀ + (Da + B) * K₁ := by positivity
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le hε hα hαβ hP hQ hac ha
    (hu.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (fun y hy ↦ hasDerivAt_iteratedDeriv_two_of_bvpOperator_eventuallyEq hε.ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hL) (ha' y hy).1 (hb' y hy).1 (hf' y hy).1
      (hu.differentiable two_ne_zero y) (hasDerivAt_deriv_of_contDiff_two hu y).differentiableAt)
    (fun y hy ↦ abs_mul_deriv_iteratedDeriv_two_add_mul_le hε hb (fun x hx ↦ (ha' x hx).2)
      (fun x hx ↦ (hb' x hx).2) (fun x hx ↦ (hf' x hx).2) hu₀ hu₁ hy)
    (hεI (Ioo_subset_Icc_self hξ)) hξ.2.le hx
  refine hlay.trans ?_
  have hε2 : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
  rw [kelloggTsanConstTwo]
  set p := (Df + Db * C₀ + (Da + B) * K₁) / β
  have hp : 0 ≤ p := div_nonneg hP hβ.le
  have hq : 0 ≤ (Da + B) * K₁ / (β - α) := div_nonneg hQ (sub_pos.2 hαβ).le
  calc p + exp (M + α) * (|iteratedDeriv 2 u ξ| + p + (Da + B) * K₁ / (ε * (β - α))) *
        exp (-α * x / ε)
      ≤ p + exp (M + α) * (4 * K₁ * ε⁻¹ ^ 2 + p * ε⁻¹ ^ 2 +
          (Da + B) * K₁ / (β - α) * ε⁻¹ ^ 2) * exp (-α * x / ε) := by
        gcongr
        · exact hwξ.trans_eq (by ring)
        · exact le_mul_of_one_le_right hp (hεinv.trans hε2)
        · rw [mul_comm ε, ← div_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hε2 hq
    _ = p + exp (M + α) * (4 * K₁ + p + (Da + B) * K₁ / (β - α)) *
          (ε⁻¹ ^ 2 * exp (-α * x / ε)) := by ring
    _ ≤ _ := by
        have hY : 0 ≤ ε⁻¹ ^ 2 * exp (-α * x / ε) := by positivity
        have hS : 0 ≤ exp (M + α) * (4 * K₁ + p + (Da + B) * K₁ / (β - α)) := by positivity
        linarith [mul_nonneg hp hY]

/-- A `C¹` function on `[0, 1]` and its derivative on `(0, 1)` are bounded by one constant. -/
private theorem exists_abs_le_and_abs_deriv_le {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    ∃ C, (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ C) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g x ∧ |deriv g x| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl)
  refine ⟨max C₁ C₂, fun x hx ↦ (hC₁ x hx).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hnhds := Icc_mem_nhds hx.1 hx.2
  refine ⟨(hg.contDiffAt hnhds).differentiableAt one_ne_zero, ?_⟩
  rw [← derivWithin_of_mem_nhds hnhds]
  exact (hC₂ x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)

/-- The Kellogg–Tsan bounds for solutions that are `C²` on the whole line. -/
private theorem exists_forall_abs_deriv_le_of_contDiff {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContDiffOn ℝ 1 a (Icc 0 1)) (hb : ContDiffOn ℝ 1 b (Icc 0 1))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContDiff ℝ 2 u →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDeriv 2 u x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨M, haM, ha'⟩ := exists_abs_le_and_abs_deriv_le ha
  obtain ⟨B, hbB, hb'⟩ := exists_abs_le_and_abs_deriv_le hb
  obtain ⟨F, hfF, hf'⟩ := exists_abs_le_and_abs_deriv_le hf
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    ha.continuousOn
  set β := a x₀
  have hαβ : α < β := haα x₀ hx₀
  have hβ : 0 < β := hα.trans_lt hαβ
  have haβM (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : a x ∈ Icc β M :=
    ⟨hmin (Ioo_subset_Icc_self hx), (le_abs_self _).trans (haM x (Ioo_subset_Icc_self hx))⟩
  set C₀ := exp ((B + 1) / β * (1 - 0)) * (max |A₀| |A₁| + 2 * F)
  set K₁ := kelloggTsanConstOne α β M B F C₀
  set K₂ := kelloggTsanConstTwo α β M B C₀ K₁ M B F
  refine ⟨max K₁ K₂, min 1 (β ^ 2 / (2 * (B + 1) ^ 2)), lt_min one_pos (by positivity), ?_⟩
  intro ε hε u hu hL hu0 hu1 x hx
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hu₀ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |u y| ≤ C₀ := by
    have := abs_le_of_convection_of_small zero_lt_one hε0 hβ (fun y hy ↦ (haβM y hy).1) hB
      (fun y hy ↦ (le_abs_self _).trans (hbB y (Ioo_subset_Icc_self hy)))
      (hε.2.le.trans (min_le_right _ _)) hu.continuous.continuousOn (fun y _ ↦ hu.contDiffAt)
      (fun y hy ↦ (hL y hy).symm ▸ hfF y (Ioo_subset_Icc_self hy)) y hy
    rwa [hu0, hu1] at this
  have h₁ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) := abs_deriv_le_of_bvpOperator_eq hε0 hε1 hα hαβ
    ha.continuousOn haβM hbB hfF hu hL hu₀ hy
  have h₂ := abs_iteratedDeriv_two_le_of_bvpOperator_eq hε0 hε1 hα hαβ
    ha.continuousOn haβM hbB ha' hb' hf' hu hL hu₀ h₁ hx
  exact ⟨(h₁ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- **The Kellogg–Tsan bounds.** Let `a`, `b`, `f` be `C¹` on `[0, 1]` with `a > α ≥ 0` there.
There are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every `u`, `C²` on `[0, 1]`, with
`ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀` and `u 1 = A₁` satisfies
`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`. The
derivatives are taken within `[0, 1]`, so they are one-sided at the endpoints. -/
theorem abs_derivWithin_le_kelloggTsan {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContDiffOn ℝ 1 a (Icc 0 1)) (hb : ContDiffOn ℝ 1 b (Icc 0 1))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1,
        |derivWithin u (Icc 0 1) x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDerivWithin 2 u (Icc 0 1) x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨K, ε₀, hε₀, h⟩ := exists_forall_abs_deriv_le_of_contDiff (A₀ := A₀) (A₁ := A₁) hα ha hb
    hf haα
  refine ⟨K, ε₀, hε₀, fun ε hε u hu hL hu0 hu1 x hx ↦ ?_⟩
  -- Apply the bounds to a `C²` extension `g` of `u`.
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_Icc (n := 2) u hu
  have hg0 := hgu (left_mem_Icc.2 zero_le_one)
  have hg1 := hgu (right_mem_Icc.2 zero_le_one)
  have hLg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : bvpOperator ε a b g y = f y := by
    have hev := hgu.eventuallyEq_of_mem (Icc_mem_nhds hy.1 hy.2)
    rw [← hL y hy, bvpOperator_def, bvpOperator_def, hev.iteratedDeriv_eq, hev.deriv_eq,
      hev.eq_of_nhds]
  rw [← derivWithin_congr hgu (hgu hx), ← iteratedDerivWithin_congr hgu hx,
    (hg.differentiable two_ne_zero x).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hg.contDiffAt hx]
  exact h ε hε g hg hLg (hg0.trans hu0) (hg1.trans hu1) x hx

/-- **The Kellogg–Tsan bounds**, for solutions that are `C²` at every point of `[0, 1]`, with the
derivatives `u'` and `u''` on the line in place of those within `[0, 1]`. -/
theorem abs_deriv_le_kelloggTsan {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContDiffOn ℝ 1 a (Icc 0 1)) (hb : ContDiffOn ℝ 1 b (Icc 0 1))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDeriv 2 u x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨K, ε₀, hε₀, h⟩ := abs_derivWithin_le_kelloggTsan (A₀ := A₀) (A₁ := A₁) hα ha hb hf haα
  refine ⟨K, ε₀, hε₀, fun ε hε u hu hL hu0 hu1 x hx ↦ ?_⟩
  have hx' := h ε hε u (fun y hy ↦ (hu y hy).contDiffWithinAt) hL hu0 hu1 x hx
  rwa [((hu x hx).differentiableAt two_ne_zero).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one (hu x hx) hx] at hx'

end TauCeti
