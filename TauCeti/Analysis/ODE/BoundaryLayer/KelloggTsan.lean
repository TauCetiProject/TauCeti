/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.BoundaryLayer.FirstOrder
import TauCeti.Analysis.ODE.SecondOrder.Comparison

/-!
# The Kellogg–Tsan derivative bounds

For `ε > 0` consider `ε u'' + a u' + b u = f` on `(0, 1)` (`TauCeti.bvpOperator`) with
`a > α ≥ 0` on `[0, 1]`. A solution may then have a boundary layer at `x = 0`, and the estimates
below control it. For data `a`, `b`, `f` continuous on `[0, 1]` and differentiable on `(0, 1)`
with bounded derivatives (for instance of class `C¹` on `[0, 1]`) there are `K` and `ε₀ > 0` such
that for `0 < ε < ε₀` every solution `u` that is `C²` on `[0, 1]`, satisfies the equation on
`(0, 1)` and has prescribed boundary values `u 0 = A₀`, `u 1 = A₁` satisfies

`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`.

The constants depend on `α`, `A₀`, `A₁` and the data, but not on `ε` or `u`; `b` may have either
sign. The proof follows Roos, Stynes and Tobiska. The stability estimate
`TauCeti.abs_le_of_convection_of_small` bounds `u` for small `ε`. The first-order equation
`ε w' + a w = f - b u` for `w = u'` is then estimated by the first-order layer estimate
(`TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`) from a base point `ξ ∈ (0, ε)` given by the mean
value theorem (`TauCeti.exists_abs_deriv_le_of_abs_le`), where `|u'(ξ)| ≤ 2 sup |u| / ε`. For
`u''` the equation is differentiated once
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

/-- The first-order layer estimate rescaled to the form `K (1 + κ e)`, with `e` the layer function:
the layer multiplier `κ` dominates `1` and `ε⁻¹`, and the value `W` at the base point is at most
`W₀ κ`. -/
private theorem le_mul_one_add_mul_of_le {ε α β E P Q W W₀ κ y e : ℝ} (hβ : 0 < β) (hαβ : α < β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (he : 0 ≤ e) (hW₀ : 0 ≤ W₀) (hκ : 1 ≤ κ) (hεκ : ε⁻¹ ≤ κ)
    (hW : W ≤ W₀ * κ) (h : y ≤ P / β + E * (W + P / β + Q / (ε * (β - α))) * e) :
    y ≤ (P / β + E * (W₀ + P / β + Q / (β - α))) * (1 + κ * e) := by
  have hp : 0 ≤ P / β := div_nonneg hP hβ.le
  have hq : 0 ≤ Q / (β - α) := div_nonneg hQ (sub_pos.2 hαβ).le
  have hS : 0 ≤ W₀ + P / β + Q / (β - α) := by positivity
  have h1 : W + P / β + Q / (ε * (β - α)) ≤ (W₀ + P / β + Q / (β - α)) * κ := by
    rw [mul_comm ε, ← div_div, div_eq_mul_inv (Q / (β - α))]
    nlinarith [mul_le_mul_of_nonneg_left hεκ hq, le_mul_of_one_le_right hp hκ]
  calc y ≤ P / β + E * ((W₀ + P / β + Q / (β - α)) * κ) * e := h.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_nonneg hp (mul_nonneg (zero_le_one.trans hκ) he), mul_nonneg hE hS]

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
  have hu₂ (y : ℝ) : HasDerivAt (deriv u) (iteratedDeriv 2 u y) y :=
    (hu.contDiffOn.hasDerivAt_and_hasDerivAt_deriv isOpen_univ (mem_univ y)).2
  obtain ⟨ξ, hξ, hwξ⟩ := exists_abs_deriv_le_of_abs_le hε hu.continuous.continuousOn
    (fun y _ ↦ (hu.differentiable two_ne_zero y).hasDerivAt) (hu₀ 0 h01)
    (hu₀ ε (hεI (right_mem_Icc.2 hε.le)))
  have hP : 0 ≤ F + B * C₀ := by positivity
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le (Q := 0) hε hα hαβ hP le_rfl
    (hac.mono Ioo_subset_Icc_self) (hac.intervalIntegrable_of_Icc zero_le_one) ha
    (w := deriv u) (w' := iteratedDeriv 2 u) (fun y _ ↦ (hu₂ y).continuousAt.continuousWithinAt)
    (fun y _ ↦ hu₂ y)
    (fun y hy ↦ by
      have hy' := Ioo_subset_Icc_self hy
      have heq : ε * iteratedDeriv 2 u y + a y * deriv u y = f y - b y * u y := by
        rw [← hL y hy, bvpOperator_def, add_sub_cancel_right]
      simp only [heq, zero_mul, add_zero]
      refine (abs_sub _ _).trans (add_le_add (hf y hy') ?_)
      rw [abs_mul]
      exact mul_le_mul (hb y hy') (hu₀ y hy') (abs_nonneg _) hB) (hεI (Ioo_subset_Icc_self hξ))
    hξ.2.le hx
  have h := le_mul_one_add_mul_of_le hβ hαβ hP le_rfl (exp_pos _).le (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ 2 * C₀) (one_le_inv_iff₀.2 ⟨hε, hε1⟩) le_rfl
    (hwξ.trans_eq (by rw [sub_zero, div_eq_mul_inv])) hlay
  rwa [zero_div, add_zero] at h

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
  have hu₂ (y : ℝ) : HasDerivAt (deriv u) (iteratedDeriv 2 u y) y :=
    (hu.contDiffOn.hasDerivAt_and_hasDerivAt_deriv isOpen_univ (mem_univ y)).2
  obtain ⟨ξ, hξ, hwξ⟩ := exists_abs_deriv_le_of_abs_le hε
    (fun y _ ↦ (hu₂ y).continuousAt.continuousWithinAt) (fun y _ ↦ hu₂ y)
    (hu' 0 h01) (hu' ε (hεI (right_mem_Icc.2 hε.le)))
  have hQ : 0 ≤ (Da + B) * K₁ := by positivity
  have hP : 0 ≤ Df + Db * C₀ + (Da + B) * K₁ := by positivity
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le hε hα hαβ hP hQ (hac.mono Ioo_subset_Icc_self)
    (hac.intervalIntegrable_of_Icc zero_le_one) ha
    (hu.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (fun y hy ↦ hasDerivAt_iteratedDeriv_two_of_bvpOperator_eventuallyEq hε.ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hL) (ha' y hy).1 (hb' y hy).1 (hf' y hy).1
      (hu.differentiable two_ne_zero y) (hu₂ y).differentiableAt)
    (fun y hy ↦ abs_mul_deriv_iteratedDeriv_two_add_mul_le hε hb (fun x hx ↦ (ha' x hx).2)
      (fun x hx ↦ (hb' x hx).2) (fun x hx ↦ (hf' x hx).2) hu₀ hu₁ hy)
    (hεI (Ioo_subset_Icc_self hξ)) hξ.2.le hx
  exact le_mul_one_add_mul_of_le hβ hαβ hP hQ (exp_pos _).le (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ 4 * K₁) (by nlinarith) (by nlinarith)
    (hwξ.trans_eq (by rw [sub_zero]; ring)) hlay

/-- The Kellogg–Tsan bounds for solutions that are `C²` on the whole line. -/
private theorem exists_forall_abs_deriv_le_of_contDiff {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (hb' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ b x ∧ |deriv b x| ≤ D)
    (hf' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ D)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContDiff ℝ 2 u →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDeriv 2 u x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨M, haM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  obtain ⟨B, hbB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨F, hfF⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Da, ha'⟩ := ha'
  obtain ⟨Db, hb'⟩ := hb'
  obtain ⟨Df, hf'⟩ := hf'
  simp only [Real.norm_eq_abs] at haM hbB hfF
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) ha
  set β := a x₀
  have hαβ : α < β := haα x₀ hx₀
  have hβ : 0 < β := hα.trans_lt hαβ
  have haβM (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : a x ∈ Icc β M :=
    ⟨hmin (Ioo_subset_Icc_self hx), (le_abs_self _).trans (haM x (Ioo_subset_Icc_self hx))⟩
  set C₀ := exp ((B + 1) / β * (1 - 0)) * (max |A₀| |A₁| + 2 * F)
  set K₁ := kelloggTsanConstOne α β M B F C₀
  set K₂ := kelloggTsanConstTwo α β M B C₀ K₁ Da Db Df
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
    ha haβM hbB hfF hu hL hu₀ hy
  have h₂ := abs_iteratedDeriv_two_le_of_bvpOperator_eq hε0 hε1 hα hαβ
    ha haβM hbB ha' hb' hf' hu hL hu₀ h₁ hx
  exact ⟨(h₁ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- **The Kellogg–Tsan bounds.** Let `a`, `b`, `f` be continuous on `[0, 1]` and differentiable on
`(0, 1)` with bounded derivatives (for instance `C¹` on `[0, 1]`), with `a > α ≥ 0` on `[0, 1]`.
There are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every `u`, `C²` on `[0, 1]`, with
`ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀` and `u 1 = A₁` satisfies
`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`. The
derivatives are taken within `[0, 1]`, so they are one-sided at the endpoints. -/
theorem abs_derivWithin_le_kelloggTsan {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (hb' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ b x ∧ |deriv b x| ≤ D)
    (hf' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ D)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1,
        |derivWithin u (Icc 0 1) x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDerivWithin 2 u (Icc 0 1) x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨K, ε₀, hε₀, h⟩ := exists_forall_abs_deriv_le_of_contDiff (A₀ := A₀) (A₁ := A₁) hα ha hb
    hf ha' hb' hf' haα
  refine ⟨K, ε₀, hε₀, fun ε hε u hu hL hu0 hu1 x hx ↦ ?_⟩
  -- Apply the bounds to a `C²` extension `g` of `u`.
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_Icc (n := 2) u hu
  have hg0 := hgu (left_mem_Icc.2 zero_le_one)
  have hg1 := hgu (right_mem_Icc.2 zero_le_one)
  have hLg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : bvpOperator ε a b g y = f y := by
    rw [← hL y hy]
    exact (hgu.eventuallyEq_of_mem (Icc_mem_nhds hy.1 hy.2)).bvpOperator_eq
  rw [← derivWithin_congr hgu (hgu hx), ← iteratedDerivWithin_congr hgu hx,
    (hg.differentiable two_ne_zero x).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hg.contDiffAt hx]
  exact h ε hε g hg hLg (hg0.trans hu0) (hg1.trans hu1) x hx

/-- **The Kellogg–Tsan bounds**, for solutions that are `C²` at every point of `[0, 1]`, with the
derivatives `u'` and `u''` on the line in place of those within `[0, 1]`. -/
theorem abs_deriv_le_kelloggTsan {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (hb' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ b x ∧ |deriv b x| ≤ D)
    (hf' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ D)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDeriv 2 u x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  obtain ⟨K, ε₀, hε₀, h⟩ := abs_derivWithin_le_kelloggTsan (A₀ := A₀) (A₁ := A₁) hα ha hb hf ha'
    hb' hf' haα
  refine ⟨K, ε₀, hε₀, fun ε hε u hu hL hu0 hu1 x hx ↦ ?_⟩
  have hx' := h ε hε u (fun y hy ↦ (hu y hy).contDiffWithinAt) hL hu0 hu1 x hx
  rwa [((hu x hx).differentiableAt two_ne_zero).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one (hu x hx) hx] at hx'

end TauCeti
