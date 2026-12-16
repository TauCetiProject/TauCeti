/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.Taylor.Integrable
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Higher derivatives of the Gaussian Stein solution

If the derivative of order `n = k + 1` of a test function `h` takes values in `[a, b]`, then
the derivative of order `n + 1` of its Stein solution `f` is bounded in absolute value by
`b - a`. This is Theorem 1.1 of F. Daly, *Upper bounds for Stein-type operators*,
Electronic Journal of Probability 13 (2008), 566–587.

We give a proof by Taylor expansion and Rolle's theorem. Fix `w` and let `P` be the Taylor
polynomial of `f` of order `n` at `w`. The weighted error `(f(t) - P(t)) exp(-t²/2)` vanishes
at `w` and tends to zero at both ends of the line. At a stationary point `t ≠ w`, the Stein
equation and Taylor's theorem for `h` give, for some `y` between `w` and `t`,

  `h⁽ⁿ⁾(y) + t f⁽ⁿ⁾(w) + n f⁽ⁿ⁻¹⁾(w) = 0`.

There is such a point on each side of `w`. The affine function of `t` given by the last two
terms therefore takes a value in `[-b, -a]` at `w`. By the differentiated Stein equation
this value is `f⁽ⁿ⁺¹⁾(w) - h⁽ⁿ⁾(w)`. In fact Darboux's theorem shows that its negative
belongs to the range of `h⁽ⁿ⁾` even without the bounds on `h⁽ⁿ⁾`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Nat

namespace TauCeti.Probability

variable {h : ℝ → ℝ} {k : ℕ}

/-- **The differentiated Stein equation.** For an integrable test function with `k + 1`
derivatives, its Stein solution has `k + 2` derivatives, with the recurrence
`f⁽ᵏ⁺²⁾(w) = w f⁽ᵏ⁺¹⁾(w) + (k + 1) f⁽ᵏ⁾(w) + h⁽ᵏ⁺¹⁾(w)`. -/
theorem hasDerivAt_iteratedDeriv_steinSolution (hi : Integrable h (gaussianReal 0 1))
    (hd : ∀ m ≤ k, Differentiable ℝ (iteratedDeriv m h)) (w : ℝ) :
    HasDerivAt (iteratedDeriv (k + 1) (steinSolution h))
      (w * iteratedDeriv (k + 1) (steinSolution h) w +
        (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w + iteratedDeriv (k + 1) h w) w := by
  have dh : Differentiable ℝ h := by simpa using hd 0 (Nat.zero_le _)
  have df := differentiable_steinSolution hi dh.continuous
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    cases k with
    | zero =>
      have he : deriv (steinSolution h) =
          fun t ↦ t * steinSolution h t + h t - ∫ x, h x ∂gaussianReal 0 1 :=
        funext fun _ ↦ deriv_steinSolution hi dh.continuous.continuousAt
      simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul]
      rw [he]
      convert (((hasDerivAt_id' w).mul (df w).hasDerivAt).add
        (dh w).hasDerivAt).sub_const (∫ x, h x ∂gaussianReal 0 1) using 1
      rw [he]
      ring
    | succ j =>
      have prev := ih j (by omega) (fun m hm ↦ hd m (by omega))
      have dj : DifferentiableAt ℝ (iteratedDeriv j (steinSolution h)) w := by
        cases j with
        | zero => simpa using df w
        | succ i =>
          exact (ih i (by omega) (fun m hm ↦ hd m (by omega)) w).differentiableAt
      have he : iteratedDeriv (j + 2) (steinSolution h) = fun t ↦
          t * iteratedDeriv (j + 1) (steinSolution h) t +
            (j + 1 : ℝ) * iteratedDeriv j (steinSolution h) t + iteratedDeriv (j + 1) h t := by
        rw [iteratedDeriv_succ]
        exact funext fun t ↦ (prev t).deriv
      rw [he]
      convert (((hasDerivAt_id' w).mul (prev w)).add (dj.hasDerivAt.const_mul (j + 1 : ℝ))).add
        (hd (j + 1) le_rfl w).hasDerivAt using 1
      simp only [← iteratedDeriv_succ, Nat.cast_succ]
      ring

-- Applying the Stein operator to the Taylor polynomial leaves just two terms of
-- degrees above k. Keep their common factor to pair with the Lagrange remainder.
private theorem steinSolution_taylor_sub_mul (hi : Integrable h (gaussianReal 0 1))
    (hc : ContDiff ℝ k h) (w t : ℝ) :
    taylorWithinEval (deriv (steinSolution h)) k univ w t -
        t * taylorWithinEval (steinSolution h) (k + 1) univ w t =
      taylorWithinEval h k univ w t - (∫ x, h x ∂gaussianReal 0 1) -
        (t - w) ^ (k + 1) / (k + 1)! *
          (t * iteratedDeriv (k + 1) (steinSolution h) w +
            (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w) := by
  induction k with
  | zero =>
    simp [deriv_steinSolution hi hc.continuous.continuousAt]
    ring
  | succ k ih =>
    have he := (hasDerivAt_iteratedDeriv_steinSolution hi (k := k)
      (fun m hm ↦ (contDiff_nat_iff_iteratedDeriv.1 hc).2 m (by omega)) w).deriv
    rw [← iteratedDeriv_succ] at he
    have prev := ih (hc.of_le (by norm_cast; omega))
    rw [taylorWithinEval_succ, taylorWithinEval_succ (steinSolution h) (k + 1),
      taylorWithinEval_succ h]
    simp only [iteratedDerivWithin_univ, ← iteratedDeriv_succ', he]
    simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at prev ⊢
    field_simp at prev ⊢
    linear_combination (k + 1 + 1 : ℝ) * prev

/-- The Stein solution times the Gaussian weight tends to zero at both ends of the line. -/
theorem tendsto_steinSolution_mul_exp_neg_sq_div_two (hi : Integrable h (gaussianReal 0 1)) :
    Tendsto (fun x ↦ steinSolution h x * exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · simp_rw [steinSolution_def, mul_right_comm (exp _) _ (exp _), ← exp_add,
      add_neg_cancel, exp_zero, one_mul]
    exact tendsto_integral_Iic_zero tendsto_id
  · simp_rw [steinSolution_eq_neg_integral_Ioi hi, neg_mul, mul_right_comm (exp _) _ (exp _),
      ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [← neg_zero]
    exact (tendsto_integral_Ioi_zero tendsto_id).neg

private theorem tendsto_steinSolution_sub_taylor_mul_exp (hi : Integrable h (gaussianReal 0 1))
    (w : ℝ) (n : ℕ) :
    Tendsto (fun t ↦ (steinSolution h t - taylorWithinEval (steinSolution h) n univ w t) *
      exp (-(t ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  have hw : (fun _ : ℝ ↦ w) =o[cocompact ℝ] id :=
    isLittleO_const_left.2 (.inr tendsto_norm_cocompact_atTop)
  have hpow (i : ℕ) : Tendsto (fun t : ℝ ↦ (t - w) ^ i * exp (-(t ^ 2 / 2)))
      (cocompact ℝ) (𝓝 0) := by
    have hsub : (fun t : ℝ ↦ t - w) =O[cocompact ℝ] id :=
      (isBigO_refl ..).sub hw.isBigO
    refine ((hsub.pow i).mul (isBigO_refl ..)).trans_tendsto ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [id_eq, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      Real.rpow_natCast, neg_mul, ← div_eq_inv_mul] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (inv_pos.mpr two_pos) i
  have hp : Tendsto (fun t ↦ taylorWithinEval (steinSolution h) n univ w t * exp (-(t ^ 2 / 2)))
      (cocompact ℝ) (𝓝 0) := by
    simp only [taylor_within_apply, smul_eq_mul, Finset.sum_mul]
    rw [← Finset.sum_const_zero (s := Finset.range (n + 1)) (M := ℝ)]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simpa only [mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using
      ((hpow i).const_mul (i ! : ℝ)⁻¹).mul_const
        (iteratedDerivWithin i (steinSolution h) univ w)
  simpa only [sub_mul, sub_zero] using (tendsto_steinSolution_mul_exp_neg_sq_div_two hi).sub hp

-- At a stationary point of the weighted error the Taylor remainder of h cancels the
-- two highest terms of the polynomial identity.
private theorem exists_steinSolution_taylor_eq_zero (hi : Integrable h (gaussianReal 0 1))
    (hc : ContDiff ℝ k h) (w : ℝ) {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty)
    (hb : frontier s = {w}) :
    ∃ t ∈ s, h t - taylorWithinEval h k univ w t +
      (t - w) ^ (k + 1) / (k + 1)! * (t * iteratedDeriv (k + 1) (steinSolution h) w +
        (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w) = 0 := by
  let F := fun t ↦ (steinSolution h t - taylorWithinEval (steinSolution h) (k + 1) univ w t) *
    exp (-(t ^ 2 / 2))
  let G := fun t ↦ h t - taylorWithinEval h k univ w t +
    (t - w) ^ (k + 1) / (k + 1)! * (t * iteratedDeriv (k + 1) (steinSolution h) w +
      (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w)
  have hd (t : ℝ) : HasDerivAt F (G t * exp (-(t ^ 2 / 2))) t := by
    have hp := hasDerivAt_taylorWithinEval_succ (x₀ := w) (x := t) (s := univ)
      (steinSolution h) k
    rw [derivWithin_univ] at hp
    apply (((hasDerivAt_steinSolution hi hc.continuous.continuousAt).sub hp).mul
      (hasDerivAt_exp_neg_sq_div_two t)).congr_deriv
    simp only [Pi.sub_apply, G]
    linear_combination -exp (-(t ^ 2 / 2)) * steinSolution_taylor_sub_mul hi hc w t
  have hbd : ∀ x ∈ frontier s, F x = 0 := by simp [hb, F, taylorWithinEval_self]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero_of_tendsto_cocompact hs hne
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) hbd
    ((tendsto_steinSolution_sub_taylor_mul_exp hi w (k + 1)).mono_left inf_le_left)
    (f' := fun t ↦ G t * exp (-(t ^ 2 / 2))) (fun x _ ↦ hd x)
  exact ⟨t, ht, (mul_eq_zero.mp he).resolve_right (exp_ne_zero _)⟩

/-- **Mean value formula for higher Stein derivatives.** For an integrable test function
with `k + 1` derivatives, `f⁽ᵏ⁺²⁾(w)` is the difference of the values of `h⁽ᵏ⁺¹⁾` at `w`
and at another (possibly equal) point. No bound on the highest derivative is needed. -/
theorem iteratedDeriv_sub_iteratedDeriv_steinSolution_mem_range
    (hi : Integrable h (gaussianReal 0 1))
    (hd : ∀ m ≤ k, Differentiable ℝ (iteratedDeriv m h)) (w : ℝ) :
    iteratedDeriv (k + 1) h w - iteratedDeriv (k + 2) (steinSolution h) w ∈
      range (iteratedDeriv (k + 1) h) := by
  have hc : ContDiff ℝ k h := contDiff_nat_iff_iteratedDeriv.2
    ⟨fun m hm ↦ (hd m hm).continuous, fun m hm ↦ hd m hm.le⟩
  let L := fun t ↦ -(t * iteratedDeriv (k + 1) (steinSolution h) w +
    (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w)
  have side {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hb : frontier s = {w}) :
      ∃ t ∈ s, L t ∈ range (iteratedDeriv (k + 1) h) := by
    obtain ⟨t, ht, he⟩ := exists_steinSolution_taylor_eq_zero hi hc w hs hne hb
    have hwt : w ≠ t := by
      have hmem : w ∈ frontier s := by simp [hb]
      exact Set.disjoint_iff_forall_ne.mp (disjoint_frontier_iff_isOpen.mpr hs) hmem ht
    obtain ⟨y, -, hy⟩ := exists_sub_taylorWithinEval_eq_iteratedDeriv_mul hwt
      (fun _ _ ↦ hc.contDiffAt) (hd k le_rfl).differentiableOn
    refine ⟨t, ht, y, ?_⟩
    rw [hy] at he
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero (k + 1) (sub_ne_zero.mpr hwt.symm))
      (by positivity : ((k + 1)! : ℝ) ≠ 0))
    dsimp only [L]
    linear_combination he
  obtain ⟨l, hl, hL⟩ := side isOpen_Iio nonempty_Iio frontier_Iio
  obtain ⟨r, hr, hR⟩ := side isOpen_Ioi nonempty_Ioi frontier_Ioi
  -- Darboux's theorem applies even if the last derivative is discontinuous.
  have hc' : OrdConnected (range (iteratedDeriv (k + 1) h)) := by
    rw [iteratedDeriv_succ, ← image_univ]
    exact ordConnected_univ.image_deriv fun t _ ↦ hd k le_rfl t
  have he := (hasDerivAt_iteratedDeriv_steinSolution hi hd w).deriv
  rw [← iteratedDeriv_succ] at he
  have hw : w ∈ uIcc l r := mem_uIcc_of_le (mem_Iio.mp hl).le (mem_Ioi.mp hr).le
  have hmid : L w ∈ uIcc (L l) (L r) := by
    dsimp only [L]
    rw [← image_neg_uIcc, ← image_add_const_uIcc, ← image_mul_const_uIcc]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hw))
  rw [he, sub_add_cancel_right]
  exact hc'.uIcc_subset hL hR hmid

/-- **Daly's bound for smooth test functions** (Theorem 1.1). If `h` is `k + 1` times
differentiable with its highest derivative in `[a, b]`, the derivative of order `k + 2`
of its Stein solution is bounded in absolute value by `b - a`. -/
theorem abs_iteratedDeriv_steinSolution_le {a b : ℝ}
    (hd : ∀ m ≤ k, Differentiable ℝ (iteratedDeriv m h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    |iteratedDeriv (k + 2) (steinSolution h) w| ≤ b - a := by
  have hi : Integrable h (gaussianReal 0 1) := by
    have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) (k + 1 : ℕ) (by simp)
    refine hm.integrable_comp_of_abs_iteratedDeriv_le hd (M := max (-a) b) ?_
    intro x
    exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans (hab x).1,
      (hab x).2.trans (le_max_right _ _)⟩
  obtain ⟨y, hy⟩ := iteratedDeriv_sub_iteratedDeriv_steinSolution_mem_range hi hd w
  exact abs_le.mpr ⟨by linarith [(hab w).1, (hab y).2], by linarith [(hab w).2, (hab y).1]⟩

end TauCeti.Probability
