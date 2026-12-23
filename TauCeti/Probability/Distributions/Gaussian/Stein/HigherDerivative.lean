/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# Higher derivatives of the Stein solution

Let `γ = gaussianReal 0 1` and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. This file proves Daly's bound on the higher derivatives of
`f_h` for smooth test functions: if `h, h′, …, h^(k)` are differentiable and `h^(k+1)` takes
values in `[a, b]`, then `f_h^(k+2)(w)` lies in `[h^(k+1)(w) - b, h^(k+1)(w) - a]`, so
`|f_h^(k+2)| ≤ b - a`. These are the bounds on the Stein solution that Taylor expansions of
higher order in Stein's method use.

Our proof uses Taylor expansion and Rolle's theorem. Write `n = k + 1` and `f = f_h`. Fix
`w` and let `P` be the Taylor polynomial of `f` of order `n` at `w`. The weighted error
`(f(t) - P(t)) exp(-t²/2)` vanishes at `w` and tends to zero at both ends of the line.
At a stationary point `t ≠ w`, the Stein equation and Taylor's theorem for `h` give, for some
`y` between `w` and `t`,

  `h⁽ⁿ⁾(y) + t f⁽ⁿ⁾(w) + n f⁽ⁿ⁻¹⁾(w) = 0`.

There is such a point on each side of `w`. The affine function of `t` given by the last two
terms therefore takes a value in `[-b, -a]` at `w`. By the differentiated Stein equation
this value is `f⁽ⁿ⁺¹⁾(w) - h⁽ⁿ⁾(w)`. In fact Darboux's theorem shows that its negative
belongs to the range of `h⁽ⁿ⁾` even without the bounds on `h⁽ⁿ⁾`.

## Main results

* `TauCeti.Probability.hasDerivAt_iteratedDeriv_succ_steinSolution`: if `h` is integrable against
  `γ` and `h, …, h^(k)` are differentiable, then `f_h^(k+1)` has derivative
  `w f_h^(k+1)(w) + (k + 1) f_h^(k)(w) + h^(k+1)(w)`.
* `TauCeti.Probability.iteratedDeriv_sub_iteratedDeriv_steinSolution_mem_range`: under the same
  assumptions, `h^(k+1)(w) - f_h^(k+2)(w)` belongs to the range of `h^(k+1)`.
* `TauCeti.Probability.iteratedDeriv_steinSolution_mem_Icc`: if moreover `h^(k+1)` takes values in
  `[a, b]`, then `h^(k+1)(w) - b ≤ f_h^(k+2)(w) ≤ h^(k+1)(w) - a`.
* `TauCeti.Probability.abs_iteratedDeriv_steinSolution_le`: under the same hypotheses,
  `|f_h^(k+2)(w)| ≤ b - a`.
* `TauCeti.Probability.abs_iteratedDeriv_steinSolution_le_of_contDiff`: the same bound for a
  `C^(k+1)` test function `h`.

## References

* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, Theorem 1.1.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Lemma 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Nat

namespace TauCeti.Probability

/-! ### The recursion for the iterated derivatives of the Stein solution -/

private theorem hasDerivAt_iteratedDeriv_succ_steinSolution_aux {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (n : ℕ)
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) :
    Differentiable ℝ (iteratedDeriv n (steinSolution h)) ∧ ∀ w,
      HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
        (w * iteratedDeriv (n + 1) (steinSolution h) w +
          (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w) w := by
  induction n with
  | zero =>
    have hdh : Differentiable ℝ h := by simpa using hd 0 le_rfl
    have hf w := hasDerivAt_steinSolution hh (hdh w).continuousAt
    have hderiv : iteratedDeriv 1 (steinSolution h) =
        fun w => w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1 := by
      ext w
      rw [iteratedDeriv_one, (hf w).deriv]
    refine ⟨by rw [iteratedDeriv_zero]; exact fun w => (hf w).differentiableAt, fun w => ?_⟩
    refine ((((hasDerivAt_id' w).mul (hf w)).add (hdh w).hasDerivAt).sub_const
      (∫ x, h x ∂gaussianReal 0 1) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [hderiv])).congr_deriv ?_
    rw [hderiv, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero]
    ring
  | succ n ih =>
    obtain ⟨hdiff, ih⟩ := ih fun j hj => hd j (hj.trans n.le_succ)
    refine ⟨fun w => (ih w).differentiableAt, fun w => ?_⟩
    have hderiv : iteratedDeriv (n + 1 + 1) (steinSolution h) = fun w =>
        w * iteratedDeriv (n + 1) (steinSolution h) w +
          (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w := by
      ext w
      rw [iteratedDeriv_succ, (ih w).deriv]
    have hF : HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
        (iteratedDeriv (n + 1 + 1) (steinSolution h) w) w := by
      rw [hderiv]
      exact ih w
    have hn : HasDerivAt (iteratedDeriv n (steinSolution h))
        (iteratedDeriv (n + 1) (steinSolution h) w) w := by
      rw [iteratedDeriv_succ]
      exact (hdiff w).hasDerivAt
    have hH : HasDerivAt (iteratedDeriv (n + 1) h) (iteratedDeriv (n + 1 + 1) h w) w := by
      rw [iteratedDeriv_succ (n := n + 1)]
      exact (hd (n + 1) le_rfl w).hasDerivAt
    refine ((((hasDerivAt_id' w).mul hF).add (hn.const_mul ((n : ℝ) + 1))).add hH
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [hderiv])).congr_deriv
      ?_
    push_cast
    ring

/-- **The differentiated Stein equation.** If `h` is integrable against the standard normal law
and `h, h′, …, h^(n)` are differentiable, then `f_h^(n+1)` is differentiable with
`f_h^(n+2)(w) = w f_h^(n+1)(w) + (n + 1) f_h^(n)(w) + h^(n+1)(w)`. -/
theorem hasDerivAt_iteratedDeriv_succ_steinSolution {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {n : ℕ}
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) (w : ℝ) :
    HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
      (w * iteratedDeriv (n + 1) (steinSolution h) w +
        (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w) w :=
  (hasDerivAt_iteratedDeriv_succ_steinSolution_aux hh n hd).2 w

private theorem iteratedDeriv_add_two_steinSolution {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {n : ℕ}
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) (w : ℝ) :
    iteratedDeriv (n + 2) (steinSolution h) w =
      w * iteratedDeriv (n + 1) (steinSolution h) w +
        (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_succ_steinSolution hh hd w).deriv

/-! ### A mean value formula for higher derivatives -/

variable {h : ℝ → ℝ} {k : ℕ}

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
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_zero, iteratedDeriv_one, deriv_steinSolution hi hc.continuous.continuousAt,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, smul_eq_mul,
      zero_add, pow_one, inv_one, one_mul, div_one]
    ring
  | succ k ih =>
    have he := iteratedDeriv_add_two_steinSolution hi (n := k)
      (fun m hm ↦ (contDiff_nat_iff_iteratedDeriv.1 hc).2 m (by omega)) w
    have prev := ih (hc.of_le (by norm_cast; omega))
    rw [taylorWithinEval_succ, taylorWithinEval_succ (steinSolution h) (k + 1),
      taylorWithinEval_succ h]
    simp only [iteratedDerivWithin_univ, ← iteratedDeriv_succ', he]
    simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at prev ⊢
    linear_combination (norm := (field_simp; ring)) prev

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
    convert ((hpow i).const_mul (i ! : ℝ)⁻¹).mul_const
      (iteratedDerivWithin i (steinSolution h) univ w) using 2 <;> ring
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
  have hc : ContDiff ℝ k h :=
    contDiff_of_differentiable_iteratedDeriv fun m hm ↦ hd m (mod_cast hm)
  let L := fun t ↦ -(t * iteratedDeriv (k + 1) (steinSolution h) w +
    (k + 1 : ℝ) * iteratedDeriv k (steinSolution h) w)
  have side {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hb : frontier s = {w}) :
      ∃ t ∈ s, L t ∈ range (iteratedDeriv (k + 1) h) := by
    obtain ⟨t, ht, he⟩ := exists_steinSolution_taylor_eq_zero hi hc w hs hne hb
    have hwt : w ≠ t := by
      have hmem : w ∈ frontier s := by simp [hb]
      exact Set.disjoint_iff_forall_ne.mp (disjoint_frontier_iff_isOpen.mpr hs) hmem ht
    obtain ⟨y, -, hy⟩ := exists_sub_taylorWithinEval_univ_eq_iteratedDeriv_mul hwt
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
  have hw : w ∈ uIcc l r := mem_uIcc_of_le (mem_Iio.mp hl).le (mem_Ioi.mp hr).le
  have hmid : L w ∈ uIcc (L l) (L r) := by
    dsimp only [L]
    rw [← image_neg_uIcc, ← image_add_const_uIcc, ← image_mul_const_uIcc]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hw))
  rw [iteratedDeriv_add_two_steinSolution hi hd w, sub_add_cancel_right]
  exact hc'.uIcc_subset hL hR hmid

/-! ### Daly's bound -/

/-- **The higher derivatives of the Stein solution.** If `h, h′, …, h^(k)` are differentiable and
`h^(k+1)` takes values in `[a, b]`, then
`h^(k+1)(w) - b ≤ f_h^(k+2)(w) ≤ h^(k+1)(w) - a` for every `w`. See Daly, Theorem 1.1. -/
theorem iteratedDeriv_steinSolution_mem_Icc {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    iteratedDeriv (k + 2) (steinSolution h) w ∈
      Icc (iteratedDeriv (k + 1) h w - b) (iteratedDeriv (k + 1) h w - a) := by
  have hh : Integrable h (gaussianReal 0 1) :=
    IsGaussian.integrable_of_iteratedDeriv_mem_Icc hd hab
  obtain ⟨y, hy⟩ := iteratedDeriv_sub_iteratedDeriv_steinSolution_mem_range hh hd w
  exact ⟨by linarith [(hab y).2], by linarith [(hab y).1]⟩

/-- **Daly's bound on the higher derivatives of the Stein solution.** If `h, h′, …, h^(k)` are
differentiable and `h^(k+1)` takes values in `[a, b]`, then `|f_h^(k+2)(w)| ≤ b - a` for every
`w`; in particular `|f_h^(k+2)| ≤ 2 sup |h^(k+1)|`. See Daly, Theorem 1.1, and, for `k = 0`,
Ross, Lemma 2.5. -/
theorem abs_iteratedDeriv_steinSolution_le {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    |iteratedDeriv (k + 2) (steinSolution h) w| ≤ b - a := by
  have h₁ := iteratedDeriv_steinSolution_mem_Icc hd hab w
  have h₂ := hab w
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

/-- **Daly's bound for a `C^(k+1)` test function.** If `h` is `C^(k+1)` and `h^(k+1)` takes values
in `[a, b]`, then `|f_h^(k+2)(w)| ≤ b - a` for every `w`. -/
theorem abs_iteratedDeriv_steinSolution_le_of_contDiff {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hh : ContDiff ℝ (k + 1) h) (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    |iteratedDeriv (k + 2) (steinSolution h) w| ≤ b - a :=
  abs_iteratedDeriv_steinSolution_le
    (fun j hj => hh.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj)) hab w

end TauCeti.Probability
