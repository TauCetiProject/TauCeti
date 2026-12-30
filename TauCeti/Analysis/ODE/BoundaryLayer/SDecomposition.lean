/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.Calculus.ContDiff.CompactBound
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.ODE.BoundaryLayer.OuterExpansion
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.SecondOrder.Comparison
import TauCeti.Analysis.ODE.SecondOrder.Existence
import TauCeti.Topology.Order.OpenInterval

/-!
# The S-decomposition of a convection–diffusion boundary value problem

For small `ε > 0` consider `ε u'' + a u' + b u = f` on `(0, 1)` (`TauCeti.bvpOperator`) with
`u 0 = A₀`, `u 1 = A₁`, smooth data and `a > α ≥ 0` on `[0, 1]`. The solution is the sum of a
*smooth part* `S`, all of whose derivatives up to a prescribed order `q` are bounded uniformly in
`ε`, and a *layer part* `E`, whose `l`-th derivative is at most `K ε⁻ˡ e^{-α x/ε}`. Here `S` solves
the inhomogeneous and `E` the homogeneous equation, not only up to a small residual but exactly,
and on all of `ℝ`. Such a decomposition is the usual starting point for the error analysis of
layer-adapted numerical methods. The coefficient `b` may have either sign.

## Main results

* `TauCeti.exists_sDecomposition`: the decomposition `u = S + E` on `[0, 1]`, with its bounds for
  the derivatives up to order `q`.
* `TauCeti.abs_iteratedDerivWithin_le_kelloggTsan`: consequently
  `|u⁽ˡ⁾ x| ≤ K (1 + ε⁻ˡ e^{-α x/ε})` on `[0, 1]` for `l ≤ q`. For data of lower regularity and
  `l ≤ 2` see `TauCeti.abs_derivWithin_le_kelloggTsan`.

The constants depend on the data, on `α` and on `q`, but not on `ε` or `u`.

## Proof

* If `w` and the derivatives of `F = ε w'' + a w' + b w` are bounded by `M e^{-α x/ε}`, then
  `w⁽ˡ⁾` is bounded by `C M ε⁻ˡ e^{-α x/ε}`. For `l = 1` this is an estimate on intervals of
  length `ε`: the mean value theorem gives a point where `w'` is `O(ε⁻¹)`, and Grönwall's inequality
  the rest. Every further derivative is obtained from the equation solved for `w''`.
* Smooth part: let `V` be the outer expansion `∑ εᵏ uₖ`, `k ≤ q`, with `uₖ` the outer coefficients
  `TauCeti.outerCoeff`. Let `S` be the solution with the values of `V` at `0` and `1`. Then
  `S - V` vanishes at `0` and `1` and has the residual `-ε^(q + 1) u_q''`. By stability it is
  `O(ε^(q + 1))`, and by the first step its derivatives up to order `q` are bounded.
* Layer part: the homogeneous solution with `E 0 = 1` and `E 1 = 0` is at most `e^{-γ x/ε}`,
  `α < γ < a`, by the comparison principle, and the first step gives its derivatives.

## References

* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.3, Lemma 1.9, p. 23, and
  Lemma 1.8, pp. 21–22. They assume `b ≤ 0` in the present sign convention.
-/

public section

open Filter Real Set
open scoped ContDiff Topology

namespace TauCeti

variable {a b f : ℝ → ℝ}

/-- One more derivative from `F = ε w'' + a w' + b w` solved for `w''`, at one point. The bound `V`
holds for the derivatives of `w` of order at most `n + 1` and for the `n`-th derivative of `F`. -/
private theorem abs_iteratedDeriv_add_two_le {ε Da Db V x : ℝ} {w : ℝ → ℝ} {n : ℕ} (hε : 0 < ε)
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hw : ContDiffAt ℝ (n + 1 + 1) w x)
    (hDa : ∀ i ≤ n, |iteratedDeriv i a x| ≤ Da) (hDb : ∀ i ≤ n, |iteratedDeriv i b x| ≤ Db)
    (hwV : ∀ i ≤ n + 1, |iteratedDeriv i w x| ≤ V)
    (hFV : |iteratedDeriv n (bvpOperator ε a b w) x| ≤ V) :
    |iteratedDeriv (n + 2) w x| ≤ ε⁻¹ * ((1 + 2 ^ n * (Da + Db)) * V) := by
  -- the Leibniz rule as a bound
  have hmul {g v : ℝ → ℝ} {D : ℝ} (hg : ContDiffAt ℝ n g x) (hv : ContDiffAt ℝ n v x)
      (hD : ∀ i ≤ n, |iteratedDeriv i g x| ≤ D) (hV : ∀ i ≤ n, |iteratedDeriv i v x| ≤ V) :
      |iteratedDeriv n (g * v) x| ≤ 2 ^ n * (D * V) := by
    simp only [← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hD hV ⊢
    simpa only [Pi.mul_def, ContinuousLinearMap.opNorm_mul, one_mul, mul_assoc,
      ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le hg hv hD hV
  have hw₁ : ContDiffAt ℝ (n + 1) (deriv w) x := hw.derivWithin le_rfl
  have hw₂ : ContDiffAt ℝ n (iteratedDeriv 2 w) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hw₁.derivWithin le_rfl
  have hw' := hw₁.of_le le_self_add
  have hw := (hw.of_le le_self_add).of_le le_self_add
  have hF : ContDiffAt ℝ n (bvpOperator ε a b w) x :=
    ((contDiffAt_const.mul hw₂).add (ha.mul hw')).add (hb.mul hw) |>.congr_of_eventuallyEq
      (.of_forall fun y ↦ bvpOperator_def ε a b w y)
  have heq : iteratedDeriv 2 w = ε⁻¹ • (bvpOperator ε a b w - a * deriv w - b * w) := by
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, bvpOperator_def]
    field_simp
    ring
  have hAw := hmul ha hw' hDa fun i hi ↦ by
    rw [← iteratedDeriv_succ']
    exact hwV (i + 1) (Nat.succ_le_succ hi)
  have hBw := hmul hb hw hDb fun i hi ↦ hwV i (hi.trans n.le_succ)
  rw [← iteratedDeriv_iteratedDeriv n 2 w, heq, iteratedDeriv_const_smul_field,
    iteratedDeriv_sub (f := bvpOperator ε a b w - a * deriv w) (g := b * w)
      (hF.sub (ha.mul hw')) (hb.mul hw),
    iteratedDeriv_sub (g := a * deriv w) hF (ha.mul hw'), smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.2 hε)]
  calc _ ≤ ε⁻¹ * (V + 2 ^ n * (Da * V) + 2 ^ n * (Db * V)) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hFV hAw)) hBw)
    _ = _ := by ring

/-- Higher derivatives at one point: every further derivative of `w` costs one factor `ε⁻¹`, given
the derivatives of `ε w'' + a w' + b w`. -/
private theorem exists_abs_iteratedDeriv_le_of_abs_deriv_le
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ a x) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ b x)
    (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ w x →
      ∀ M : ℝ, |w x| ≤ M → |deriv w x| ≤ M * ε⁻¹ →
      (∀ j < n, |iteratedDeriv j (bvpOperator ε a b w) x| ≤ M) →
      ∀ l ≤ n + 1, |iteratedDeriv l w x| ≤ C * M * ε⁻¹ ^ l := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun ε _ w x _ _ M h0 h1 _ l hl ↦ ?_⟩
    interval_cases l
    · simpa using h0
    · simpa using h1
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨Da, hDa, ha'⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := n) fun x hx ↦
      (ha x hx).of_le (by simp)
    obtain ⟨Db, hDb, hb'⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := n) fun x hx ↦
      (hb x hx).of_le (by simp)
    refine ⟨C * (1 + 2 ^ n * (Da + Db)), one_le_mul_of_one_le_of_one_le hC
      (le_add_of_nonneg_right (by positivity)), fun ε hε w x hx hw M h0 h1 hFM l hl ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε.2
    have hM : 0 ≤ M := (abs_nonneg _).trans h0
    have hle := ih ε hε w x hx hw M h0 h1 fun j hj ↦ hFM j (hj.trans n.lt_succ_self)
    rcases hl.lt_or_eq with hl | rfl
    · refine (hle l (Nat.lt_succ_iff.1 hl)).trans ?_
      gcongr
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have hFn : |iteratedDeriv n (bvpOperator ε a b w) x| ≤ C * M * ε⁻¹ ^ (n + 1) :=
      (hFM n n.lt_succ_self).trans ((le_mul_of_one_le_left hM hC).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hεi)))
    refine (abs_iteratedDeriv_add_two_le hε0 ((ha x hx).of_le (by simp))
      ((hb x hx).of_le (by simp)) (hw.of_le (mod_cast le_top)) (fun i hi ↦ ha' i hi x hx)
      (fun i hi ↦ hb' i hi x hx) (fun i hi ↦ (hle i hi).trans (by gcongr)) hFn).trans_eq ?_
    ring

/-- The first derivative at `x` costs one factor `ε⁻¹`, given bounds for `w` and
`ε w'' + a w' + b w` at distance at most `ε` from `x`: the mean value theorem gives a point where
`w'` is `O(ε⁻¹)`, and over a distance `ε` Grönwall's inequality loses only a constant factor. -/
private theorem abs_deriv_le_of_forall_abs_le {ε A B M x : ℝ} {w : ℝ → ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (ha : ∀ y ∈ Icc (0 : ℝ) 1, |a y| ≤ A) (hb : ∀ y ∈ Icc (0 : ℝ) 1, |b y| ≤ B)
    (hw : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 w y) (hx : x ∈ Icc (0 : ℝ) 1)
    (hwM : ∀ y ∈ Icc (0 : ℝ) 1, |y - x| ≤ ε → |w y| ≤ M)
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, |y - x| ≤ ε → |bvpOperator ε a b w y| ≤ M) :
    |deriv w x| ≤ exp A * (3 + B) * M * ε⁻¹ := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (ha x hx)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb x hx)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwM x hx (by simpa using hε.le))
  -- an interval `[p, p + ε] ⊆ [0, 1]` that contains `x`
  obtain ⟨p, hp0, hp1, hpx⟩ : ∃ p, 0 ≤ p ∧ p + ε ≤ 1 ∧ x ∈ Icc p (p + ε) := by
    rcases le_total x (1 - ε) with h | h
    · exact ⟨x, hx.1, by linarith, le_rfl, by linarith⟩
    · exact ⟨1 - ε, by linarith, by linarith, h, by linarith [hx.2]⟩
  have hI {y : ℝ} (hy : y ∈ Icc p (p + ε)) : y ∈ Icc (0 : ℝ) 1 :=
    ⟨hp0.trans hy.1, hy.2.trans hp1⟩
  have hdist {y z : ℝ} (hy : y ∈ Icc p (p + ε)) (hz : z ∈ Icc p (p + ε)) : |y - z| ≤ ε :=
    abs_sub_le_iff.2 ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
  have hd (y : ℝ) (hy : y ∈ Icc p (p + ε)) : HasDerivAt w (deriv w y) y :=
    ((hw y (hI hy)).differentiableAt two_ne_zero).hasDerivAt
  have hd2 (y : ℝ) (hy : y ∈ Icc p (p + ε)) : HasDerivAt (deriv w) (iteratedDeriv 2 w y) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hw y (hI hy)).derivWithin (m := 1) one_add_one_eq_two.le).differentiableAt
      one_ne_zero).hasDerivAt
  have hpε : p < p + ε := lt_add_of_pos_right p hε
  have hwp (y : ℝ) (hy : y ∈ Icc p (p + ε)) : |w y| ≤ M := hwM y (hI hy) (hdist hy hpx)
  obtain ⟨ξ, hξ, hwξ⟩ := exists_abs_deriv_le_of_abs_le hpε
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (Ioo_subset_Icc_self hy)) (hwp p (left_mem_Icc.2 hpε.le))
    (hwp _ (right_mem_Icc.2 hpε.le))
  have h := norm_le_gronwallBound_of_norm_derivWithin_le (K := A / ε) (ε := (1 + B) * M / ε)
    (Ioo_subset_Icc_self hξ) (fun y hy ↦ (hd2 y hy).hasDerivWithinAt) hwξ (fun y hy ↦ ?_) x hpx
  · refine (h.trans (gronwallBound_le_mul_exp_add_mul_exp (by positivity) (by positivity)
      (by positivity) (hdist hpx (Ioo_subset_Icc_self hξ)))).trans ?_
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hε.ne', div_mul_cancel₀ _ hε.ne']
    have hMε : (1 + B) * M ≤ (1 + B) * M * ε⁻¹ :=
      le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hε).2 hε1)
    calc _ ≤ 2 * M / ε * exp A + (1 + B) * M * ε⁻¹ * exp A := by gcongr
      _ = _ := by ring
  · have heq : iteratedDeriv 2 w y =
        (bvpOperator ε a b w y - a y * deriv w y - b y * w y) / ε := by
      rw [bvpOperator_def]
      field_simp
      ring
    rw [heq, norm_eq_abs, norm_eq_abs, abs_div, abs_of_pos hε]
    calc _ ≤ (M + A * |deriv w y| + B * M) / ε := by
          gcongr
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
            (hL y (hI hy) (hdist hy hpx)) ?_)) ?_) <;> rw [abs_mul]
          · gcongr
            exact ha y (hI hy)
          · exact mul_le_mul (hb y (hI hy)) (hwp y hy) (abs_nonneg _) hB0
      _ = _ := by ring

/-- Pointwise bounds by `M e^{-α x/ε}` for `w` and for the derivatives of `ε w'' + a w' + b w` carry
over to the derivatives of `w`, with one factor `ε⁻¹` for each order. -/
private theorem exists_abs_iteratedDeriv_le_of_abs_le_mul_exp (α : ℝ)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ a x) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ b x)
    (q : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ w x) →
      ∀ M : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M * exp (-α * x / ε)) →
      (∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDeriv j (bvpOperator ε a b w) x| ≤ M * exp (-α * x / ε)) →
      ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDeriv l w x| ≤ C * M * ε⁻¹ ^ l * exp (-α * x / ε) := by
  obtain ⟨A, -, hA⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := 0) fun x hx ↦
    (ha x hx).of_le (by simp)
  obtain ⟨B, hB0, hB⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := 0) fun x hx ↦
    (hb x hx).of_le (by simp)
  obtain ⟨C, hC, hhigh⟩ := exists_abs_iteratedDeriv_le_of_abs_deriv_le ha hb q
  let D := exp A * (3 + B)
  have hD : 0 ≤ D := by positivity
  refine ⟨C * ((1 + D) * exp |α|), by positivity, fun ε hε w hw M hwM hFM l hl x hx ↦ ?_⟩
  have hM : 0 ≤ M := by
    simpa using (abs_nonneg _).trans (hwM 0 (left_mem_Icc.2 zero_le_one))
  -- over a distance `ε` the layer function changes by a factor of at most `e^|α|`
  let M' := M * (exp |α| * exp (-α * x / ε))
  have hexp (y : ℝ) (hy : |y - x| ≤ ε) : M * exp (-α * y / ε) ≤ M' := by
    simp only [M', ← exp_add]
    gcongr
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hε.1]
    calc -α * y - -α * x = -(α * (y - x)) := by ring
      _ ≤ |α * (y - x)| := neg_le_abs _
      _ ≤ |α| * ε := by rw [abs_mul]; gcongr
  have hxx : |x - x| ≤ ε := by simpa using hε.1.le
  have h1 : |deriv w x| ≤ D * M' * ε⁻¹ := abs_deriv_le_of_forall_abs_le hε.1 hε.2
    (by simpa using hA) (by simpa using hB) (fun y hy ↦ (hw y hy).of_le (by simp)) hx
    (fun y hy h ↦ (hwM y hy).trans (hexp y h))
    fun y hy h ↦ by simpa using (hFM 0 q.zero_le y hy).trans (hexp y h)
  have hle : M' ≤ (1 + D) * M' := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hD)
  have hε' := inv_pos.2 hε.1
  refine (hhigh ε hε w x hx (hw x hx) ((1 + D) * M') (((hwM x hx).trans (hexp x hxx)).trans hle)
    (h1.trans ?_) (fun j hj ↦ ((hFM j hj.le x hx).trans (hexp x hxx)).trans hle) l
    (hl.trans q.le_succ)).trans_eq (by simp only [M']; ring)
  gcongr
  exact le_add_of_nonneg_left zero_le_one

/-- **Decay of the homogeneous solution with `E 1 = 0`.** The function `e^{α x/ε} E` solves an
equation with nonpositive zeroth-order coefficient, for `b` of either sign, so by the comparison
principle it is bounded by its value at `0`. -/
private theorem abs_le_mul_exp_of_bvpOperator_eq_zero {ε α β B : ℝ} {E : ℝ → ℝ} (hε : 0 < ε)
    (hα : 0 ≤ α) (haβ : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ a x)
    (hbB : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B) (hsmall : ε * B < α * (β - α))
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 E x)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, bvpOperator ε a b E x = 0) (hE1 : E 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, |E x| ≤ |E 0| * exp (-α * x / ε) := by
  set k := α / ε
  have hexp (x : ℝ) : ContDiffAt ℝ 2 (fun y ↦ exp (k * y + 0)) x := by fun_prop
  have hcoef (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ε * k ^ 2 - a x * k + b x < 0 := by
    have h1 : ε * k ^ 2 - a x * k + b x = (ε * b x - α * (a x - α)) / ε := by
      simp only [k]
      field_simp
      ring
    rw [h1]
    refine div_neg_of_neg_of_pos (sub_neg.2 ?_) hε
    calc ε * b x ≤ ε * B := by gcongr; exact hbB x hx
      _ < α * (β - α) := hsmall
      _ ≤ α * (a x - α) := by gcongr; exact haβ x hx
  -- comparison with the constants `|E 0| + δ`, `δ > 0`
  have h (δ : ℝ) (hδ : 0 < δ) := abs_le_of_bvpOperator_lt_neg (l := 0) (r := 1) (R := 0)
    (a := fun y ↦ a y - 2 * ε * k) (b := fun y ↦ ε * k ^ 2 - a y * k + b y)
    (w := fun y ↦ exp (k * y + 0) * E y) (ψ := fun _ ↦ |E 0| + δ) hε
    (fun x hx ↦ (hcoef x (Ioo_subset_Icc_self hx)).le)
    (fun x hx ↦ ((hexp x).mul (hE x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hexp x).mul (hE x (Ioo_subset_Icc_self hx))) continuousOn_const
    (fun x _ ↦ contDiffAt_const) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (by simpa using hδ.le)
    (by simpa [hE1] using by positivity)
  · intro x hx
    have hx := le_of_forall_pos_le_add fun δ hδ ↦ h δ hδ x hx
    rw [abs_mul, abs_of_pos (exp_pos _), add_zero, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv,
      ← exp_neg] at hx
    simpa [k, div_mul_eq_mul_div, neg_div] using hx
  · rw [bvpOperator_exp_mul k 0 x (hE x (Ioo_subset_Icc_self hx)),
      hL x (Ioo_subset_Icc_self hx)]
    simp
  · simpa [bvpOperator_def, iteratedDeriv_const] using
      mul_neg_of_neg_of_pos (hcoef x (Ioo_subset_Icc_self hx)) (by positivity : 0 < |E 0| + δ)

/-- A smooth solution on the line of the boundary value problem on `[0, 1]`. -/
private theorem exists_contDiff_infty_bvp_solution {ε β B : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (haβ : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ a x) (hbB : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B)
    (hsmall : ε ≤ β ^ 2 / (2 * (B + 1) ^ 2)) (A₀ A₁ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, bvpOperator ε a b u x = f x) ∧ u 0 = A₀ ∧ u 1 = A₁ := by
  obtain ⟨u, hu, hL, h0, h1⟩ := (exists_bvp_solution_and_unique (A₀ := A₀) (A₁ := A₁) hε hβ
    ha.continuous hb.continuous hf.continuous haβ hbB hsmall).1
  exact ⟨u, contDiff_infty_of_bvpOperator_eq hε.ne' ha hb hf hu hL, hL, h0, h1⟩

/-- The outer coefficients are smooth, and the residual of the truncated outer expansion is
`εⁿ⁺¹ uₙ''`. -/
private theorem contDiffOn_outerCoeff_and_bvpOperator_sum {J : Set ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h1 : (1 : ℝ) ∈ J) (ha0 : ∀ x ∈ J, a x ≠ 0) (ha : ContDiffOn ℝ ∞ a J)
    (hb : ContDiffOn ℝ ∞ b J) (hf : ContDiffOn ℝ ∞ f J) (A₁ : ℝ) :
    (∀ k, ContDiffOn ℝ ∞ (outerCoeff a b f A₁ k) J) ∧ ∀ (ε : ℝ) (n : ℕ), ∀ x ∈ J,
      bvpOperator ε a b (∑ k ∈ Finset.range (n + 1), ε ^ k • outerCoeff a b f A₁ k) x =
        f x + ε ^ (n + 1) * iteratedDeriv 2 (outerCoeff a b f A₁ n) x := by
  have hu (k : ℕ) : ContDiffOn ℝ ∞ (outerCoeff a b f A₁ k) J :=
    (contDiffOn_outerCoeff (m := ⊤) hJ hJc h1 ha0 (ha.of_le (by simp)) (hb.of_le (by simp))
      (hf.of_le (by simp))).of_le le_self_add
  refine ⟨hu, fun ε n x hx ↦ ?_⟩
  have h2 (k : ℕ) : ContDiffAt ℝ 2 (outerCoeff a b f A₁ k) x :=
    ((hu k).contDiffAt (hJ.mem_nhds hx)).of_le (by simp)
  induction n with
  | zero =>
    have h := mul_deriv_outerCoeff_zero_add (β := A₁) hJc h1 ha0 ha.continuousOn hb.continuousOn
      hf.continuousOn (hJ.mem_nhds hx)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, pow_one]
    rw [bvpOperator_def, add_assoc, h, add_comm]
  | succ n ih =>
    have hn : ((n : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
    have h := mul_deriv_outerCoeff_succ_add (β := A₁) hJ hJc h1 ha0 (ha.of_le hn) (hb.of_le hn)
      (hf.of_le hn) hx
    have hsum : ContDiffAt ℝ 2 (∑ k ∈ Finset.range (n + 1), ε ^ k • outerCoeff a b f A₁ k) x := by
      rw [Finset.sum_fn]
      exact .sum fun k _ ↦ (h2 k).const_smul (ε ^ k)
    rw [Finset.sum_range_succ, bvpOperator_add (v := ε ^ (n + 1) • outerCoeff a b f A₁ (n + 1))
      hsum ((h2 (n + 1)).const_smul (ε ^ (n + 1))), ih, bvpOperator_const_smul, bvpOperator_def]
    linear_combination ε ^ (n + 1) * h

/-- For `w 0 = w 1 = 0` and small `ε`, bounds for `ε w'' + a w' + b w` and its derivatives carry
over to `w` and its derivatives, with one factor `ε⁻¹` for each order. -/
private theorem exists_abs_iteratedDeriv_le_of_eq_zero
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ a x) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ b x)
    (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ w x) → w 0 = 0 → w 1 = 0 → ∀ M : ℝ,
      (∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j (bvpOperator ε a b w) x| ≤ M) →
      ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv l w x| ≤ K * M * ε⁻¹ ^ l := by
  obtain ⟨β, hβ, haβ⟩ := isCompact_Icc.exists_forall_le'
    (fun x hx ↦ (ha x hx).continuousAt.continuousWithinAt) ha0
  obtain ⟨B, hB0, hB⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := 0) fun x hx ↦
    (hb x hx).of_le (by simp)
  obtain ⟨C, hC, hder⟩ := exists_abs_iteratedDeriv_le_of_abs_le_mul_exp 0 ha hb q
  let D := exp ((B + 1) / β * (1 - 0)) * 2
  have hD : 0 ≤ D := by positivity
  refine ⟨C * (1 + D), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (by positivity : 0 < β ^ 2 / (2 * (B + 1) ^ 2))] with ε hε hεs w hw hw0 hw1 M hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 q.zero_le 0 (left_mem_Icc.2 zero_le_one))
  have hwM (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |w x| ≤ D * M := by
    have h := abs_le_of_convection_of_small (w := w) (R := M) zero_lt_one hε.1 hβ
      (fun y hy ↦ haβ y (Ioo_subset_Icc_self hy)) hB0
      (fun y hy ↦ (le_abs_self _).trans (by simpa using hB 0 le_rfl y (Ioo_subset_Icc_self hy)))
      hεs.2 (fun y hy ↦ (hw y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hw y (Ioo_subset_Icc_self hy)).of_le (by simp))
      (fun y hy ↦ by simpa using hM 0 q.zero_le y (Ioo_subset_Icc_self hy)) x hx
    simpa [hw0, hw1, D, mul_assoc] using h
  intro l hl x hx
  refine (hder ε hε w hw ((1 + D) * M) (fun y hy ↦ ?_) (fun j hj y hy ↦ ?_) l hl x hx).trans_eq ?_
  · simpa using (hwM y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      hM0)
  · simpa using (hM j hj y hy).trans (le_mul_of_one_le_left hM0 (le_add_of_nonneg_right hD))
  · simp only [neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    ring

/-- The derivatives of the truncated outer expansion are bounded uniformly in `ε`, `|ε| ≤ 1`, by
bounds for those of the outer coefficients. -/
private theorem abs_iteratedDeriv_sum_outerCoeff_le {A₁ ε x : ℝ} {N : ℕ → ℝ} {l n : ℕ}
    (hε : |ε| ≤ 1) (hu : ∀ k, ContDiffAt ℝ l (outerCoeff a b f A₁ k) x)
    (hN : ∀ k, |iteratedDeriv l (outerCoeff a b f A₁ k) x| ≤ N k) :
    |iteratedDeriv l (∑ k ∈ Finset.range n, ε ^ k • outerCoeff a b f A₁ k) x| ≤
      ∑ k ∈ Finset.range n, N k := by
  rw [iteratedDeriv_sum (f := fun k ↦ ε ^ k • outerCoeff a b f A₁ k)
    fun k _ ↦ (hu k).const_smul (ε ^ k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [iteratedDeriv_const_smul_field, smul_eq_mul, abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hε)).trans (hN k)

/-- The smooth part: solutions of `ε S'' + a S' + b S = f` with `S 1 = A₁` whose derivatives up to
order `q` are bounded uniformly in `ε`. They differ from the outer expansion of order `q` by
`O(ε^(q + 1))`. -/
private theorem exists_smooth_part (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hf : ContDiff ℝ ∞ f) (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) (A₁ : ℝ) (q : ℕ) :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧
      (∀ x, bvpOperator ε a b S x = f x) ∧ S 1 = A₁ ∧
      ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv l S x| ≤ K := by
  obtain ⟨J, hJ, hJc, hIJ, haJ⟩ := isPreconnected_Icc.exists_isOpen_ordConnected_between
    (isOpen_ne_fun ha.continuous continuous_const) fun x hx ↦ (ha0 x hx).ne'
  have h1 : (1 : ℝ) ∈ J := hIJ (right_mem_Icc.2 zero_le_one)
  obtain ⟨hu, hres⟩ := contDiffOn_outerCoeff_and_bvpOperator_sum hJ hJc h1 haJ ha.contDiffOn
    hb.contDiffOn hf.contDiffOn A₁
  have hat {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ g x := hg.contDiffAt (hJ.mem_nhds (hIJ hx))
  choose N _ hN using fun k ↦ isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := q) fun x hx ↦
    (hat (hu k) x hx).of_le (by simp)
  obtain ⟨P, hP0, hP⟩ := isCompact_Icc.exists_nonneg_bound_iteratedDeriv (n := q) fun x hx ↦
    (hat (((hu q).of_le (by simp)).iteratedDeriv_of_isOpen (m := ∞) (n := 2) hJ) x hx).of_le
      (by simp)
  obtain ⟨β, hβ, haβ⟩ := isCompact_Icc.exists_forall_le' ha.continuous.continuousOn ha0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hb.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨C, hC, hrem⟩ := exists_abs_iteratedDeriv_le_of_eq_zero (fun _ _ ↦ ha.contDiffAt)
    (fun _ _ ↦ hb.contDiffAt) ha0 q
  refine ⟨∑ k ∈ Finset.range (q + 1), N k + C * P, ?_⟩
  filter_upwards [hrem, Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (by positivity : 0 < β ^ 2 / (2 * (B + 1) ^ 2))] with ε hrem hε hεs
  let V := ∑ k ∈ Finset.range (q + 1), ε ^ k • outerCoeff a b f A₁ k
  have hV : ContDiffOn ℝ ∞ V J := by
    simp only [V, Finset.sum_fn]
    exact .sum fun k _ ↦ (hu k).const_smul (ε ^ k)
  have hV1 : V 1 = A₁ := by simp [V, Finset.sum_range_succ']
  obtain ⟨S, hS, hSL, hS0, hS1⟩ := exists_contDiff_infty_bvp_solution hε.1 hβ ha hb hf haβ
    (fun x hx ↦ (le_abs_self _).trans (hB x hx)) hεs.2 (V 0) A₁
  refine ⟨S, hS, hSL, hS1, fun l hl x hx ↦ ?_⟩
  have hSV (y : ℝ) (hy : y ∈ J) : bvpOperator ε a b (S - V) y =
      (-ε ^ (q + 1) • iteratedDeriv 2 (outerCoeff a b f A₁ q)) y := by
    rw [bvpOperator_sub (hS.contDiffAt.of_le (by simp))
      ((hV.contDiffAt (hJ.mem_nhds hy)).of_le (by simp)), hSL, hres ε q y hy, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hw := hrem (S - V) (fun y hy ↦ hS.contDiffAt.sub (hat hV y hy)) (by simp [hS0])
    (by simp [hS1, hV1]) (ε ^ (q + 1) * P) (fun j hj y hy ↦ by
      rw [EventuallyEq.iteratedDeriv_eq _ (eventually_of_mem (hJ.mem_nhds (hIJ hy)) hSV),
        iteratedDeriv_const_smul_field, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (pow_pos hε.1 _)]
      exact mul_le_mul_of_nonneg_left (hP j hj y hy) (pow_nonneg hε.1.le _)) l hl x hx
  rw [show S = V + (S - V) by abel, iteratedDeriv_add (g := S - V)
    ((hat hV x hx).of_le (by simp)) ((hS.contDiffAt.sub (hat hV x hx)).of_le (by simp))]
  refine (abs_add_le _ _).trans (add_le_add (abs_iteratedDeriv_sum_outerCoeff_le
    ((abs_of_pos hε.1).trans_le hε.2) (fun k ↦ (hat (hu k) x hx).of_le (by simp))
    fun k ↦ hN k l hl x hx) (hw.trans ?_))
  calc _ = C * P * (ε ^ (q + 1) / ε ^ l) := by rw [inv_pow]; ring
    _ ≤ C * P := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
      (pow_le_pow_of_le_one hε.1.le hε.2 (hl.trans q.le_succ)) (pow_nonneg hε.1.le _))

/-- The layer part: solutions of `ε E'' + a E' + b E = 0` with `E 0 = 1` and `E 1 = 0`, and the
layer bounds for their derivatives up to order `q`. -/
private theorem exists_layer_part {α : ℝ} (hα : 0 ≤ α) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, ContDiff ℝ ∞ E ∧
      (∀ x, bvpOperator ε a b E x = 0) ∧ E 0 = 1 ∧ E 1 = 0 ∧
      ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv l E x| ≤ K * ε⁻¹ ^ l * exp (-α * x / ε) := by
  obtain ⟨β, hβ, haβ⟩ := isCompact_Icc.exists_forall_le' ha.continuous.continuousOn haα
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hb.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hbB (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : b x ≤ B := (le_abs_self _).trans (hB x hx)
  -- a rate `γ > 0` between `α` and `a`
  obtain ⟨γ, hαγ, hγβ⟩ := exists_between hβ
  have hγ : 0 < γ := hα.trans_lt hαγ
  have hβ0 : 0 < β := hγ.trans hγβ
  obtain ⟨C, hC, hder⟩ := exists_abs_iteratedDeriv_le_of_abs_le_mul_exp γ
    (fun _ _ ↦ ha.contDiffAt) (fun _ _ ↦ hb.contDiffAt) q
  have hlim : Tendsto (fun ε : ℝ ↦ ε * B) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_mul_const B).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (by positivity : 0 < β ^ 2 / (2 * (B + 1) ^ 2)),
    hlim.eventually_lt_const (mul_pos hγ (sub_pos.2 hγβ))] with ε hε hεs hsmall
  obtain ⟨E, hE, hEL, hE0, hE1⟩ := exists_contDiff_infty_bvp_solution (f := fun _ ↦ 0) hε.1 hβ0
    ha hb contDiff_const haβ hbB hεs.2 1 0
  have hEL' : bvpOperator ε a b E = fun _ ↦ 0 := funext hEL
  refine ⟨E, hE, hEL, hE0, hE1, fun l hl x hx ↦ ?_⟩
  have hdecay := abs_le_mul_exp_of_bvpOperator_eq_zero hε.1 hγ.le haβ hbB hsmall
    (fun x _ ↦ hE.contDiffAt.of_le (by simp)) (fun x _ ↦ hEL x) hE1
  have h := hder ε hε E (fun _ _ ↦ hE.contDiffAt) 1 (by simpa [hE0] using hdecay)
    (fun j _ x _ ↦ by rw [hEL', iteratedDeriv_const]; simp [exp_nonneg]) l hl x hx
  rw [mul_one] at h
  have := hε.1
  have := hx.1
  exact h.trans (by gcongr)

/-- **The S-decomposition.** Let `a`, `b`, `f` be smooth with `a > α ≥ 0` on `[0, 1]`, and let
`q : ℕ`. There are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every `u`, continuous on `[0, 1]` and
`C²` on `(0, 1)`, with `ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀` and `u 1 = A₁` is on
`[0, 1]` the sum of two smooth functions `S` and `E` on `ℝ` with `ε S'' + a S' + b S = f` and
`ε E'' + a E' + b E = 0` on `ℝ`, `|S⁽ˡ⁾ x| ≤ K` and `|E⁽ˡ⁾ x| ≤ K ε⁻ˡ e^{-α x/ε}` for `l ≤ q` and
`x ∈ [0, 1]`. -/
theorem exists_sDecomposition {α A₀ A₁ : ℝ} (hα : 0 ≤ α) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) (q : ℕ) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∃ S E : ℝ → ℝ, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ E ∧ (∀ x ∈ Icc (0 : ℝ) 1, u x = S x + E x) ∧
        (∀ x, bvpOperator ε a b S x = f x) ∧ (∀ x, bvpOperator ε a b E x = 0) ∧
        ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv l S x| ≤ K ∧
          |iteratedDeriv l E x| ≤ K * ε⁻¹ ^ l * exp (-α * x / ε) := by
  obtain ⟨β, hβ, haβ⟩ := isCompact_Icc.exists_forall_le' ha.continuous.continuousOn haα
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hb.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hβ0 : 0 < β := hα.trans_lt hβ
  obtain ⟨K₁, h₁⟩ := exists_smooth_part ha hb hf (fun x hx ↦ hβ0.trans_le (haβ x hx)) A₁ q
  obtain ⟨K₂, _, h₂⟩ := exists_layer_part hα ha hb haα q
  obtain ⟨ε₀, hε₀, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h₁.and (h₂.and
    (Ioc_mem_nhdsGT (by positivity : 0 < β ^ 2 / (2 * (B + 1) ^ 2)))))
  refine ⟨max K₁ ((|A₀| + K₁) * K₂), ε₀, hε₀, fun ε hε u huc hu hL hu0 hu1 ↦ ?_⟩
  obtain ⟨⟨S, hS, hSL, hS1, hSK⟩, ⟨E, hE, hEL, hE0, hE1, hEK⟩, hεs⟩ := H hε
  have hε0 : 0 < ε := hε.1
  have hS0 : |S 0| ≤ K₁ := by simpa using hSK 0 q.zero_le 0 (left_mem_Icc.2 zero_le_one)
  set c := A₀ - S 0
  have hc : |c| ≤ |A₀| + K₁ := (abs_sub _ _).trans (add_le_add_right hS0 _)
  have hcE : ContDiff ℝ ∞ (c • E) := contDiff_const.smul hE
  have hcEL (x : ℝ) : bvpOperator ε a b (c • E) x = 0 := by
    rw [bvpOperator_const_smul, hEL, mul_zero]
  have hSE (x : ℝ) : bvpOperator ε a b (S + c • E) x = f x := by
    rw [bvpOperator_add (hS.contDiffAt.of_le (by simp)) (hcE.contDiffAt.of_le (by simp)), hSL,
      hcEL, add_zero]
  refine ⟨S, c • E, hS, hcE, eqOn_of_bvpOperator_eq_of_small (u₂ := S + c • E) hε0 hβ0
    (fun x hx ↦ haβ x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (le_abs_self _).trans (hB x (Ioo_subset_Icc_self hx))) hεs.2 huc hu
    (hS.add hcE).continuous.continuousOn (fun x _ ↦ (hS.add hcE).contDiffAt.of_le (by simp))
    (fun x hx ↦ (hL x hx).trans (hSE x).symm) (by simp [hu0, hE0, c]) (by simp [hu1, hS1, hE1]),
    hSL, hcEL, fun l hl x hx ↦ ⟨(hSK l hl x hx).trans (le_max_left _ _), ?_⟩⟩
  rw [iteratedDeriv_const_smul_field, smul_eq_mul, abs_mul]
  calc |c| * |iteratedDeriv l E x| ≤ (|A₀| + K₁) * (K₂ * ε⁻¹ ^ l * exp (-α * x / ε)) := by
        gcongr
        · exact (abs_nonneg _).trans hc
        · exact hEK l hl x hx
    _ = (|A₀| + K₁) * K₂ * ε⁻¹ ^ l * exp (-α * x / ε) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Kellogg–Tsan bounds of every order.** Let `a`, `b`, `f` be smooth with `a > α ≥ 0` on
`[0, 1]`, and let `q : ℕ`. There are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every `u`,
continuous on `[0, 1]` and `C²` on `(0, 1)`, with `ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀`
and `u 1 = A₁` satisfies `|u⁽ˡ⁾ x| ≤ K (1 + ε⁻ˡ e^{-α x/ε})` for `l ≤ q` and `x ∈ [0, 1]`. The
derivatives are taken within `[0, 1]`, so they are one-sided at the endpoints. -/
theorem abs_iteratedDerivWithin_le_kelloggTsan {α A₀ A₁ : ℝ} (hα : 0 ≤ α) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) (q : ℕ) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ l ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin l u (Icc 0 1) x| ≤
        K * (1 + ε⁻¹ ^ l * exp (-α * x / ε)) := by
  obtain ⟨K, ε₀, hε₀, H⟩ := exists_sDecomposition (A₀ := A₀) (A₁ := A₁) hα ha hb hf haα q
  refine ⟨K, ε₀, hε₀, fun ε hε u huc hu hL hu0 hu1 l hl x hx ↦ ?_⟩
  obtain ⟨S, E, hS, hE, hSE, -, -, hb⟩ := H ε hε u huc hu hL hu0 hu1
  have hS' : ContDiffAt ℝ l S x := hS.contDiffAt.of_le (by simp)
  have hE' : ContDiffAt ℝ l E x := hE.contDiffAt.of_le (by simp)
  rw [iteratedDerivWithin_congr (g := S + E) hSE hx,
    iteratedDerivWithin_eq_iteratedDeriv (f := S + E) (uniqueDiffOn_Icc zero_lt_one)
      (hS'.add hE') hx, iteratedDeriv_add hS' hE', mul_add, mul_one, ← mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add (hb l hl x hx).1 (hb l hl x hx).2)

end TauCeti
