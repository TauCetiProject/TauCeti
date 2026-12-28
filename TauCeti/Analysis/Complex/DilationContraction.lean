/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.AddCircle.PositiveApproximation
import TauCeti.Analysis.Polynomial.Fourier
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Contractive dilations of holomorphic functions on the unit disc

Let `f` be a function with values in a complex normed space, holomorphic on the open unit disc and
continuous on its closure. For `0 < p`, a natural number `k` and `k ‖c‖ ^ 2 ≤ 1`, the dilation
`z ↦ f (c z)` is contractive from `Lᵖ` to `L^(k p)` of the unit circle:

`⨍ ‖f (c z)‖ ^ (k p) ≤ (⨍ ‖f z‖ ^ p) ^ k`

(`DiffContOnCl.circleAverage_norm_comp_mul_rpow_le_pow`). This is the vector-valued form, for
integer ratios of the exponents, of Weissler's theorem on dilations of Hardy spaces, in which the
condition on the radius is `‖c‖ ^ 2 ≤ p / q`. Exponents `p < 1` are allowed. For affine functions
`f z = x + z • y` it compares moments of random sums with independent uniform phases.

For integer ratios no logarithmic Sobolev inequality is needed. For a complex polynomial and
`p = 2` the estimate follows by iterating the contractive product
`Polynomial.circleAverage_norm_sq_eval_mul_eval_le`, and it passes to `exp Q` for a polynomial
`Q`. In general `‖f‖ ^ p` is dominated on the circle, up to a small error, by some `|exp Q| ^ 2`.
The function `exp (-(2 / p) Q) • f` is holomorphic, so the maximum principle extends the
domination to the disc.

## Main results

* `DiffContOnCl.circleAverage_norm_comp_mul_rpow_le_pow`: the contraction estimate.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
* S. Janson, *On hypercontractivity for multipliers on orthogonal polynomials*, Ark. Mat. **21**
  (1983), 97–110.
-/

public section

open MeasureTheory Metric Real Filter
open scoped Polynomial Nat Topology

namespace TauCeti

/-- The case of a complex polynomial and `p = 2`. One factor is split off at a time. -/
private theorem circleAverage_norm_eval_mul_pow_le (P : ℂ[X]) {k : ℕ} {c : ℂ}
    (hc : k * ‖c‖ ^ 2 ≤ 1) :
    circleAverage (fun z ↦ ‖P.eval (c * z)‖ ^ (2 * k)) 0 1 ≤
      circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 ^ k := by
  induction k generalizing c with
  | zero => simp [circleAverage_const]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [circleAverage_const] using
        P.circleAverage_norm_sq_eval_mul_eval_le 1 (a := c) (b := 0) (by simpa using hc)
    have hk' : (0 : ℝ) < k := by positivity
    -- Split `P (c z) ^ (k + 1)` as `V (√k c z) * P (c z)`, where `V z = P (z / √k) ^ k`.
    let V : ℂ[X] := P.comp (.C ((√k : ℝ) : ℂ)⁻¹ * .X) ^ k
    have hV (z : ℂ) : V.eval z = P.eval (((√k : ℝ) : ℂ)⁻¹ * z) ^ k := by simp [V]
    have hsqrt : ((√k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 hk').ne'
    have hsplit := V.circleAverage_norm_sq_eval_mul_eval_le P (a := (√k : ℝ) * c) (b := c) (by
      rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt hk'.le]
      push_cast at hc
      linarith)
    simp only [hV, mul_assoc, inv_mul_cancel_left₀ hsqrt, ← pow_succ, norm_pow, ← pow_mul,
      mul_comm _ 2] at hsplit
    refine hsplit.trans ?_
    rw [pow_succ]
    gcongr
    · exact circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
    · refine ih ?_
      rw [norm_inv, Complex.norm_real, norm_eq_abs, inv_pow, sq_abs, sq_sqrt hk'.le,
        mul_inv_cancel₀ hk'.ne']

/-- The circle averages of powers of the partial sums of `exp Q` converge. -/
private theorem tendsto_circleAverage_norm_expSum_eval_pow (Q : ℂ[X]) (c : ℂ) (j : ℕ) :
    Tendsto (fun n ↦ circleAverage
        (fun z ↦ ‖(∑ m ∈ Finset.range n, .C (m ! : ℂ)⁻¹ * Q ^ m : ℂ[X]).eval (c * z)‖ ^ j) 0 1)
      atTop (𝓝 (circleAverage (fun z ↦ exp (j * (Q.eval (c * z)).re)) 0 1)) := by
  have heval (n : ℕ) (w : ℂ) : (∑ m ∈ Finset.range n, .C (m ! : ℂ)⁻¹ * Q ^ m : ℂ[X]).eval w =
      ∑ m ∈ Finset.range n, Q.eval w ^ m / m ! := by
    simp [Polynomial.eval_finsetSum, div_eq_inv_mul]
  simp only [heval, circleAverage_def]
  refine Tendsto.const_smul (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ ↦ exp ‖Q.eval (c * circleMap 0 1 θ)‖ ^ j) (.of_forall fun n ↦ ?_)
    (.of_forall fun n ↦ .of_forall fun θ _ ↦ ?_) ?_ (.of_forall fun θ _ ↦ ?_)) _
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_pow, norm_norm]
    gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans
      (sum_le_exp_of_nonneg (norm_nonneg (Q.eval (c * circleMap 0 1 θ))) n))
    simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · have h := (NormedSpace.expSeries_div_hasSum_exp (Q.eval (c * circleMap 0 1 θ))).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa only [exp_natCast_mul, ← Complex.norm_exp] using h.norm.pow j

/-- The case of the exponential of a polynomial `Q` and `p = 2`, written with
`|exp Q| ^ 2 = exp (2 re Q)`. -/
private theorem circleAverage_exp_re_eval_mul_le (Q : ℂ[X]) {k : ℕ} {c : ℂ}
    (hc : k * ‖c‖ ^ 2 ≤ 1) :
    circleAverage (fun z ↦ exp ((2 * k : ℕ) * (Q.eval (c * z)).re)) 0 1 ≤
      circleAverage (fun z ↦ exp ((2 : ℕ) * (Q.eval z).re)) 0 1 ^ k := by
  have h := tendsto_circleAverage_norm_expSum_eval_pow Q 1 2
  simp only [one_mul] at h
  exact le_of_tendsto_of_tendsto' (tendsto_circleAverage_norm_expSum_eval_pow Q c (2 * k))
    (h.pow k) fun n ↦ circleAverage_norm_eval_mul_pow_le _ hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- A nonnegative continuous function on the unit circle is dominated, up to an arbitrarily small
error, by the squared modulus `|exp Q| ^ 2` of the exponential of a polynomial. -/
private theorem exists_le_exp_re_eval_le {F : ℂ → ℝ} (hF : ContinuousOn F (sphere 0 1))
    (hF0 : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ F z) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ z ∈ sphere (0 : ℂ) 1,
      F z ≤ exp ((2 : ℕ) * (Q.eval z).re) ∧ exp ((2 : ℕ) * (Q.eval z).re) ≤ F z + ε := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hmem (x : AddCircle (2 * π)) : (AddCircle.toCircle x : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hM0 : 0 < max M 1 := by positivity
  -- The room for the approximation: `F e^η ≤ F + ε`.
  set η := log (1 + ε / max M 1)
  have hη : 0 < η := log_pos (lt_add_of_pos_right 1 (by positivity))
  have hexpη : exp η = 1 + ε / max M 1 := exp_log (by positivity)
  let g : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ (log (F (AddCircle.toCircle x) + ε) - η / 2) / 2, by
      have hc : Continuous fun x : AddCircle (2 * π) ↦ F (AddCircle.toCircle x) :=
        hF.comp_continuous (by fun_prop) hmem
      exact (((hc.add_const ε).log fun x ↦ by linarith [hF0 _ (hmem x)]).sub
        continuous_const).div_const _⟩
  obtain ⟨Q, hQ⟩ := g.exists_abs_re_polynomial_eval_sub_lt (ε := η / 4) (by positivity)
  refine ⟨Q, fun z hz ↦ ?_⟩
  have hzx := AddCircle.toCircle_arg_of_mem_sphere hz
  have hpos : 0 < F z + ε := by linarith [hF0 z hz]
  have hQz := abs_lt.1 (hQ (Complex.arg z : AddCircle (2 * π)))
  simp only [hzx, g, ContinuousMap.coe_mk] at hQz
  push_cast
  constructor
  · rw [← mul_le_mul_iff_of_pos_right (exp_pos η), ← exp_add]
    calc F z * exp η ≤ F z + ε := by
          have : F z ≤ max M 1 := (le_abs_self _).trans ((hM z hz).trans (le_max_left _ _))
          rw [hexpη, mul_add, mul_one, mul_div_left_comm]
          gcongr
          exact mul_le_of_le_one_right hε.le ((div_le_one hM0).2 this)
      _ = exp (log (F z + ε)) := (exp_log hpos).symm
      _ ≤ _ := by gcongr; linarith
  · rw [← le_log_iff_exp_le hpos]
    linarith

/-- The maximum principle extends the domination `‖f‖ ^ p ≤ |exp Q| ^ 2` from the unit circle to
the closed unit disc. -/
private theorem norm_le_exp_re_eval_of_rpow_le (hf : DiffContOnCl ℂ f (ball 0 1)) {p : ℝ}
    (hp : 0 < p) {Q : ℂ[X]}
    (hQ : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ^ p ≤ exp ((2 : ℕ) * (Q.eval z).re)) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖f w‖ ≤ exp (2 / p * (Q.eval w).re) := by
  have hd : DiffContOnCl ℂ (fun w ↦ Complex.exp (-((2 / p : ℝ) * Q.eval w)) • f w) (ball 0 1) :=
    (Q.differentiable.const_mul _).neg.cexp.diffContOnCl.smul hf
  have hnorm (w : ℂ) : ‖Complex.exp (-((2 / p : ℝ) * Q.eval w)) • f w‖ =
      (exp (2 / p * (Q.eval w).re))⁻¹ * ‖f w‖ := by
    rw [norm_smul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, exp_neg]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := 1)
    (fun z hz ↦ ?_) (z := w) (by rwa [closure_ball _ one_ne_zero])
  · rwa [hnorm, inv_mul_le_one₀ (exp_pos _)] at h
  · rw [frontier_ball _ one_ne_zero] at hz
    rw [hnorm, inv_mul_le_one₀ (exp_pos _),
      ← rpow_le_rpow_iff (norm_nonneg _) (exp_pos _).le hp, ← exp_mul]
    refine (hQ z hz).trans_eq (congrArg exp ?_)
    push_cast
    field_simp

/-- The contraction estimate up to an error `ε` in the mean of `‖f‖ ^ p`. -/
private theorem circleAverage_norm_comp_mul_rpow_le_add_pow (hf : DiffContOnCl ℂ f (ball 0 1))
    {p : ℝ} (hp : 0 < p) {k : ℕ} {c : ℂ} (hc : k * ‖c‖ ^ 2 ≤ 1) (hc1 : ‖c‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    circleAverage (fun z ↦ ‖f (c * z)‖ ^ (k * p)) 0 1 ≤
      (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 + ε) ^ k := by
  have hsub : sphere (0 : ℂ) |1| ⊆ closedBall 0 1 := by simpa using sphere_subset_closedBall
  have hmaps : Set.MapsTo (c * ·) (sphere (0 : ℂ) |1|) (closedBall 0 1) := fun z hz ↦ by
    have := hsub hz
    rw [mem_closedBall_zero_iff] at this ⊢
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans this)
  have hfc := hf.continuousOn_ball
  have hint : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 1 :=
    ((hfc.mono hsub).norm.rpow_const fun _ _ ↦ .inr hp.le).circleIntegrable'
  have hexp (d : ℂ) (j : ℕ) (Q : ℂ[X]) :
      CircleIntegrable (fun z ↦ exp (j * (Q.eval (d * z)).re)) 0 1 :=
    (Continuous.continuousOn (by fun_prop)).circleIntegrable'
  obtain ⟨Q, hQ⟩ := exists_le_exp_re_eval_le (F := fun z ↦ ‖f z‖ ^ p)
    ((hfc.mono sphere_subset_closedBall).norm.rpow_const fun _ _ ↦ .inr hp.le)
    (fun _ _ ↦ by positivity) hε
  calc circleAverage (fun z ↦ ‖f (c * z)‖ ^ (k * p)) 0 1
      ≤ circleAverage (fun z ↦ exp ((2 * k : ℕ) * (Q.eval (c * z)).re)) 0 1 := by
        refine circleAverage_mono ((hfc.comp (by fun_prop) hmaps).norm.rpow_const fun _ _ ↦
          .inr (by positivity)).circleIntegrable' (hexp _ _ _) fun z hz ↦ ?_
        refine (rpow_le_rpow (norm_nonneg _) (norm_le_exp_re_eval_of_rpow_le hf hp
          (fun z hz ↦ (hQ z hz).1) (hmaps hz)) (by positivity)).trans_eq ?_
        rw [← exp_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ circleAverage (fun z ↦ exp ((2 : ℕ) * (Q.eval z).re)) 0 1 ^ k :=
        circleAverage_exp_re_eval_mul_le Q hc
    _ ≤ _ := by
        gcongr
        · exact circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
        · rw [← circleAverage_const ε 0 1,
            ← circleAverage_fun_add hint (circleIntegrable_const _ _ _)]
          exact circleAverage_mono (by simpa using hexp 1 2 Q)
            (hint.add (circleIntegrable_const _ _ _)) fun z hz ↦ (hQ z (by simpa using hz)).2

/-- **Contractive dilations of holomorphic functions.** Let `f` be holomorphic on the open unit
disc and continuous on its closure, with values in a complex normed space. If `0 < p` and
`k ‖c‖ ^ 2 ≤ 1` for a natural number `k`, then the mean of `‖f (c z)‖ ^ (k p)` over the unit
circle is at most the `k`-th power of the mean of `‖f z‖ ^ p`. -/
theorem _root_.DiffContOnCl.circleAverage_norm_comp_mul_rpow_le_pow
    (hf : DiffContOnCl ℂ f (ball 0 1)) {p : ℝ} (hp : 0 < p) {k : ℕ} {c : ℂ}
    (hc : k * ‖c‖ ^ 2 ≤ 1) :
    circleAverage (fun z ↦ ‖f (c * z)‖ ^ (k * p)) 0 1 ≤
      circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [circleAverage_const]
  have hc1 : ‖c‖ ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [norm_nonneg c]
  have hlim : Tendsto (fun ε ↦ (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 + ε) ^ k) (𝓝[>] 0)
      (𝓝 (circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1 ^ k)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦
    circleAverage_norm_comp_mul_rpow_le_add_pow hf hp hc hc1 hε)

end TauCeti
