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
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Fourier.AddCircle.PositiveApproximation
import TauCeti.Analysis.Polynomial.Fourier

/-!
# Contractive dilations of holomorphic functions on the unit disc

Let `f` be a function with values in a complex normed space, holomorphic on the open unit disc and
continuous on its closure. For `0 < p`, a natural number `k ≥ 1` and `k ‖c‖ ^ 2 ≤ 1`, the dilation
`z ↦ f (c z)` is contractive from `Lᵖ` to `L^(k p)` of the unit circle:

`⨍ ‖f (c z)‖ ^ (k p) ≤ (⨍ ‖f z‖ ^ p) ^ k`

(`DiffContOnCl.circleAverage_norm_comp_mul_rpow_le_pow`). At `k = 0` both sides of this
circle-average inequality are `1` for every `c`. For `k ≥ 1` this is the vector-valued form, for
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
    (h.pow k) fun n ↦ Polynomial.circleAverage_norm_eval_mul_pow_le _ hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- The maximum principle extends the domination `‖f‖ ^ p ≤ |exp Q| ^ 2` from the unit circle to
the closed unit disc. -/
private theorem norm_le_exp_re_eval_of_rpow_le (hf : DiffContOnCl ℂ f (ball 0 1)) {p : ℝ}
    (hp : 0 < p) {Q : ℂ[X]}
    (hQ : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ^ p ≤ exp ((2 : ℕ) * (Q.eval z).re)) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖f w‖ ≤ exp (2 / p * (Q.eval w).re) := by
  rw [← Complex.re_ofReal_mul]
  refine Complex.norm_le_exp_re_of_forall_mem_frontier_norm_le_exp_re isBounded_ball hf
    (Q.differentiable.const_mul _).diffContOnCl (fun z hz ↦ ?_)
    (by rwa [closure_ball _ one_ne_zero])
  rw [frontier_ball _ one_ne_zero] at hz
  rw [Complex.re_ofReal_mul, ← rpow_le_rpow_iff (norm_nonneg _) (exp_pos _).le hp, ← exp_mul]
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
  have hmaps : Set.MapsTo (c * ·) (sphere (0 : ℂ) |1|) (closedBall 0 1) :=
    fun _ hz ↦ balanced_closedBall_zero.smul_mem hc1 (hsub hz)
  have hfc := hf.continuousOn_ball
  have hint : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 1 :=
    ((hfc.mono hsub).norm.rpow_const fun _ _ ↦ .inr hp.le).circleIntegrable'
  have hexp (d : ℂ) (j : ℕ) (Q : ℂ[X]) :
      CircleIntegrable (fun z ↦ exp (j * (Q.eval (d * z)).re)) 0 1 :=
    (Continuous.continuousOn (by fun_prop)).circleIntegrable'
  obtain ⟨Q, hQ⟩ := ContinuousOn.exists_le_exp_re_polynomial_eval_le
    (F := fun z ↦ ‖f z‖ ^ p)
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
