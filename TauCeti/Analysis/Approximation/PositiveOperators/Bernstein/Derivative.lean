/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
import Mathlib.Analysis.SpecialFunctions.Choose
import TauCeti.Analysis.Approximation.PositiveOperators.Bernstein.CentralMoment
import TauCeti.Analysis.Calculus.IteratedDeriv.ForwardDiff
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Calculus.Taylor.Peano
import TauCeti.Analysis.SpecialFunctions.Bernstein
import TauCeti.Data.Nat.Cast.Order.Field

/-!
# Simultaneous approximation by Bernstein polynomials

The derivatives of the Bernstein polynomials `Bₙ f` of a function `f` on `[0, 1]` converge to the
derivatives of `f`. If `f` is of class `C^k` on `[0, 1]`, then `(Bₙ f)⁽ᵏ⁾ → f⁽ᵏ⁾` uniformly on
`[0, 1]`. At a single point `x ∈ [0, 1]`, endpoints included, it is enough that `f` is bounded on
`[0, 1]`, is `k - 1` times differentiable near `x`, and has a `k`-th derivative at `x`; away from
`x` the function `f` need not even be continuous.

For the uniform statement, `(Bₙ f)⁽ᵏ⁾` is `n(n - 1)⋯(n - k + 1)` times the Bernstein sum of degree
`n - k` of the `k`-th forward differences of `f` with step `1/n`. By the mean value theorem for
these differences it is `(1 + o(1)) ∑_ν f⁽ᵏ⁾(ξ_ν) bₙ₋ₖ,ᵥ`, where `ξ_ν` is within `k/n` of the node
`ν/(n - k)`, and so it is uniformly close to `Bₙ₋ₖ f⁽ᵏ⁾`.

For the pointwise statement, `f` is compared with a function `q` of class `C^k`, such as its Taylor
polynomial, for which `f(t) - q(t) = o((t - x)ᵏ)`. At an endpoint `(Bₙ (f - q))⁽ᵏ⁾(x)` is a single
`k`-th difference, taken at nodes within `k/n` of `x`. At an interior point the `k`-th derivative of
`bₙ,ᵥ` is at most a constant times `(√n + |ν - n x|)ᵏ bₙ,ᵥ(x)`, and the even central moments of the
Bernstein basis bound the resulting sum.

## Main statements

* `ContDiffOn.tendstoUniformlyOn_iterate_derivative_bernsteinPoly`: `(Bₙ f)⁽ᵏ⁾ → f⁽ᵏ⁾` uniformly
  on `[0, 1]` for `f` of class `C^k` on `[0, 1]`.
* `TauCeti.tendsto_eval_iterate_derivative_bernsteinPoly_of_isLittleO`: if `f` is bounded and
  `f(t) - q(t) = o((t - x)ᵏ)` with `q` of class `C^k` at `x`, then `(Bₙ f)⁽ᵏ⁾(x) → q⁽ᵏ⁾(x)`.
* `TauCeti.tendsto_eval_iterate_derivative_bernsteinPoly`: `(Bₙ f)⁽ᵏ⁺¹⁾(x) → f⁽ᵏ⁺¹⁾(x)` for `f`
  bounded on `[0, 1]` and `k` times differentiable near `x`, with `f⁽ᵏ⁾` differentiable at `x`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §2, Theorem 2.1, pp. 306-307.
* J. de Villiers, *Mathematics of Approximation*, Mathematics Textbooks for Science and
  Engineering 1, Atlantis Press, 2012, Theorem 3.4.2, pp. 63-66.
-/

public section

open Asymptotics Filter Finset Polynomial Set Topology
open scoped fwdDiff unitInterval

namespace TauCeti

variable {f q : ℝ → ℝ} {k : ℕ} {M x : ℝ}

/-! ### Uniform convergence -/

/-- The Bernstein polynomials of a continuous function converge to it uniformly on `[0, 1]`:
the case `k = 0` of the theorem below, which reduces to it. -/
private theorem tendstoUniformlyOn_eval_bernsteinPoly (hf : ContinuousOn f (Icc 0 1)) :
    TendstoUniformlyOn (fun n x ↦ (bernsteinPoly n f).eval x) f atTop (Icc 0 1) := by
  let g : C(I, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict f, hf.domRestrict⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  convert ContinuousMap.tendsto_iff_tendstoUniformly.1 (bernsteinApproximation_uniform g) using 1
  · ext n y
    exact eval_bernsteinPoly_eq_bernsteinApproximation n (fun _ ↦ rfl) y
  · rfl

/-- The `k`-th derivative of `Bₙ f` as a Bernstein sum of degree `n - k` of values of `f⁽ᵏ⁾` at
points within `k/n` of the nodes `ν/(n - k)`. -/
private theorem exists_eval_iterate_derivative_bernsteinPoly_eq
    (hf : ContDiffOn ℝ k f (Icc 0 1)) {n : ℕ} (hkn : k < n) :
    ∃ ξ : ℕ → ℝ, (∀ ν ≤ n - k, ξ ν ∈ Icc (0 : ℝ) 1 ∧ dist (ξ ν) (ν / (n - k : ℕ)) ≤ k / n) ∧
      ∀ x, (derivative^[k] (bernsteinPoly n f)).eval x = n.descFactorial k / (n : ℝ) ^ k *
        ∑ ν ∈ range (n - k + 1), iteratedDerivWithin k f (Icc 0 1) (ξ ν) *
          (bernsteinPolynomial ℝ (n - k) ν).eval x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub (ν : ℕ) (hν : ν ≤ n - k) : Icc ((ν : ℝ) / n) (ν / n + k * (1 / n)) ⊆ Icc 0 1 := by
    refine Icc_subset_Icc (by positivity) ?_
    rw [mul_one_div, ← add_div, div_le_one hn]
    exact_mod_cast (by omega : ν + k ≤ n)
  choose! ξ hξ hξ' using fun (ν : ℕ) (hν : ν ≤ n - k) ↦ hf.exists_fwdDiff_iter_eq
    (uniqueDiffOn_Icc zero_lt_one) (by positivity) (hsub ν hν)
  refine ⟨ξ, fun ν hν ↦ ⟨hsub ν hν (hξ ν hν), ?_⟩, fun x ↦ ?_⟩
  · -- the node `ν/(n - k)` lies in the same interval of length `k/n` as `ξ ν`
    have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
    have hcast : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn.le
    have hν' : (ν : ℝ) ≤ (n - k : ℕ) := by exact_mod_cast hν
    refine (Real.dist_le_of_mem_Icc (hξ ν hν) ⟨?_, ?_⟩).trans_eq (by ring)
    · exact div_le_div_of_nonneg_left ν.cast_nonneg hnk (by linarith)
    · rw [mul_one_div, ← add_div, div_le_div_iff₀ hnk hn, hcast]
      nlinarith
  · rw [iterate_derivative_bernsteinPoly, eval_smul, eval_finsetSum, smul_eq_mul,
      div_mul_eq_mul_div, mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun ν hν ↦ ?_
    rw [eval_mul, eval_C, hξ' ν (mem_range_succ_iff.1 hν), one_div_pow]
    field_simp

/-- **Simultaneous approximation by Bernstein polynomials.** If `f` is of class `C^k` on `[0, 1]`,
then the `k`-th derivatives of its Bernstein polynomials converge to `f⁽ᵏ⁾` uniformly on
`[0, 1]`. -/
theorem _root_.ContDiffOn.tendstoUniformlyOn_iterate_derivative_bernsteinPoly
    (hf : ContDiffOn ℝ k f (Icc 0 1)) :
    TendstoUniformlyOn (fun n x ↦ (derivative^[k] (bernsteinPoly n f)).eval x)
      (iteratedDerivWithin k f (Icc 0 1)) atTop (Icc 0 1) := by
  set g := iteratedDerivWithin k f (Icc 0 1)
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 3) (by positivity)
  -- the factor `n(n - 1)⋯(n - k + 1) / nᵏ` tends to `1`
  have hratio : Tendsto (fun n : ℕ ↦ |(n.descFactorial k : ℝ) / (n : ℝ) ^ k - 1| * M) atTop
      (𝓝 0) := by
    have h := (isEquivalent_iff_tendsto_one ((eventually_ne_atTop 0).mono fun n hn ↦
      pow_ne_zero k (Nat.cast_ne_zero.2 hn))).1 (isEquivalent_descFactorial k)
    simpa using (h.sub_const 1).abs.mul_const M
  filter_upwards [eventually_gt_atTop k,
    hratio.eventually_lt_const (by positivity : 0 < ε / 3),
    (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).eventually_le_const hδ,
    (tendsto_sub_atTop_nat k).eventually (Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_eval_bernsteinPoly hg) (ε / 3) (by positivity))] with n hkn hr hkδ hB x hx
  obtain ⟨ξ, hξ, hderiv⟩ := exists_eval_iterate_derivative_bernsteinPoly_eq hf hkn
  have hclose (ν : ℕ) (hν : ν ≤ n - k) : |g (ξ ν) - g (ν / (n - k : ℕ))| ≤ ε / 3 :=
    hgδ _ (hξ ν hν).1 _ (Nat.cast_div_mem_Icc hν) ((hξ ν hν).2.trans hkδ)
  set S := ∑ ν ∈ range (n - k + 1), g (ξ ν) * (bernsteinPolynomial ℝ (n - k) ν).eval x
  have hS : |S| ≤ M := by
    simpa [S, mul_comm] using
      bernsteinPolynomial.norm_sum_eval_smul_le (fun ν hν ↦ hM _ (hξ ν hν).1) hx
  have hSB : |S - (bernsteinPoly (n - k) g).eval x| ≤ ε / 3 := by
    simpa [S, bernsteinPoly_def, eval_finsetSum, mul_sub, mul_comm] using
      bernsteinPolynomial.norm_sum_eval_smul_le (c := fun ν ↦ g (ξ ν) - g (ν / (n - k : ℕ)))
        hclose hx
  have hBx := hB x hx
  rw [dist_comm, Real.dist_eq] at hBx ⊢
  rw [hderiv]
  calc |n.descFactorial k / (n : ℝ) ^ k * S - g x|
      = |(n.descFactorial k / (n : ℝ) ^ k - 1) * S + (S - (bernsteinPoly (n - k) g).eval x) +
          ((bernsteinPoly (n - k) g).eval x - g x)| := by ring_nf
    _ ≤ |(n.descFactorial k / (n : ℝ) ^ k - 1) * S| + |S - (bernsteinPoly (n - k) g).eval x| +
          |(bernsteinPoly (n - k) g).eval x - g x| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        refine add_lt_add (add_lt_add_of_lt_of_le ?_ hSB) hBx
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hS (abs_nonneg _)).trans_lt hr
    _ = ε := by ring

/-! ### Convergence at a point -/

/-- A function bounded on `[0, 1]` that is `o((t - x)ᵏ)` at `x` is bounded on `[0, 1]` by
`ε |t - x|ᵏ + K |t - x|ᵏ⁺²`. -/
private theorem exists_abs_le_mul_pow_add_mul_pow (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M)
    (hf : f =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ ε * |t - x| ^ k + K * |t - x| ^ (k + 2) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hf.bound hε)
  refine ⟨M / δ ^ (k + 2), by positivity, fun t ht ↦ ?_⟩
  rcases lt_or_ge |t - x| δ with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    simpa [abs_pow] using hball ⟨h, ht⟩
  · refine le_add_of_nonneg_of_le (by positivity) ((hM t ht).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr

/-- At an interior point `x`, a function bounded on `[0, 1]` by `η |t - x|ᵏ + K |t - x|ᵏ⁺²`
satisfies `|(Bₙ f)⁽ᵏ⁾(x)| ≤ C (η + K / n)`, with `C` depending only on `x` and `k`. -/
private theorem exists_abs_eval_iterate_derivative_bernsteinPoly_le (hx : x ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (η K : ℝ), 0 ≤ η → 0 ≤ K →
      (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ η * |t - x| ^ k + K * |t - x| ^ (k + 2)) → ∀ n ≠ 0,
        |(derivative^[k] (bernsteinPoly n f)).eval x| ≤ C * (η + K / n) := by
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨C, hC, hderiv⟩ := bernsteinPolynomial.exists_abs_eval_iterate_derivative_le hx k
  obtain ⟨A, hA, hmom⟩ := exists_sum_sqrt_add_abs_pow_mul_eval_bernsteinPolynomial_le k
  obtain ⟨A', hA', hmom'⟩ := exists_sum_sqrt_add_abs_pow_mul_eval_bernsteinPolynomial_le (k + 1)
  refine ⟨C * (A + A'), by positivity, fun f η K hη hK hf n hn ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by positivity
  set W : ℕ → ℝ := fun ν ↦ √n + |ν - n * x|
  have hterm : ∀ ν ∈ range (n + 1),
      |f (ν / n) * (derivative^[k] (bernsteinPolynomial ℝ n ν)).eval x| ≤
        C * η / n ^ k * (W ν ^ (2 * k) * (bernsteinPolynomial ℝ n ν).eval x) +
          C * K / n ^ (k + 2) *
            (W ν ^ (2 * (k + 1)) * (bernsteinPolynomial ℝ n ν).eval x) := fun ν hν ↦ by
    have hdist : |ν / n - x| ≤ W ν / n := by
      rw [show (ν : ℝ) / n - x = (ν - n * x) / n by field_simp, abs_div, abs_of_pos hn']
      gcongr
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    rw [abs_mul]
    calc _ ≤ (η * (W ν / n) ^ k + K * (W ν / n) ^ (k + 2)) *
          (C * W ν ^ k * (bernsteinPolynomial ℝ n ν).eval x) := by
          refine mul_le_mul ((hf _ (Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hν))).trans ?_)
            (hderiv n ν) (abs_nonneg _) (by positivity)
          gcongr
      _ = _ := by
          rw [div_pow, div_pow]
          field_simp
          ring
  rw [bernsteinPoly_eq_sum_smul, iterate_derivative_sum, eval_finsetSum]
  simp only [iterate_derivative_smul, eval_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc _ ≤ C * η / n ^ k * (A * n ^ k) + C * K / n ^ (k + 2) * (A' * n ^ (k + 1)) := by
        gcongr
        exacts [hmom n x hx', hmom' n x hx']
    _ = C * (A * η + A' * (K / n)) := by
        field_simp
        ring
    _ ≤ C * ((A + A') * η + (A + A') * (K / n)) := by
        gcongr
        exacts [le_add_of_nonneg_right hA', le_add_of_nonneg_left hA]
    _ = C * (A + A') * (η + K / n) := by ring

/-- If `f` is bounded on `[0, 1]` and `f(t) = o((t - x)ᵏ)` at an interior point `x`, then
`(Bₙ f)⁽ᵏ⁾(x) → 0`. -/
private theorem tendsto_eval_iterate_derivative_bernsteinPoly_zero_of_mem_Ioo
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : f =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k) :
    Tendsto (fun n ↦ (derivative^[k] (bernsteinPoly n f)).eval x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_eval_iterate_derivative_bernsteinPoly_le hx k
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (C + 1) := by positivity
  obtain ⟨K, hK, hfK⟩ := exists_abs_le_mul_pow_add_mul_pow hM hf hη
  have hlim : Tendsto (fun n : ℕ ↦ C * (ε / (C + 1) + K / n)) atTop
      (𝓝 (C * (ε / (C + 1) + 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat K).const_add _).const_mul C
  have hlt : C * (ε / (C + 1) + 0) < ε := by
    rw [add_zero, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hlim.eventually_lt_const hlt, eventually_ne_atTop 0] with n hn hn0
  rw [Real.dist_0_eq_abs]
  exact (hbound f _ K hη.le hK hfK n hn0).trans_lt hn

/-- If `f(t) = o((t - x)ᵏ)` at `x`, then `n(n - 1)⋯(n - k + 1) Δₕᵏ f(yₙ) → 0`, with `h = 1/n`, as
long as the nodes `yₙ + j/n`, `j ≤ k`, lie in `[0, 1]` and within `k/n` of `x`. -/
private theorem tendsto_descFactorial_mul_fwdDiff_iter_zero
    (hf : f =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k) {y : ℕ → ℝ}
    (hy : ∀ᶠ n : ℕ in atTop, ∀ j ≤ k,
      y n + j / n ∈ Icc (0 : ℝ) 1 ∧ |y n + j / n - x| ≤ k / n) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) * Δ_[1 / (n : ℝ)]^[k] f (y n)) atTop (𝓝 0) := by
  have hnode (j : ℕ) (hj : j ≤ k) :
      (fun n : ℕ ↦ f (y n + j / n)) =o[atTop] fun n : ℕ ↦ (1 / (n : ℝ)) ^ k := by
    have hO : (fun n : ℕ ↦ y n + j / n - x) =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
      refine .of_bound k ?_
      filter_upwards [hy] with n hn
      simpa [div_eq_mul_inv] using (hn j hj).2
    have hlim : Tendsto (fun n : ℕ ↦ y n + j / n) atTop (𝓝[Icc 0 1] x) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1
        (hO.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat), hy.mono fun n hn ↦ (hn j hj).1⟩
    exact (hf.comp_tendsto hlim).trans_isBigO (hO.pow k)
  have hdiff : (fun n : ℕ ↦ Δ_[1 / (n : ℝ)]^[k] f (y n)) =o[atTop]
      fun n : ℕ ↦ (1 / (n : ℝ)) ^ k := by
    simp only [fwdDiff_iter_eq_sum_shift, nsmul_eq_mul, mul_one_div, zsmul_eq_mul]
    exact .fun_sum fun j hj ↦ (hnode j (mem_range_succ_iff.1 hj)).const_mul_left _
  refine (isLittleO_one_iff ℝ).1
    (((isEquivalent_descFactorial k).isBigO.mul_isLittleO hdiff).congr' .rfl ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← mul_pow, mul_one_div_cancel (Nat.cast_ne_zero.2 hn), one_pow]

/-- If `f` is bounded on `[0, 1]` and `f(t) = o((t - x)ᵏ)` as `t → x` in `[0, 1]`, then
`(Bₙ f)⁽ᵏ⁾(x) → 0`. -/
private theorem tendsto_eval_iterate_derivative_bernsteinPoly_zero
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : f =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k) :
    Tendsto (fun n ↦ (derivative^[k] (bernsteinPoly n f)).eval x) atTop (𝓝 0) := by
  rcases hx.1.eq_or_lt with rfl | hx₀
  · -- at `0` only the difference at the node `0` contributes
    refine (tendsto_descFactorial_mul_fwdDiff_iter_zero hf (y := 0) ?_).congr fun n ↦ ?_
    · filter_upwards [eventually_ge_atTop k] with n hn j hj
      have := Nat.cast_div_mem_Icc (α := ℝ) (hj.trans hn)
      simp only [Pi.zero_apply, zero_add, sub_zero, abs_of_nonneg this.1]
      exact ⟨this, by gcongr⟩
    · simp [iterate_derivative_bernsteinPoly, eval_finsetSum, bernsteinPolynomial.eval_at_0]
  rcases hx.2.eq_or_lt with rfl | hx₁
  · -- at `1` only the difference at the node `(n - k) / n` contributes
    refine (tendsto_descFactorial_mul_fwdDiff_iter_zero hf
      (y := fun n ↦ ((n - k : ℕ) : ℝ) / n) ?_).congr fun n ↦ ?_
    · filter_upwards [eventually_ge_atTop (k + 1)] with n hn j hj
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hmem := Nat.cast_div_mem_Icc (α := ℝ) (by omega : n - k + j ≤ n)
      rw [Nat.cast_add, add_div] at hmem
      refine ⟨hmem, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmem.2), Nat.cast_sub (by omega), ← add_div,
        one_sub_div hn'.ne']
      gcongr
      linarith [j.cast_nonneg (α := ℝ)]
    · simp [iterate_derivative_bernsteinPoly, eval_finsetSum, bernsteinPolynomial.eval_at_1]
  exact tendsto_eval_iterate_derivative_bernsteinPoly_zero_of_mem_Ioo hM ⟨hx₀, hx₁⟩ hf

/-- **Convergence of the derivatives of Bernstein polynomials at a point.** Let `f` be bounded on
`[0, 1]` and let `q` be of class `C^k` within `[0, 1]` at `x`, with `f(t) - q(t) = o((t - x)ᵏ)` as
`t → x` in `[0, 1]`. Then `(Bₙ f)⁽ᵏ⁾(x) → q⁽ᵏ⁾(x)`. The point `x ∈ [0, 1]` may be an endpoint, and
`f` need not be differentiable, or even continuous, at any other point. One may take `q = f` if `f`
is of class `C^k` at `x`. For `k = 0` and `q` constant this is the convergence `Bₙ f(x) → f(x)` at a
point of continuity. -/
theorem tendsto_eval_iterate_derivative_bernsteinPoly_of_isLittleO
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hq : ContDiffWithinAt ℝ k q (Icc 0 1) x)
    (hx : x ∈ Icc (0 : ℝ) 1) (hfq : (fun t ↦ f t - q t) =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k) :
    Tendsto (fun n ↦ (derivative^[k] (bernsteinPoly n f)).eval x) atTop
      (𝓝 (iteratedDerivWithin k q (Icc 0 1) x)) := by
  -- replace `q` by its Taylor polynomial `T`, which is smooth on all of `[0, 1]`
  set T := taylorWithinEval q k (Icc 0 1) x
  have hT : ContDiffOn ℝ k T (Icc 0 1) := (contDiff_taylorWithinEval q k (Icc 0 1) x).contDiffOn
  have hfT : (f - T) =o[𝓝[Icc 0 1] x] fun t ↦ (t - x) ^ k :=
    (hfq.add (taylor_isLittleO_of_contDiffWithinAt (convex_Icc 0 1) hq)).congr_left fun t ↦
      sub_add_sub_cancel _ _ _
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hT.continuousOn
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(f - T) t| ≤ M + M' :=
    (abs_sub _ _).trans (add_le_add (hM t ht) (hM' t ht))
  have h := (tendsto_eval_iterate_derivative_bernsteinPoly_zero hbound hx hfT).add
    (hT.tendstoUniformlyOn_iterate_derivative_bernsteinPoly.tendsto_at hx)
  rw [← iteratedDerivWithin_taylorWithinEval_self (uniqueDiffOn_Icc zero_lt_one) hx le_rfl]
  simpa [iterate_derivative_sub] using h

/-- **Convergence of the derivatives of Bernstein polynomials at a point of differentiability.**
If `f` is bounded on `[0, 1]`, `k` times differentiable near `x ∈ [0, 1]`, and `f⁽ᵏ⁾` is
differentiable at `x`, then `(Bₙ f)⁽ᵏ⁺¹⁾(x) → f⁽ᵏ⁺¹⁾(x)`. The derivatives are taken within `[0, 1]`,
so they are one-sided when `x` is an endpoint. -/
theorem tendsto_eval_iterate_derivative_bernsteinPoly (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ᶠ y in 𝓝[Icc 0 1] x, ∀ j < k,
      DifferentiableWithinAt ℝ (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1) y)
    (hd : DifferentiableWithinAt ℝ (iteratedDerivWithin k f (Icc 0 1)) (Icc 0 1) x) :
    Tendsto (fun n ↦ (derivative^[k + 1] (bernsteinPoly n f)).eval x) atTop
      (𝓝 (iteratedDerivWithin (k + 1) f (Icc 0 1) x)) := by
  rw [← iteratedDerivWithin_taylorWithinEval_self (uniqueDiffOn_Icc zero_lt_one) hx le_rfl]
  exact tendsto_eval_iterate_derivative_bernsteinPoly_of_isLittleO hM
    (contDiff_taylorWithinEval f (k + 1) (Icc 0 1) x).contDiffWithinAt hx
    (taylor_isLittleO_succ (convex_Icc 0 1) hx hf hd)

end TauCeti
