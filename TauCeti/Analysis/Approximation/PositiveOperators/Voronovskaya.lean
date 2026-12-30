/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
import TauCeti.Analysis.Approximation.PositiveOperators.Bernstein.CentralMoment
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Analysis.SpecialFunctions.Bernstein
import TauCeti.Data.Nat.Cast.Order.Field

/-!
# Voronovskaya's theorem and the saturation of the Bernstein operators

Write `Bₙ f = ∑_{k ≤ n} f (k / n) • bₙ,ₖ` for the Bernstein polynomials of a function `f` on
`[0, 1]`, where `bₙ,ₖ = bernsteinPolynomial ℝ n k`. Voronovskaya's theorem says that
`n (Bₙ f(x) - f(x))` tends to `x (1 - x) f''(x) / 2` for every bounded `f` that is twice
differentiable at `x`. For `f ∈ C²[0, 1]` this convergence is uniform on `[0, 1]`, so, however much
smoother `f` is, `Bₙ f` converges to `f` uniformly on `[0, 1]` at the exact order `1 / n`, unless
`f'' = 0` on `[0, 1]`. At a single point `x` at which `f` is bounded on `[0, 1]` and twice
differentiable as above, the order is exactly `1 / n` when `x (1 - x) f''(x) ≠ 0`.

The proof rests on two facts.

* *Localization*: if two functions with bounded difference agree near `x`, their Bernstein
  polynomials at `x` differ by `o(n⁻ˢ)` for every `s`, by the tail bound for the Bernstein basis.
* *Comparison with a parabola*: if `f` is bounded on `[0, 1]` and lies below
  `f x + α (t - x) + β (t - x)²` for `t` near `x`,
  then `n (Bₙ f(x) - f(x))` is eventually below every number above `x (1 - x) β`. After
  localization this follows from the monotonicity of `Bₙ`, whose value on the parabola is explicit.

Voronovskaya's theorem is the comparison from both sides. The comparison from above also gives a
converse: if `f` is continuous and not convex, then a downward parabola touches the graph of `f`
from above at an interior point, and there `n (Bₙ f - f)` stays below a negative number. In
particular the order `1 / n` is the saturation order of the Bernstein operators: among the
continuous functions on `[0, 1]`, only the affine ones are approximated at the rate `o(1 / n)` at
every point.

For `f ∈ C²[0, 1]`, Videnskij's estimate bounds the error in Voronovskaya's theorem by
`x (1 - x) ω(f'', √(2 / n))`, so that the convergence is uniform on `[0, 1]`.

## Main statements

* `TauCeti.tendsto_pow_mul_eval_sum_smul_bernsteinPolynomial_sub_of_eventuallyEq`: localization.
* `TauCeti.eventually_mul_eval_sum_smul_bernsteinPolynomial_sub_lt`: comparison with a parabola.
* `TauCeti.tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub`: Voronovskaya's theorem.
* `TauCeti.abs_mul_eval_sum_smul_bernsteinPolynomial_sub_sub_le`: Videnskij's estimate.
* `TauCeti.tendstoUniformlyOn_mul_eval_sum_smul_bernsteinPolynomial_sub`: the uniform form of
  Voronovskaya's theorem.
* `TauCeti.convexOn_of_frequently_le_mul_eval_sum_smul_bernsteinPolynomial_sub`: convexity from
  the sign of `n (Bₙ f - f)`.
* `TauCeti.tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub_zero_iff`: the saturation theorem.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, Theorem 3.1, p. 307, (3.3), p. 308, Theorem 4.3, p. 310, and §5, p. 311.
* V. Gupta and G. Tachev, *Approximation with Positive Linear Operators and Linear Combinations*,
  Springer, 2017, Theorem 4.2, p. 38.
-/

public section

open Asymptotics Filter Finset Polynomial Set Topology

namespace TauCeti

variable {f g : ℝ → ℝ} {M x : ℝ}

/-- **Localization principle for the Bernstein operators.** If `f - g` is bounded on `[0, 1]`
and vanishes near `x` in `[0, 1]`, then the Bernstein polynomials of `f` and `g` at `x` differ by
`o(n⁻ˢ)` for every `s`. -/
theorem tendsto_pow_mul_eval_sum_smul_bernsteinPolynomial_sub_of_eventuallyEq
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ M) (hx : x ∈ Icc (0 : ℝ) 1)
    (hfg : f =ᶠ[𝓝[Icc 0 1] x] g) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
        (∑ k ∈ range (n + 1), g (k / n) • bernsteinPolynomial ℝ n k).eval x)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδfg⟩ := Metric.mem_nhdsWithin_iff.1 hfg
  obtain ⟨A, hA⟩ := exists_pow_mul_sum_eval_bernsteinPolynomial_le hδ (s + 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (M * A))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb (k : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
    bernstein_nonneg.trans_eq (bernstein_apply_eq_eval n k ⟨x, hx⟩)
  -- Only the nodes at distance at least `δ` from `x` contribute.
  have hdiff : |(∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
      (∑ k ∈ range (n + 1), g (k / n) • bernsteinPolynomial ℝ n k).eval x| ≤
        M * ∑ k ∈ range (n + 1) with δ ≤ |((k : ℕ) : ℝ) / n - x|,
          (bernsteinPolynomial ℝ n k).eval x := by
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, ← sum_sub_distrib, ← sub_mul]
    rw [mul_sum, sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
    have hk' : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk)
    rw [abs_mul, abs_of_nonneg (hb k)]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (hM _ hk') (hb k)
    · have : f (k / n) = g (k / n) := hδfg ⟨Metric.mem_ball.2 (not_le.1 h), hk'⟩
      simp [this]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), le_div_iff₀ hn']
  calc _ ≤ (n : ℝ) ^ s * (M * _) * n := by gcongr
    _ = M * ((n : ℝ) ^ (s + 1) * _) := by rw [pow_succ]; ring
    _ ≤ M * A := mul_le_mul_of_nonneg_left (hA n x hx) hM0

/-- **Comparison with a parabola.** If `f` is bounded on `[0, 1]` and lies below the parabola
`f x + α (t - x) + β (t - x)²` for `t` near `x` in `[0, 1]`, then `n (Bₙ f(x) - f(x))` is
eventually below every number above `x (1 - x) β`. -/
theorem eventually_mul_eval_sum_smul_bernsteinPolynomial_sub_lt
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hx : x ∈ Icc (0 : ℝ) 1) {α β c : ℝ}
    (h : ∀ᶠ t in 𝓝[Icc 0 1] x, f t ≤ f x + α * (t - x) + β * (t - x) ^ 2)
    (hc : x * (1 - x) * β < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x) < c := by
  set q : ℝ → ℝ := fun t ↦ f x + α * (t - x) + β * (t - x) ^ 2
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := q) (s := Icc (0 : ℝ) 1)
    (by fun_prop)
  -- The minimum of `f` and the parabola agrees with `f` near `x`.
  have hloc := tendsto_pow_mul_eval_sum_smul_bernsteinPolynomial_sub_of_eventuallyEq
    (f := f) (g := fun t ↦ min (f t) (q t)) (M := M + max M N)
    (fun t ht ↦ (abs_sub _ _).trans (add_le_add (hf t ht)
      (abs_min_le_max_abs_abs.trans (max_le_max (hf t ht) (hN t ht))))) hx
    (h.mono fun t ht ↦ (min_eq_left ht).symm) 1
  filter_upwards [hloc.eventually_lt_const (sub_pos.2 hc), eventually_ne_atTop 0] with n hn hn0
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hmono := bernsteinPolynomial.eval_sum_smul_le_eval_sum_smul
    (fun t _ ↦ min_le_right (f t) (q t)) n hx
  rw [eval_sum_smul_bernsteinPolynomial_quadratic hn0'] at hmono
  have := mul_le_mul_of_nonneg_left hmono n.cast_nonneg (α := ℝ)
  have hval : (n : ℝ) * (f x + β * (x * (1 - x) / n)) = n * f x + x * (1 - x) * β := by
    field_simp
  rw [pow_one] at hn
  linarith

/-- If `f` is bounded on `[0, 1]` and
`f t = f x + α (t - x) + β (t - x)² + o((t - x)²)` for `t → x` in `[0, 1]`, then
`n (Bₙ f(x) - f(x)) → x (1 - x) β`. No differentiability of `f` away from `x` is needed. -/
theorem tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub_of_isLittleO
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hx : x ∈ Icc (0 : ℝ) 1) {α β : ℝ}
    (h : (fun t ↦ f t - f x - α * (t - x) - β * (t - x) ^ 2) =o[𝓝[Icc 0 1] x]
      fun t ↦ (t - x) ^ 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x))
      atTop (𝓝 (x * (1 - x) * β)) := by
  have hbound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[Icc 0 1] x,
      |f t - f x - α * (t - x) - β * (t - x) ^ 2| ≤ ε * (t - x) ^ 2 := by
    filter_upwards [h.bound hε] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (t - x))] using ht
  -- Move the coefficient `β` by an amount `ε` small enough for the given bound `c`.
  have key {F : ℝ → ℝ} {a b c : ℝ} (hF : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ M)
      (hFb : ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 1] x, F t ≤ F x + a * (t - x) + (b + ε) * (t - x) ^ 2)
      (hc : x * (1 - x) * b < c) : ∀ᶠ n : ℕ in atTop, (n : ℝ) *
        ((∑ k ∈ range (n + 1), F (k / n) • bernsteinPolynomial ℝ n k).eval x - F x) < c := by
    refine eventually_mul_eval_sum_smul_bernsteinPolynomial_sub_lt hF hx
      (hFb ((c - x * (1 - x) * b) / 2) (by linarith)) ?_
    have hX1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith [mul_le_of_le_one_left (sub_pos.2 hc).le hX1]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ key (a := α) hf (fun ε hε ↦ ?_) hc⟩
  · have := key (F := fun t ↦ -f t) (a := -α) (b := -β) (c := -c) (by simpa using hf)
      (fun ε hε ↦ ?_) (by linarith)
    · filter_upwards [this] with n hn
      simp only [neg_smul, sum_neg_distrib, eval_neg] at hn
      linarith
    · filter_upwards [hbound hε] with t ht
      linarith [(abs_le.1 ht).1]
  · filter_upwards [hbound hε] with t ht
    linarith [(abs_le.1 ht).2]

/-- **Voronovskaya's theorem.** Let `f` be bounded on `[0, 1]`, and let `x ∈ [0, 1]`. If `f` is
differentiable near `x` with derivative `f'`, and `f'` has derivative `f₂` at `x`, then
`n (Bₙ f(x) - f(x)) → x (1 - x) f₂ / 2`. -/
theorem tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub {f' : ℝ → ℝ} {f₂ : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf' : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf₂ : HasDerivAt f' f₂ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x))
      atTop (𝓝 (x * (1 - x) / 2 * f₂)) := by
  have hT := isLittleO_sub_taylor_two_of_hasFDerivAt (hf'.mono fun y hy ↦ hy.hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).hasFDerivAt.comp x
      hf₂.hasFDerivAt)
  convert tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub_of_isLittleO hf hx (α := f' x)
    (β := f₂ / 2) ((hT.mono nhdsWithin_le_nhds).congr (fun t ↦ ?_) fun t ↦ ?_) using 2
  · ring
  · simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.toSpanSingletonCLE_apply_apply]
    ring
  · simp

/-- The second-order Taylor formula on `[0, 1]`, with the remainder in units of the modulus of
continuity of the second derivative at a radius `δ > 0`. -/
private theorem exists_abs_sub_taylor_two_le (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (φ : C(Icc (0 : ℝ) 1, ℝ)) (hφ : ∀ t, φ t = iteratedDerivWithin 2 f (Icc 0 1) t)
    (hx : x ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |f t - (f x + α * (t - x) + φ ⟨x, hx⟩ / 2 * (t - x) ^ 2)| ≤
      modulusOfContinuity φ δ / 2 * ((t - x) ^ 2 + (t - x) ^ 4 / δ ^ 2) := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_Icc f hf
  have hφg (t : Icc (0 : ℝ) 1) : φ t = iteratedDeriv 2 g t := by
    rw [hφ, ← iteratedDerivWithin_congr hgf t.property]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt
      t.property
  refine ⟨deriv g x, fun t ht ↦ ?_⟩
  -- Compare `|t - x|` with `δ`, and use `ω(f'', l δ) ≤ (1 + l) ω(f'', δ)` with `l ≤ l²` if `l ≥ 1`.
  have hω (z : ℝ) (hz : z ∈ uIoo x t) : |iteratedDeriv 2 g z - iteratedDeriv 2 g x| ≤
      (1 + (|t - x| / δ) ^ 2) * modulusOfContinuity φ δ := by
    have hz' := uIoo_subset_uIcc_self hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx ht hz'
    rw [← hφg ⟨z, hzI⟩, ← hφg ⟨x, hx⟩]
    have hω0 := modulusOfContinuity_nonneg φ δ
    have hdist : dist (⟨z, hzI⟩ : Icc (0 : ℝ) 1) ⟨x, hx⟩ ≤ |t - x| := abs_sub_left_of_mem_uIcc hz'
    rcases le_total |t - x| δ with hle | hle
    · exact (dist_le_modulusOfContinuity φ (hdist.trans hle)).trans
        (le_mul_of_one_le_left hω0 (le_add_of_nonneg_right (sq_nonneg _)))
    · have hl := le_self_pow₀ ((one_le_div hδ).2 hle) two_ne_zero
      rw [← div_mul_cancel₀ |t - x| hδ.ne'] at hdist
      exact ((dist_le_modulusOfContinuity φ hdist).trans
        (modulusOfContinuity_mul_le (convex_Icc 0 1) φ (by positivity) δ)).trans (by gcongr)
  have h := abs_sub_taylorWithinEval_two_le_of_abs_iteratedDeriv_two_sub_le
    (fun _ _ ↦ hg.contDiffAt) hω
  have hφx : deriv (deriv g) x = φ ⟨x, hx⟩ := by rw [hφg, iteratedDeriv_succ, iteratedDeriv_one]
  rw [taylorWithinEval_univ_two, hφx, hgf hx, hgf ht, one_div_mul_eq_div, div_pow, sq_abs] at h
  exact h.trans_eq (by ring)

/-- **Videnskij's estimate**, the quantitative form of Voronovskaya's theorem: for `f ∈ C²[0, 1]`,
`n ≥ 1` and `x ∈ [0, 1]`,
`|n (Bₙ f(x) - f(x)) - x (1 - x) f''(x) / 2| ≤ x (1 - x) ω(f'', √(2 / n))`. -/
theorem abs_mul_eval_sum_smul_bernsteinPolynomial_sub_sub_le (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    {n : ℕ} (hn : n ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    |(n : ℝ) * ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x) -
        x * (1 - x) / 2 * iteratedDerivWithin 2 f (Icc 0 1) x| ≤
      x * (1 - x) * modulusOfContinuity
        (fun t : Icc (0 : ℝ) 1 ↦ iteratedDerivWithin 2 f (Icc 0 1) t) √(2 / n) := by
  let φ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ iteratedDerivWithin 2 f (Icc 0 1) t,
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).domRestrict⟩
  have hφx : φ ⟨x, hx⟩ = iteratedDerivWithin 2 f (Icc 0 1) x := rfl
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨α, hα⟩ := exists_abs_sub_taylor_two_le hf φ (fun _ ↦ rfl) hx
    (Real.sqrt_pos.2 (div_pos two_pos hn'))
  rw [Real.sq_sqrt (by positivity)] at hα
  set ω := modulusOfContinuity φ √(2 / n)
  have hω : 0 ≤ ω := modulusOfContinuity_nonneg _ _
  have hb (k : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
    bernstein_nonneg.trans_eq (bernstein_apply_eq_eval n k ⟨x, hx⟩)
  -- Sum the Taylor remainders against the Bernstein basis: its second and fourth moments appear.
  have hsum : |(∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
      (f x + φ ⟨x, hx⟩ / 2 * (x * (1 - x) / n))| ≤
        ω / 2 * ((bernsteinCentralMoment ℝ n 2).eval x / (n : ℝ) ^ 2 +
          (bernsteinCentralMoment ℝ n 4).eval x / (n : ℝ) ^ 4 / (2 / n)) := by
    rw [← eval_sum_smul_bernsteinPolynomial_quadratic hn'.ne' (f x) α,
      ← sum_div_sub_pow_mul_eval_bernsteinPolynomial hn'.ne',
      ← sum_div_sub_pow_mul_eval_bernsteinPolynomial hn'.ne', sum_div, ← sum_add_distrib, mul_sum]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, ← sum_sub_distrib, ← sub_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hb k), mul_div_right_comm, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hα _ (Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk))) (hb k)
  have hX : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hX4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hn1 : (1 - 6 * (x * (1 - x))) / (4 * n) ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    rw [div_le_div_iff₀ (by positivity) four_pos]
    linarith
  simp only [bernsteinCentralMoment_two, bernsteinCentralMoment_four, eval_add, eval_mul,
    eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_ofNat] at hsum
  have hsplit : (n : ℝ) * ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
      f x) - x * (1 - x) / 2 * φ ⟨x, hx⟩ =
        n * ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
          (f x + φ ⟨x, hx⟩ / 2 * (x * (1 - x) / n))) := by
    field_simp
    ring
  calc _ = n * |(∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x -
        (f x + φ ⟨x, hx⟩ / 2 * (x * (1 - x) / n))| := by
        rw [← hφx, hsplit, abs_mul, abs_of_pos hn']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hn'.le
    _ = x * (1 - x) * ω *
        (1 / 2 + 3 / 4 * (x * (1 - x)) + (1 - 6 * (x * (1 - x))) / (4 * n)) := by
        field_simp
        ring
    _ ≤ x * (1 - x) * ω := mul_le_of_le_one_right (mul_nonneg hX hω) (by linarith)

/-- **The uniform form of Voronovskaya's theorem**: for `f ∈ C²[0, 1]`,
`n (Bₙ f(x) - f(x)) → x (1 - x) f''(x) / 2` uniformly for `x ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_mul_eval_sum_smul_bernsteinPolynomial_sub
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    TendstoUniformlyOn (fun (n : ℕ) x ↦ (n : ℝ) *
        ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x))
      (fun x ↦ x * (1 - x) / 2 * iteratedDerivWithin 2 f (Icc 0 1) x) atTop (Icc 0 1) := by
  let φ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ iteratedDerivWithin 2 f (Icc 0 1) t,
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).domRestrict⟩
  have hδ : Tendsto (fun n : ℕ ↦ √(2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).sqrt
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [((tendsto_modulusOfContinuity φ).comp hδ).eventually_lt_const hε,
    eventually_ne_atTop 0] with n hn hn0 x hx
  rw [dist_comm, Real.dist_eq]
  refine (abs_mul_eval_sum_smul_bernsteinPolynomial_sub_sub_le hf hn0 hx).trans_lt
    (lt_of_le_of_lt ?_ hn)
  exact mul_le_of_le_one_left (modulusOfContinuity_nonneg _ _) (by nlinarith [hx.1, hx.2])

/-- **Convexity from the sign of the defect.** Let `f` be bounded on `[0, 1]` and continuous on
`[a, b] ⊆ [0, 1]`. If at every `x ∈ (a, b)` the upper limit of `n (Bₙ f(x) - f(x))` is nonnegative,
then `f` is convex on `[a, b]`. -/
theorem convexOn_of_frequently_le_mul_eval_sum_smul_bernsteinPolynomial_sub {a b : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, -ε ≤ (n : ℝ) *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x)) :
    ConvexOn ℝ (Icc a b) f := by
  refine LinearOrder.convexOn_of_lt (convex_Icc a b) fun x hx y hy hxy v w hv hw hvw ↦ ?_
  by_contra! hlt
  simp only [smul_eq_mul] at hlt
  set t := v * x + w * y with ht
  have hxt : 0 < t - x := by
    rw [show t - x = w * (y - x) by rw [ht]; linear_combination x * hvw]
    exact mul_pos hw (sub_pos.2 hxy)
  have hty : 0 < y - t := by
    rw [show y - t = v * (y - x) by rw [ht]; linear_combination -y * hvw]
    exact mul_pos hv (sub_pos.2 hxy)
  -- The slope `m` of the chord, and a parabola with small downward curvature `ε`.
  obtain ⟨m, hm⟩ : ∃ m, m * (y - x) = f y - f x :=
    ⟨_, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'⟩
  have hchord : f x + m * (t - x) < f t := by
    rw [show t - x = w * (y - x) by rw [ht]; linear_combination x * hvw]
    linear_combination hlt + w * hm - f x * hvw
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, ε * ((t - x) * (y - t)) < f t - (f x + m * (t - x)) :=
    exists_pos_mul_lt (sub_pos.2 hchord) _ |>.imp fun _ h ↦ ⟨h.1, by rw [mul_comm]; exact h.2⟩
  set G : ℝ → ℝ := fun s ↦ f s - (f x + m * (s - x)) - ε * ((s - x) * (y - s)) with hG
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn (f := G) (nonempty_Icc.2 hxy.le)
    ((hf.mono hsub |>.sub (by fun_prop)).sub (by fun_prop))
  have hGz : 0 < G z :=
    (sub_pos.2 hεt).trans_le (hzmax ⟨(sub_pos.1 hxt).le, (sub_pos.1 hty).le⟩)
  have hzx : z ≠ x := by rintro rfl; simp [hG] at hGz
  have hzy : z ≠ y := by rintro rfl; simp [hG, hm] at hGz
  have hzI : z ∈ Ioo x y := ⟨hz.1.lt_of_ne' hzx, hz.2.lt_of_ne hzy⟩
  have hz01 : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨(ha.trans hx.1).trans_lt hzI.1, hzI.2.trans_le (hy.2.trans hb)⟩
  have hX : 0 < z * (1 - z) := mul_pos hz01.1 (sub_pos.2 hz01.2)
  -- The parabola through `(z, f z)` parallel to the comparison function lies above `f` near `z`.
  have hlt := eventually_mul_eval_sum_smul_bernsteinPolynomial_sub_lt hM (Ioo_subset_Icc_self hz01)
    (α := m + ε * (x + y - 2 * z)) (β := -ε) (c := -(z * (1 - z) * ε / 2))
    (eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hzI.1 hzI.2)) fun s hs ↦ ?_)
    (by nlinarith [mul_pos hX hε])
  · exact h z ⟨hx.1.trans_lt hzI.1, hzI.2.trans_le hy.2⟩ _ (half_pos (mul_pos hX hε))
      (hlt.mono fun n hn ↦ not_le.2 hn)
  · have := hzmax hs
    simp only [hG, Set.mem_ofPred_eq] at this
    linarith

/-- **Saturation of the Bernstein operators.** For `f` continuous on `[0, 1]`, the errors
`Bₙ f(x) - f(x)` are `o(1 / n)` at every `x ∈ [0, 1]` if and only if `f` is affine on `[0, 1]`. -/
theorem tendsto_mul_eval_sum_smul_bernsteinPolynomial_sub_zero_iff
    (hf : ContinuousOn f (Icc 0 1)) :
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial ℝ n k).eval x - f x)) atTop (𝓝 0)) ↔
      ∃ c d : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f x = c + d * x := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hconv := convexOn_of_frequently_le_mul_eval_sum_smul_bernsteinPolynomial_sub hM le_rfl
      le_rfl hf fun x hx ε hε ↦ ((h x (Ioo_subset_Icc_self hx)).eventually_const_le
        (neg_lt_zero.2 hε)).frequently
    have hconc := convexOn_of_frequently_le_mul_eval_sum_smul_bernsteinPolynomial_sub (f := -f)
      (by simpa using hM) le_rfl le_rfl hf.neg fun x hx ε hε ↦
        (((h x (Ioo_subset_Icc_self hx)).eventually_le_const hε).mono fun n hn ↦ by
          simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, eval_neg]
          linarith).frequently
    obtain ⟨d, c, hdc⟩ := hconv.exists_forall_eq_mul_add_of_concaveOn (neg_convexOn_iff.1 hconc)
    exact ⟨c, d, fun x hx ↦ (hdc x hx).trans (add_comm _ _)⟩
  · rintro ⟨c, d, hcd⟩ x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hq := eval_sum_smul_bernsteinPolynomial_quadratic (K := ℝ) (n := n)
      (by exact_mod_cast hn) (f x) d 0 x
    rw [zero_mul, add_zero] at hq
    rw [eq_comm, mul_eq_zero, sub_eq_zero]
    refine .inr (Eq.trans (congrArg _ (sum_congr rfl fun k hk ↦ ?_)) hq)
    rw [hcd _ (Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk)), hcd x hx]
    congr 1
    ring

end TauCeti
