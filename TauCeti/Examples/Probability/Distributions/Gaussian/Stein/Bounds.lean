/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Bounds
public import TauCeti.Probability.Distributions.Gaussian.Stein.Derivative
public import TauCeti.Probability.Distributions.Gaussian.Stein.HigherDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Checks for the bounds on the Stein solution

Let `γ = gaussianReal 0 1` and let `f_h = TauCeti.Probability.steinSolution h` be the solution of
the Stein equation `f′(w) - w f(w) = h(w) - ∫ h dγ`. For a `K`-Lipschitz test function `h`,
`|f_h| ≤ K` (`TauCeti.Probability.abs_steinSolution_le`) and `|f_h′| ≤ √(2/π) K`
(`TauCeti.Probability.abs_deriv_steinSolution_le`). If `h, …, h^(k)` are differentiable and
`h^(k+1)` takes values in `[a, b]`, then `|f_h^(k+2)| ≤ b - a`
(`TauCeti.Probability.abs_iteratedDeriv_steinSolution_le`, Daly's bound). This file tests these
bounds on explicit test functions.

* `h(x) = x` is `1`-Lipschitz and `f_h ≡ -1`, so the bound `|f_h| ≤ K` is attained.
* `h(x) = -|x|` is `1`-Lipschitz, `∫ h dγ = -√(2/π)` and `f_h′(0) = √(2/π)`, so the bound
  `|f_h′| ≤ √(2/π) K` is attained.
* `h(x) = |x - 1|` is `1`-Lipschitz and not affine, and `f_h(w)` tends to `1` as `w → -∞` and to
  `-1` as `w → ∞`. So the supremum of `|f_h|` is `1 = K`, where Ross's constant allows `2`. The
  limits come from the asymptotic form `f_h(w) = -(h(w) - ∫ h dγ) / w + o(1)` of the Stein
  equation, valid for every Lipschitz `h` because `f_h′` is bounded.
* A constant `h` is `0`-Lipschitz and `f_h ≡ 0`, so all the bounds read `0`.
* `h(x) = x²`, `k = 1`: `h^(2) ≡ 2`, so `b - a = 0` and `f_h^(3) ≡ 0`, as it must be since
  `f_h(w) = -w`.
* `h(x) = sin x` and `h(x) = sin 3x`, `k = 1`: `h^(2)` takes values in `[-1, 1]` and `[-9, 9]`, so
  `|f_h^(3)| ≤ 2` and `|f_h^(3)| ≤ 18`.
* `h(x) = log cosh x`, `k = 1`: `h^(2) = 1 / cosh² x` takes values in `(0, 1]` and equals `1` at
  `0`, so `|f_h^(3)| ≤ 1`, where the cruder bound `2 sup |h^(2)|` gives `2`.
* `h(x) = arctan x`, `k = 2`: `h^(3)(x) = (6x² - 2) / (1 + x²)³` takes values in `[-2, 1/2]`, with
  both ends attained, at `0` and at `1`, so `|f_h^(4)| ≤ 5/2`.

## Main results

* `TauCeti.Examples.SteinBounds.tendsto_steinSolution_abs_sub_one_atTop` and
  `TauCeti.Examples.SteinBounds.tendsto_steinSolution_abs_sub_one_atBot`: the Stein solution of
  `|x - 1|` tends to `-1` at `∞` and to `1` at `-∞`.
* `TauCeti.Examples.SteinBounds.isLUB_abs_steinSolution_abs_sub_one`: the supremum of the absolute
  value of that Stein solution is `1`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Lemma 2.5.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, (1.6) and Theorem 1.1.
-/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology NNReal

public section

namespace TauCeti.Examples.SteinBounds

/-! ### Lipschitz test functions -/

/-- **`h(x) = x` attains `|f_h| ≤ K`.** The identity is `1`-Lipschitz and its Stein solution is
the constant `-1`. -/
example (w : ℝ) : LipschitzWith 1 (id : ℝ → ℝ) ∧ |steinSolution id w| = 1 :=
  ⟨LipschitzWith.id, by simp⟩

/-- **`h(x) = -|x|` attains `|f_h′| ≤ √(2/π) K`.** The test function is `1`-Lipschitz, its
Gaussian mean is `-E|Z| = -√(2/π)`, and its Stein solution has derivative `√(2/π)` at `0`. -/
example : LipschitzWith 1 (fun x : ℝ => -|x|) ∧ ∫ x, -|x| ∂gaussianReal 0 1 = -√(2 / π) ∧
    deriv (steinSolution fun x => -|x|) 0 = √(2 / π) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (LipschitzWith.dist_left (0 : ℝ)).neg
    simp only [Real.dist_eq, sub_zero] at h
    exact h
  · rw [integral_neg]
    simpa using integral_abs_gaussianReal 1
  · have he : (fun x : ℝ => -|x|) = (-1 : ℝ) • fun t => |t - 0| := by
      ext x
      simp
    rw [he, steinSolution_smul, neg_one_smul, deriv.neg, deriv_steinSolution_abs_sub,
      steinDerivativeEnvelope_zero, neg_neg]

/-- **The Stein solution at infinity.** Let `h` be `K`-Lipschitz and let `l` be a filter
converging to infinity. If `(h(w) - ∫ h dγ) / w` tends to `L` along `l`, then `f_h(w)` tends to
`-L`: by the Stein equation, `f_h(w) + (h(w) - ∫ h dγ) / w = f_h′(w) / w` for `w ≠ 0`, and `f_h′`
is bounded. -/
private theorem tendsto_steinSolution_of_tendsto_div {K : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith K h) {l : Filter ℝ} (hl : l ≤ cocompact ℝ) {L : ℝ}
    (hq : Tendsto (fun w => (h w - ∫ x, h x ∂gaussianReal 0 1) / w) l (𝓝 L)) :
    Tendsto (steinSolution h) l (𝓝 (-L)) := by
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hh
  have hinv : Tendsto (fun w : ℝ => w⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [← Metric.cobounded_eq_cocompact] using tendsto_inv₀_cobounded
  have hbdd : IsBoundedUnder (· ≤ ·) (cocompact ℝ) (norm ∘ deriv (steinSolution h)) :=
    isBoundedUnder_of ⟨K * √(2 / π), fun w => abs_deriv_steinSolution_le hh w⟩
  have hrem : Tendsto (fun w => steinSolution h w + (h w - ∫ x, h x ∂gaussianReal 0 1) / w)
      (cocompact ℝ) (𝓝 0) := by
    refine (hinv.zero_mul_isBoundedUnder_le hbdd).congr' ?_
    filter_upwards [(hasBasis_cocompact.mem_iff.2 ⟨{0}, isCompact_singleton, subset_rfl⟩)]
      with w hw
    have hw0 : w ≠ 0 := hw
    rw [deriv_steinSolution hint hh.continuous.continuousAt]
    field_simp
    ring
  have h := (hrem.mono_left hl).sub hq
  rw [zero_sub] at h
  exact h.congr fun w => add_sub_cancel_right _ _

/-- The test function `h(x) = |x - 1|` is `1`-Lipschitz. -/
private theorem lipschitzWith_abs_sub_one : LipschitzWith 1 (fun x : ℝ => |x - 1|) := by
  simpa only [Real.dist_eq] using LipschitzWith.dist_left (1 : ℝ)

/-- The Stein solution of `h(x) = |x - 1|` tends to `-1` as `w → ∞`, since `h(w) = w - 1` there. -/
theorem tendsto_steinSolution_abs_sub_one_atTop :
    Tendsto (steinSolution fun x => |x - 1|) atTop (𝓝 (-1)) := by
  refine tendsto_steinSolution_of_tendsto_div lipschitzWith_abs_sub_one atTop_le_cocompact ?_
  set c := ∫ x, |x - 1| ∂gaussianReal 0 1
  -- for `w ≥ 1`, `(h(w) - c) / w = 1 - (1 + c) / w`
  have h₁ : Tendsto (fun w : ℝ => 1 - (1 + c) * w⁻¹) atTop (𝓝 (1 - (1 + c) * 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
  rw [mul_zero, sub_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  rw [abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- The Stein solution of `h(x) = |x - 1|` tends to `1` as `w → -∞`, since `h(w) = 1 - w`
there. -/
theorem tendsto_steinSolution_abs_sub_one_atBot :
    Tendsto (steinSolution fun x => |x - 1|) atBot (𝓝 1) := by
  refine neg_neg (1 : ℝ) ▸
    tendsto_steinSolution_of_tendsto_div lipschitzWith_abs_sub_one atBot_le_cocompact ?_
  set c := ∫ x, |x - 1| ∂gaussianReal 0 1
  -- for `w ≤ -1`, `(h(w) - c) / w = (1 - c) / w - 1`
  have h₁ : Tendsto (fun w : ℝ => (1 - c) * w⁻¹ - 1) atBot (𝓝 ((1 - c) * 0 - 1)) :=
    (tendsto_inv_atBot_zero.const_mul _).sub tendsto_const_nhds
  rw [mul_zero, zero_sub] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_le_atBot (-1)] with w hw
  have hw0 : w ≠ 0 := by linarith
  rw [abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- **`h(x) = |x - 1|` approaches `|f_h| ≤ K`.** The test function is `1`-Lipschitz and not
affine, and the supremum of `|f_h|` is exactly `1 = K`: it is at most `1` by
`TauCeti.Probability.abs_steinSolution_le`, and `f_h` tends to `1` at `-∞`. -/
theorem isLUB_abs_steinSolution_abs_sub_one :
    IsLUB (range fun w => |steinSolution (fun x => |x - 1|) w|) 1 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨w, rfl⟩
    simpa using abs_steinSolution_le lipschitzWith_abs_sub_one w
  · have h := tendsto_steinSolution_abs_sub_one_atBot.abs
    rw [abs_one] at h
    exact le_of_tendsto' h fun w => hb ⟨w, rfl⟩

/-- **`K = 0`.** A constant test function is `0`-Lipschitz and its Stein solution vanishes, so
all the bounds read `0`. -/
example (c : ℝ) : LipschitzWith 0 (fun _ : ℝ => c) ∧ steinSolution (fun _ => c) = 0 :=
  ⟨LipschitzWith.const c, steinSolution_const c⟩

/-! ### Smooth test functions -/

/-- A `C^(k+1)` function has differentiable iterated derivatives of the orders `j ≤ k`, which is
the differentiability hypothesis of Daly's bound. -/
private theorem differentiable_iteratedDeriv {h : ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ (k + 1) h) :
    ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h) :=
  fun j hj => hh.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj)

/-- **`h(x) = x²`, `k = 1`.** Here `h^(2) ≡ 2`, so `b - a = 0` and Daly's bound forces
`f_h^(3) ≡ 0`, in agreement with `f_h(w) = -w`. -/
example (w : ℝ) : iteratedDeriv 3 (steinSolution fun x => x ^ 2) w = 0 := by
  have h := abs_iteratedDeriv_steinSolution_le (k := 1) (a := 2) (b := 2)
    (differentiable_iteratedDeriv (contDiff_id.pow 2)) (fun x => by simp) w
  rw [sub_self] at h
  exact abs_nonpos_iff.1 h

/-- **`h(x) = sin x`, `k = 1`.** Here `h^(2) = -sin` takes values in `[-1, 1]`, so
`|f_h^(3)| ≤ 2`. -/
example (w : ℝ) : |iteratedDeriv 3 (steinSolution sin) w| ≤ 2 := by
  have h := abs_iteratedDeriv_steinSolution_le (k := 1) (a := -1) (b := 1)
    (differentiable_iteratedDeriv contDiff_sin)
    (fun x => by
      rw [show iteratedDeriv 2 sin x = -sin x by simp [iteratedDeriv_add_one_sin]]
      constructor <;> linarith [neg_one_le_sin x, sin_le_one x]) w
  norm_num at h
  exact h

/-- **`h(x) = sin 3x`, `k = 1`.** Here `h^(2)(x) = -9 sin 3x` takes values in `[-9, 9]`, so
`|f_h^(3)| ≤ 18`. -/
example (w : ℝ) : |iteratedDeriv 3 (steinSolution fun x => sin (3 * x)) w| ≤ 18 := by
  have hd : iteratedDeriv 2 (fun x => sin (3 * x)) = fun x => -(9 * sin (3 * x)) := by
    rw [iteratedDeriv_comp_const_mul contDiff_sin]
    ext x
    simp [iteratedDeriv_add_one_sin]
    norm_num
  have h := abs_iteratedDeriv_steinSolution_le (h := fun x => sin (3 * x)) (k := 1) (a := -9)
    (b := 9) (differentiable_iteratedDeriv (by fun_prop))
    (fun x => by
      rw [hd]
      constructor <;> linarith [neg_one_le_sin (3 * x), sin_le_one (3 * x)]) w
  norm_num at h
  exact h

/-- The second derivative of `log cosh` is `1 / cosh²`. -/
private theorem iteratedDeriv_two_log_cosh :
    iteratedDeriv 2 (fun x => log (cosh x)) = fun x => 1 / cosh x ^ 2 := by
  have h₁ : deriv (fun x => log (cosh x)) = fun x => sinh x / cosh x :=
    funext fun x => ((hasDerivAt_cosh x).log (cosh_pos x).ne').deriv
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
  have hc := (cosh_pos x).ne'
  refine ((hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) hc).deriv.trans ?_
  field_simp
  linear_combination cosh_sq x

/-- **`h(x) = log cosh x`, `k = 1`.** Here `h^(2) = 1 / cosh²` takes values in `(0, 1]` and equals
`1` at `0`, so `|f_h^(3)| ≤ 1`, half of the cruder bound `2 sup |h^(2)| = 2`. -/
example (w : ℝ) :
    (∀ x, iteratedDeriv 2 (fun x => log (cosh x)) x ∈ Ioc 0 1) ∧
      iteratedDeriv 2 (fun x => log (cosh x)) 0 = 1 ∧
      |iteratedDeriv 3 (steinSolution fun x => log (cosh x)) w| ≤ 1 := by
  have hmem (x : ℝ) : iteratedDeriv 2 (fun x => log (cosh x)) x ∈ Ioc 0 1 := by
    rw [iteratedDeriv_two_log_cosh]
    have h1 := one_le_cosh x
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  refine ⟨hmem, by simp [iteratedDeriv_two_log_cosh], ?_⟩
  have h := abs_iteratedDeriv_steinSolution_le (k := 1) (a := 0) (b := 1)
    (differentiable_iteratedDeriv (contDiff_cosh.log fun x => (cosh_pos x).ne'))
    (fun x => Ioc_subset_Icc_self (hmem x)) w
  rwa [sub_zero] at h

/-- The third derivative of `arctan` is `x ↦ (6x² - 2) / (1 + x²)³`. -/
private theorem iteratedDeriv_three_arctan :
    iteratedDeriv 3 arctan = fun x => (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3 := by
  have h₂ : deriv (fun x : ℝ => 1 / (1 + x ^ 2)) = fun x => -(2 * x) / (1 + x ^ 2) ^ 2 := by
    ext x
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_pow 2 x).const_add 1)
      hx).deriv.trans ?_
    field_simp
    ring
  ext x
  have hx : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_arctan, h₂]
  refine ((((hasDerivAt_id' x).const_mul 2).fun_neg).fun_div
    (((hasDerivAt_pow 2 x).const_add 1).fun_pow 2) hx).deriv.trans ?_
  field_simp
  ring

/-- **`h(x) = arctan x`, `k = 2`.** Here `h^(3)(x) = (6x² - 2) / (1 + x²)³` takes values in
`[-2, 1/2]`, the value `-2` at `0` and `1/2` at `1`, so `|f_h^(4)| ≤ 5/2`. -/
example (w : ℝ) :
    (∀ x, iteratedDeriv 3 arctan x ∈ Icc (-2) (1 / 2)) ∧ iteratedDeriv 3 arctan 0 = -2 ∧
      iteratedDeriv 3 arctan 1 = 1 / 2 ∧ |iteratedDeriv 4 (steinSolution arctan) w| ≤ 5 / 2 := by
  have hmem (x : ℝ) : iteratedDeriv 3 arctan x ∈ Icc (-2) (1 / 2) := by
    rw [iteratedDeriv_three_arctan]
    have hx : 0 < (1 + x ^ 2) ^ 3 := by positivity
    refine ⟨(le_div_iff₀ hx).2 ?_, (div_le_iff₀ hx).2 ?_⟩
    · nlinarith [sq_nonneg x, pow_nonneg (sq_nonneg x) 2, pow_nonneg (sq_nonneg x) 3]
    · nlinarith [mul_nonneg (sq_nonneg (x ^ 2 - 1)) (by positivity : (0 : ℝ) ≤ x ^ 2 + 5)]
  refine ⟨hmem, by norm_num [iteratedDeriv_three_arctan], by norm_num [iteratedDeriv_three_arctan],
    ?_⟩
  have h := abs_iteratedDeriv_steinSolution_le (k := 2)
    (differentiable_iteratedDeriv contDiff_arctan) hmem w
  norm_num at h
  exact h

end TauCeti.Examples.SteinBounds
