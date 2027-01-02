/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Fable 5, Claude Opus 4.8, Claude Opus 5
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.RingTheory.Binomial

/-!
# Weighted square-root bounds, derivatives and regularity

The remainder after subtracting the tangent to `1 / √(1 + x)` at zero is nonnegative
and bounded by `x ^ 2` for nonnegative `x`.

This file records a weighted form `|√t - √s| max (√t) (√s) ^ γ ≤ |t - s| ^ ((1 + γ) / 2)` for
`0 ≤ γ ≤ 1` of the `1/2`-Hölder bound for the square root, the derivatives of `x ↦ √(x² + p)`,
`t ↦ √(f(t)² + g(t)²)` for `f`, `g` differentiable at the point, `t ↦ √(a + 2 t b + t² c)` at
`0`, `x ↦ β x + √(x² + p)`, `t ↦ t + √(t² + p)`, `y ↦ α / (β y + √(y² + c))`, `y ↦ √(a / y)`,
`y ↦ log (a / y) / √(a / y)` and `y ↦ 2 (log (a / y) + 2) / √(a / y)`,
that `1 / √(1 + f²)` is as smooth as `f`, that `t ↦ √(1 + t²)` is smooth and strictly convex
with explicit first two derivatives and graph curvature, that `t ↦ δ √(1 + t²)` has slope at most
`|δ|`, that the radial profile `t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function supported in `(0, ∞)`
is `C^k`, and the Gaussian normalization `√(4 / π) = 2 / √π`, and the chain rule
`d√f = (2 √f)⁻¹ df` for every real function `f` on a real normed space. The elementary
square-root bounds, identities and limits that need no `rpow`, `π`, or calculus are in
`TauCeti.Analysis.Real.Sqrt`.

## Main results

* `Real.abs_sqrt_sub_sqrt_mul_max_rpow_le`: for `0 ≤ γ ≤ 1`, the weighted bound
  `|√t - √s| max (√t) (√s) ^ γ ≤ |t - s| ^ ((1 + γ) / 2)`.
* `ContDiff.inv_sqrt_one_add_sq`: `x ↦ 1 / √(1 + f(x)²)` is as smooth as `f`.
* `Real.contDiff_sqrt_one_add_sq`: `t ↦ √(1 + t²)` is smooth.
* `Real.abs_deriv_mul_sqrt_one_add_sq_le`: the slope of `t ↦ δ √(1 + t²)` is at most `|δ|`.
* `Real.contDiff_div_sqrt_pow`: if `ψ` is `C^k` with support in `(0, ∞)`, then
  `t ↦ ψ (√t) / (√t) ^ n` is `C^k`.
* `Real.hasDerivAt_sqrt_one_sub_sq_pow`: the derivative of `t ↦ √(1 - t²)^m` on `(-1, 1)`.
* `Real.hasDerivAt_sqrt_sq_add`, `Real.hasDerivAt_mul_add_sqrt_sq_add`: the derivatives of
  `x ↦ √(x² + p)` and `x ↦ β x + √(x² + p)` wherever `t² + p ≠ 0`.
* `Real.hasDerivAt_sqrt_quadratic`: the derivative `b / √a` at `0` of `t ↦ √(a + 2 t b + t² c)`,
  where `b = 0` and `c ≤ 0` if `a = 0`.
* `HasDerivAt.sqrt_sq_add_sq`: if `f` and `g` have derivatives `f'` and `g'` at `x` and
  `f(x)² + g(x)² ≠ 0`, then `t ↦ √(f(t)² + g(t)²)` has derivative
  `(f(x) f' + g(x) g') / √(f(x)² + g(x)²)` at `x`.
* `Real.hasDerivAt_sqrt_one_add_sq`, `Real.iter_deriv_two_sqrt_one_add_sq`: the first and second
  derivatives `x / √(1 + x²)` and `(1 + x²)^{-3/2}` of `x ↦ √(1 + x²)`.
* `Real.strictConvexOn_sqrt_one_add_sq`: `x ↦ √(1 + x²)` is strictly convex on `ℝ`.
* `Real.curvature_sqrt_one_add_sq`: the curvature `w'' / (1 + w'²)^{3/2}` of the graph of
  `w(x) = √(1 + x²)` is `(1 + 2x²)^{-3/2}`.
* `Real.hasDerivAt_add_sqrt_sq_add`: the substitution `t ↦ t + √(t² + p)` has an explicit
  derivative wherever `t² + p > 0`.
* `Real.hasDerivAt_div_mul_add_sqrt_sq_add`: the function `y ↦ α / (β y + √(y² + c))` has an
  explicit derivative where `y² + c` and the denominator do not vanish.
* `Real.hasDerivAt_inv_sqrt_one_add`: the derivative of `r ↦ (√(1 + r))⁻¹` is
  `-((√(1 + r))⁻¹ / (2 (1 + r)))` where `1 + r ≠ 0`.
* `Real.hasDerivAt_sqrt_div`: the derivative of `y ↦ √(a / y)` wherever `y ≠ 0`.
* `Real.hasDerivAt_log_div_div_sqrt_div`: the derivative `(log (a / x) - 2) / (2 x √(a / x))` of
  `y ↦ log (a / y) / √(a / y)` wherever `x ≠ 0`.
* `Real.hasDerivAt_two_mul_log_div_add_two_div_sqrt_div`: `y ↦ 2 (log (a / y) + 2) / √(a / y)` is
  a primitive of `y ↦ log (a / y) / √(a / y) / y` on each half-line `y > 0` and `y < 0`.
* `Real.sqrt_mul_rpow`: `√(c b ^ y) = √c b ^ (y / 2)` for `0 ≤ b`.
* `Real.isBigO_sqrt_one_add_sub`: `√(1 + δ) = 1 + δ / 2 - δ² / 8 + O(δ³)` along a function `δ` that
  tends to `0`.
* `TauCeti.sqrt_four_div_pi`: `√(4/π) = 2/√π`.
* `TauCeti.fderiv_sqrt_comp`: the chain rule `d√f = (2 √f)⁻¹ df`, for every real function `f`.

## References

`Real.hasDerivAt_add_sqrt_sq_add` is extracted from, and its proof adapted from, Jeremy Tan's
[Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
`376352b6e080265bc0380074baaf9aafa0b70a80`.

`Real.hasDerivAt_div_mul_add_sqrt_sq_add` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

open scoped Topology

namespace Real

/-- **A weighted Hölder bound for the square root.** For all reals `t` and `s` and `0 ≤ γ ≤ 1`,
`|√t - √s| max (√t) (√s) ^ γ ≤ |t - s| ^ ((1 + γ) / 2)`. At `γ = 0` this is the `1/2`-Hölder
bound `Real.abs_sqrt_sub_sqrt_le`. It is the time increment of a parabolic rescaling `x - √t y`
against a `γ`-Hölder modulus, as in the temporal Hölder estimate of heat potentials of `C^{1,γ}`
data. -/
theorem abs_sqrt_sub_sqrt_mul_max_rpow_le (t s : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |√t - √s| * max √t √s ^ γ ≤ |t - s| ^ ((1 + γ) / 2) := by
  -- First the bound `|a - b| max a b ^ γ ≤ |a² - b²| ^ ((1 + γ) / 2)` for `a, b ≥ 0`.
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      |a - b| * max a b ^ γ ≤ |a ^ 2 - b ^ 2| ^ ((1 + γ) / 2) := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · simpa [abs_sub_comm, max_comm] using this hb ha (le_of_not_ge hab)
    rcases (add_nonneg ha hb).eq_or_lt with hs | hs
    · obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      simp only [sub_self, abs_zero, zero_mul]
      positivity
    have hd : 0 ≤ a - b := sub_nonneg.2 hab
    rw [abs_of_nonneg hd, max_eq_left hab, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
      abs_of_nonneg (mul_nonneg hd hs.le), mul_rpow hd hs.le]
    -- Split `a - b = (a - b) ^ ((1 + γ) / 2) (a - b) ^ ((1 - γ) / 2)` and use `a - b ≤ a + b`.
    have he : (1 + γ) / 2 + (1 - γ) / 2 = 1 := by ring
    have h₁ : a - b ≤ (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 - γ) / 2) := by
      calc a - b = (a - b) ^ ((1 + γ) / 2) * (a - b) ^ ((1 - γ) / 2) := by
            rw [← rpow_add' hd (by rw [he]; exact one_ne_zero), he, rpow_one]
        _ ≤ _ := by gcongr; linarith
    have h₂ : a ^ γ ≤ (a + b) ^ γ := by gcongr; linarith
    calc (a - b) * a ^ γ
        ≤ (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 - γ) / 2) * (a + b) ^ γ := by gcongr
      _ = (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 + γ) / 2) := by
          rw [mul_assoc, ← rpow_add hs, show (1 - γ) / 2 + γ = (1 + γ) / 2 by ring]
  refine (key (sqrt_nonneg t) (sqrt_nonneg s)).trans
    (rpow_le_rpow (abs_nonneg _) ?_ (by positivity))
  rw [sq_sqrt', sq_sqrt']
  exact abs_max_sub_max_le_abs t s 0

/-- The function `x ↦ 1 / √(1 + f(x)²)` is as smooth as `f`. -/
theorem _root_.ContDiff.inv_sqrt_one_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x ↦ (√(1 + f x ^ 2))⁻¹ :=
  ((contDiff_const.add (hf.pow 2)).sqrt fun _ ↦ by positivity).inv fun _ ↦ by positivity

/-- The function `t ↦ √(1 + t²)` is smooth. -/
theorem contDiff_sqrt_one_add_sq {n : WithTop ℕ∞} : ContDiff ℝ n fun t : ℝ ↦ √(1 + t ^ 2) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity

/-- The slope of `t ↦ δ √(1 + t²)` has absolute value at most `|δ|`, since `t ↦ √(1 + t²)` is
`1`-Lipschitz. For small `|δ|` this makes `e^{δ √(1 + t²)}` an admissible weight, comparable to
`e^{δ |t|}`, in weighted estimates that require a bounded slope. -/
theorem abs_deriv_mul_sqrt_one_add_sq_le (δ t : ℝ) :
    |deriv (fun t ↦ δ * √(1 + t ^ 2)) t| ≤ |δ| := by
  have h : LipschitzWith ‖δ‖₊ fun t : ℝ ↦ δ * √(1 + t ^ 2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq, dist_eq, ← mul_sub, abs_mul, coe_nnNorm, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub zero_le_one a b) (abs_nonneg δ)
  simpa using norm_deriv_le_of_lipschitz (x₀ := t) h

/-- The radial profile `t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function `ψ` supported in `(0, ∞)` is
`C^k`. -/
lemma contDiff_div_sqrt_pow {k : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψs : tsupport ψ ⊆ Set.Ioi 0) (n : ℕ) : ContDiff ℝ k fun t ↦ ψ (√t) / (√t) ^ n := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : √t ∈ tsupport ψ
  · have ht0 : 0 < t := sqrt_pos.mp (hψs ht)
    exact ((hψ.contDiffAt.comp t (contDiffAt_sqrt ht0.ne')).div
      ((contDiffAt_sqrt ht0.ne').pow _) (pow_ne_zero _ (sqrt_pos.mpr ht0).ne'))
  · have hev : ∀ᶠ s in 𝓝 t, ψ (√s) / (√s) ^ n = 0 := by
      have : ∀ᶠ s in 𝓝 t, √s ∉ tsupport ψ :=
        continuous_sqrt.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ht)
      filter_upwards [this] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- The derivative of a natural power of `√(1 - x²)` on `(-1, 1)`, expressed as a
multiple of the same power. -/
theorem hasDerivAt_sqrt_one_sub_sq_pow {x : ℝ} (m : ℕ) (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t : ℝ => √(1 - t ^ 2) ^ m)
      (-(m : ℝ) * x / (1 - x ^ 2) * √(1 - x ^ 2) ^ m) x := by
  have hd := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hx.ne'
  cases m with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n =>
    refine (hd.fun_pow (n + 1)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ _ n]
    field_simp
    rw [Real.sq_sqrt hx.le]
    ring

/-- The derivative of `x ↦ √(x² + p)` at a point `t` where `t² + p ≠ 0`. Where `t² + p < 0`
the function vanishes near `t`, matching the junk value `t / √(t² + p) = 0`. -/
theorem hasDerivAt_sqrt_sq_add {p : ℝ} (t : ℝ) (h : t ^ 2 + p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + p)) (t / √(t ^ 2 + p)) t :=
  (((hasDerivAt_pow 2 t).add_const p).sqrt h).congr_deriv
    (by norm_num [mul_div_mul_left _ _ (two_ne_zero' ℝ)])

/-- The derivative at `0` of `t ↦ √(a + 2 t b + t² c)` is `b / √a`, provided `b = 0` and `c ≤ 0`
when `a = 0`. Where `a < 0` the function vanishes near `0`, matching the junk value `b / √a = 0`;
where `a = 0` the hypothesis makes it vanish identically. -/
theorem hasDerivAt_sqrt_quadratic {a b c : ℝ} (h : a = 0 → b = 0 ∧ c ≤ 0) :
    HasDerivAt (fun t : ℝ ↦ √(a + 2 * t * b + t ^ 2 * c)) (b / √a) 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨rfl, hc⟩ := h rfl
    have h0 : (fun t : ℝ ↦ √(0 + 2 * t * 0 + t ^ 2 * c)) = fun _ ↦ 0 := funext fun t ↦ by
      simpa using sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hc)
    rw [h0, sqrt_zero, zero_div]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have h1 : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b) (2 * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const b).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
    have hd : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b + t ^ 2 * c) (2 * b) 0 := by
      simpa using h1.fun_add h2
    refine (hd.sqrt (by simpa using ha)).congr_deriv ?_
    simp [mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- If `f` and `g` have derivatives `f'` and `g'` at `x` and `f(x)² + g(x)² ≠ 0`, then
`t ↦ √(f(t)² + g(t)²)` has derivative `(f(x) f' + g(x) g') / √(f(x)² + g(x)²)` at `x`. -/
theorem _root_.HasDerivAt.sqrt_sq_add_sq {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (h : f x ^ 2 + g x ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ √(f t ^ 2 + g t ^ 2))
      ((f x * f' + g x * g') / √(f x ^ 2 + g x ^ 2)) x := by
  have hs : √(f x ^ 2 + g x ^ 2) ≠ 0 :=
    sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) h.symm)
  refine (((hf.pow 2).add (hg.pow 2)).sqrt h).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of `x ↦ √(1 + x²)` is `x / √(1 + x²)`. -/
theorem hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
  simpa only [add_comm] using hasDerivAt_sqrt_sq_add (p := 1) x (by positivity)

/-- The second derivative of `x ↦ √(1 + x²)` is `(1 + x²)^{-3/2}`. -/
theorem iter_deriv_two_sqrt_one_add_sq (x : ℝ) :
    deriv^[2] (fun x : ℝ ↦ √(1 + x ^ 2)) x = (√(1 + x ^ 2) ^ 3)⁻¹ := by
  have hd : deriv (fun x : ℝ ↦ √(1 + x ^ 2)) = fun x ↦ x / √(1 + x ^ 2) :=
    funext fun x ↦ (hasDerivAt_sqrt_one_add_sq x).deriv
  have hpos : 0 < √(1 + x ^ 2) := sqrt_pos.2 (by positivity)
  have h := (hasDerivAt_id' x).fun_div (hasDerivAt_sqrt_one_add_sq x) hpos.ne'
  rw [Function.iterate_succ_apply, Function.iterate_one, hd, h.deriv]
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  field_simp
  linear_combination hs

/-- The function `x ↦ √(1 + x²)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_sqrt_one_add_sq : StrictConvexOn ℝ Set.univ fun x : ℝ ↦ √(1 + x ^ 2) :=
  strictConvexOn_univ_of_deriv2_pos (contDiff_sqrt_one_add_sq (n := 0)).continuous fun x ↦ by
    rw [iter_deriv_two_sqrt_one_add_sq]
    positivity

/-- The curvature `w'' / (1 + w'²)^{3/2}` of the graph of `w(x) = √(1 + x²)` at `x` is
`(1 + 2x²)^{-3/2}`. -/
theorem curvature_sqrt_one_add_sq (x : ℝ) :
    deriv^[2] (fun x : ℝ ↦ √(1 + x ^ 2)) x /
        √(1 + deriv (fun x : ℝ ↦ √(1 + x ^ 2)) x ^ 2) ^ 3 =
      (√(1 + 2 * x ^ 2) ^ 3)⁻¹ := by
  rw [iter_deriv_two_sqrt_one_add_sq, (hasDerivAt_sqrt_one_add_sq x).deriv]
  have hpos : 0 < √(1 + x ^ 2) := sqrt_pos.2 (by positivity)
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  have ht : √(1 + (x / √(1 + x ^ 2)) ^ 2) = √(1 + 2 * x ^ 2) / √(1 + x ^ 2) := by
    have h2 : 1 + (x / √(1 + x ^ 2)) ^ 2 = (1 + 2 * x ^ 2) / √(1 + x ^ 2) ^ 2 := by
      rw [div_pow, hs]
      field_simp
      ring
    rw [h2, sqrt_div (by positivity), sqrt_sq hpos.le]
  rw [ht]
  field_simp

/-- The derivative of `x ↦ β x + √(x² + p)` at a point `t` where `t² + p ≠ 0`. -/
theorem hasDerivAt_mul_add_sqrt_sq_add (β : ℝ) {p : ℝ} (t : ℝ) (h : t ^ 2 + p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ β * x + √(x ^ 2 + p)) (β + t / √(t ^ 2 + p)) t :=
  (((hasDerivAt_id t).const_mul β).add (hasDerivAt_sqrt_sq_add t h)).congr_deriv (by simp)

/-- The derivative of `t ↦ t + √(t² + p)` at a point `t` where `0 < t² + p`. -/
theorem hasDerivAt_add_sqrt_sq_add {p : ℝ} (t : ℝ) (h : 0 < t ^ 2 + p) :
    HasDerivAt (fun t : ℝ ↦ t + √(t ^ 2 + p)) ((t + √(t ^ 2 + p)) / √(t ^ 2 + p)) t := by
  convert hasDerivAt_mul_add_sqrt_sq_add 1 t h.ne' using 1
  · simp only [one_mul]
  · rw [add_div, div_self (sqrt_pos.2 h).ne']
    ring

/-- The derivative of `y ↦ α / (β y + √(y² + c))` at a point where `y² + c` and the denominator
do not vanish. -/
theorem hasDerivAt_div_mul_add_sqrt_sq_add (α β c : ℝ) {y : ℝ} (hyc : y ^ 2 + c ≠ 0)
    (hy : β * y + √(y ^ 2 + c) ≠ 0) :
    HasDerivAt (fun y => α / (β * y + √(y ^ 2 + c)))
      (-α * (β + y / √(y ^ 2 + c)) / (β * y + √(y ^ 2 + c)) ^ 2) y := by
  have := (hasDerivAt_const y α).div (hasDerivAt_mul_add_sqrt_sq_add β y hyc) hy
  refine this.congr_deriv ?_
  ring

/-- The derivative of `r ↦ (√(1 + r))⁻¹` at a point where `1 + r` does not vanish. For
`1 + x < 0` both sides vanish, since the square root is `0` on nonpositive reals. -/
theorem hasDerivAt_inv_sqrt_one_add {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun r ↦ (√(1 + r))⁻¹) (-((√(1 + x))⁻¹ / (2 * (1 + x)))) x := by
  rcases hx.lt_or_gt with hx | hx
  · rw [sqrt_eq_zero'.2 hx.le, inv_zero, zero_div, neg_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show x < -1 by linarith)] with r hr
    rw [sqrt_eq_zero'.2 (by linarith), inv_zero]
  · have hs : 0 < √(1 + x) := sqrt_pos.2 hx
    refine ((((hasDerivAt_id' x).const_add 1).sqrt hx.ne').inv hs.ne').congr_deriv ?_
    field_simp
    rw [sq_sqrt hx.le]

/-- The derivative of `y ↦ √(a / y)` at a point `x ≠ 0` is `-√(a / x) / (2x)`. Where `a / x < 0`
the function vanishes near `x`, matching the junk value `√(a / x) = 0`. -/
theorem hasDerivAt_sqrt_div (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ √(a / y)) (-(√(a / x) / (2 * x))) x := by
  by_cases ha : a = 0
  · simpa [ha] using hasDerivAt_const x (0 : ℝ)
  refine (((hasDerivAt_const x a).div (hasDerivAt_id' x) hx).sqrt
    (div_ne_zero ha hx)).congr_deriv ?_
  rw [Pi.div_apply]
  -- Both sides are `-(a / x) / √(a / x) / (2x)`, and `(a / x) / √(a / x) = √(a / x)`.
  conv_rhs => rw [← div_sqrt (x := a / x)]
  field_simp
  ring

/-- Where `a / x ≤ 0`, the function `y ↦ √(a / y)` vanishes near `x ≠ 0`. -/
private theorem eventually_sqrt_div_eq_zero {a x : ℝ} (hx : x ≠ 0) (h : a / x ≤ 0) :
    ∀ᶠ y in 𝓝 x, √(a / y) = 0 := by
  rcases h.lt_or_eq with h | h
  · have hc : ContinuousAt (fun y ↦ a / y) x := continuousAt_const.div continuousAt_id hx
    filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
    exact sqrt_eq_zero_of_nonpos hy.le
  · obtain rfl : a = 0 := by simpa [hx] using h
    simp

/-- The derivative of `y ↦ log (a / y) / √(a / y)` at a point `x ≠ 0` is
`(log (a / x) - 2) / (2 x √(a / x))`. For `0 < x` the function is therefore nondecreasing where
`a / x ≥ e²`. Where `a / x ≤ 0` the function vanishes near `x`, matching the junk value
`√(a / x) = 0`. -/
theorem hasDerivAt_log_div_div_sqrt_div (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ log (a / y) / √(a / y)) ((log (a / x) - 2) / (2 * x * √(a / x))) x := by
  rcases le_or_gt (a / x) 0 with h | h
  · rw [sqrt_eq_zero_of_nonpos h, mul_zero, div_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_sqrt_div_eq_zero hx h).mono fun y hy ↦ by simp [hy])
  have hs : √(a / x) ≠ 0 := (sqrt_pos.2 h).ne'
  refine ((hasDerivAt_log_const_div (div_ne_zero_iff.1 h.ne').1 hx).div
    (hasDerivAt_sqrt_div a hx) hs).congr_deriv ?_
  field_simp
  ring

/-- At a point `x ≠ 0`, the function `y ↦ 2 (log (a / y) + 2) / √(a / y)` has derivative
`log (a / x) / √(a / x) / x`. In the variable `u = a / y` this is the primitive
`∫ log u · u ^ (-3 / 2) du = -2 (log u + 2) / √u`. Where `a / x ≤ 0` the function vanishes near
`x`, matching the junk value `√(a / x) = 0`. -/
theorem hasDerivAt_two_mul_log_div_add_two_div_sqrt_div (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ 2 * (log (a / y) + 2) / √(a / y)) (log (a / x) / √(a / x) / x) x := by
  rcases le_or_gt (a / x) 0 with h | h
  · rw [sqrt_eq_zero_of_nonpos h, div_zero, zero_div]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_sqrt_div_eq_zero hx h).mono fun y hy ↦ by simp [hy])
  have hs : √(a / x) ≠ 0 := (sqrt_pos.2 h).ne'
  refine ((((hasDerivAt_log_const_div (div_ne_zero_iff.1 h.ne').1 hx).add_const 2).const_mul 2).div
    (hasDerivAt_sqrt_div a hx) hs).congr_deriv ?_
  field_simp
  ring

/-- The square root of `c b ^ y` for a nonnegative base `b` is `√c b ^ (y / 2)`, for every real
`c`. -/
theorem sqrt_mul_rpow (c : ℝ) {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    √(c * b ^ y) = √c * b ^ (y / 2) := by
  rw [sqrt_mul' c (rpow_nonneg hb y), sqrt_eq_rpow (b ^ y), ← rpow_mul hb, mul_one_div]

open Asymptotics Filter in
/-- The Taylor expansion of `√(1 + ·)` at `0` to second order, along a function that tends
to `0`. It is the case of exponent `1 / 2` of the binomial expansion
`TauCeti.exists_abs_one_add_rpow_sub_sum_le`. -/
theorem isBigO_sqrt_one_add_sub {α : Type*} {l : Filter α} {δ : α → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) :
    (fun a ↦ √(1 + δ a) - (1 + δ a / 2 - δ a ^ 2 / 8)) =O[l] fun a ↦ δ a ^ 3 := by
  obtain ⟨A, ε, hε, hA⟩ := TauCeti.exists_abs_one_add_rpow_sub_sum_le (1 / 2) 3
  refine IsBigO.of_bound A ?_
  have h : ∀ᶠ a in l, |δ a| < ε := by
    simpa using hδ.abs.eventually_lt_const (show |(0 : ℝ)| < ε by simpa using hε)
  filter_upwards [h] with a ha
  rw [norm_pow, norm_eq_abs, norm_eq_abs, sqrt_eq_rpow]
  refine (hA (δ a) ha).trans_eq' ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
    Ring.choose_one_right, TauCeti.Ring.choose_two_right]
  ring_nf

/-- An exact expression for the error in the linear approximation to the reciprocal square
root at one. -/
theorem one_div_sqrt_one_add_sub_one_add_half_eq {x : ℝ} (hx : -1 < x) :
    1 / √(1 + x) - 1 + x / 2 =
      x ^ 2 * ((√(1 + x) + 2) / (2 * √(1 + x) * (√(1 + x) + 1) ^ 2)) := by
  generalize hy : √(1 + x) = y
  have : 0 < y := hy ▸ sqrt_pos.2 (by linarith)
  have hysq : y ^ 2 = 1 + x := hy ▸ sq_sqrt (by linarith)
  rw [← show y ^ 2 - 1 = x by linarith]
  field_simp
  ring

/-- The reciprocal square root lies above its tangent at one on its positive domain. -/
theorem one_div_sqrt_one_add_sub_one_add_half_nonneg {x : ℝ} (hx : -1 < x) :
    0 ≤ 1 / √(1 + x) - 1 + x / 2 := by
  rw [one_div_sqrt_one_add_sub_one_add_half_eq hx]
  positivity

/-- To the right of one, the error in the linear approximation to the reciprocal square root
is at most the squared displacement. -/
theorem one_div_sqrt_one_add_sub_one_add_half_le_sq {x : ℝ} (hx : 0 ≤ x) :
    1 / √(1 + x) - 1 + x / 2 ≤ x ^ 2 := by
  rw [one_div_sqrt_one_add_sub_one_add_half_eq (by linarith : -1 < x)]
  have hy : 1 ≤ √(1 + x) := calc
    1 = √(1 : ℝ) := sqrt_one.symm
    _ ≤ √(1 + x) := sqrt_le_sqrt (by linarith)
  generalize √(1 + x) = y at hy ⊢
  have : 0 < y := by linarith
  have hyfour : 4 ≤ (y + 1) ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have hmul := mul_le_mul_of_nonneg_left hyfour (show 0 ≤ 2 * y by positivity)
  have hratio : (y + 2) / (2 * y * (y + 1) ^ 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (sq_nonneg x)

end Real

namespace TauCeti

/-- The Gaussian normalization `√(4/π) = 2/√π`. It relates the constant `4/π` in the Mills-ratio
bounds of DLMF 7.8.2 to the prefactor `2/√π` of the error function. -/
theorem sqrt_four_div_pi : √(4 / Real.pi) = 2 / √Real.pi := by
  rw [Real.sqrt_div' _ Real.pi_pos.le,
    (Real.sqrt_eq_iff_mul_self_eq_of_pos two_pos).2 (by norm_num)]

/-- **The chain rule for `√f`, for every real function `f`**: `d√f = (2 √f)⁻¹ df`. Both sides are
`0` where `f` is not positive (there `√f` has a minimum) and where `f` is positive but not
differentiable (there `√f` is not differentiable either, since `f = (√f)²` near the point). -/
theorem fderiv_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (x : E) : fderiv ℝ (fun y ↦ √(f y)) x = (2 * √(f x))⁻¹ • fderiv ℝ f x := by
  rcases le_or_gt (f x) 0 with hx | hx
  · have hmin : IsLocalMin (fun y ↦ √(f y)) x :=
      .of_forall fun y ↦ (Real.sqrt_eq_zero_of_nonpos hx).trans_le (Real.sqrt_nonneg _)
    rw [hmin.fderiv_eq_zero, Real.sqrt_eq_zero_of_nonpos hx, mul_zero, inv_zero, zero_smul]
  by_cases hf : DifferentiableAt ℝ f x
  · rw [fderiv_sqrt hf hx.ne', one_div]
  have hs : ¬ DifferentiableAt ℝ (fun y ↦ √(f y)) x := fun hd ↦ hf <| by
    refine (hd.pow 2).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (Real.sqrt_pos.2 hx))] with y hy
    simp [Real.sq_sqrt (Real.sqrt_pos.1 hy).le]
  rw [fderiv_zero_of_not_differentiableAt hs, fderiv_zero_of_not_differentiableAt hf, smul_zero]

end TauCeti

end
