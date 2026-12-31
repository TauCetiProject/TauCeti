/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Convex.Deriv

/-!
# The algebra and the calculus of the inverse hyperbolic tangent

Mathlib's `Analysis/SpecialFunctions/Artanh.lean` introduces `Real.artanh` and proves that it
inverts `Real.tanh` on `(-1, 1)`, that it is strictly monotone there, and the closed forms
`Real.sinh_artanh`, `Real.cosh_artanh`. It records neither the *additive law* of `Real.artanh`
nor any of its analytic properties: no addition formula, no oddness, and no continuity or
differentiability statement appears anywhere in the pinned Mathlib.

This file supplies both. The analytic half follows from the logarithmic formula
`Real.artanh_eq_half_log`, `artanh x = (1 / 2) * log ((1 + x) / (1 - x))`, which is valid on
the open interval `(-1, 1)`; since that interval is open, the formula may be differentiated at
each of its points and the result transported back to `Real.artanh` itself. The algebraic half
follows from the inversion `Real.tanh_artanh` together with the addition formula for
`Real.tanh`, which the pinned Mathlib does not state either and which is proved in
`TauCeti/Analysis/SpecialFunctions/Hyperbolic.lean`.

## Main declarations

### The additive law

* `Real.artanh_add` and `Real.artanh_sub` — `artanh a ± artanh b = artanh ((a ± b) / (1 ± a * b))`
  for `a` and `b` in `(-1, 1)`: `Real.artanh` is an isomorphism from the Möbius addition of
  `(-1, 1)` onto `(ℝ, +)`.
* `Real.add_div_one_add_mul_mem_Ioo` and `Real.sub_div_one_sub_mul_mem_Ioo` — that Möbius
  addition and Möbius subtraction are closed on `(-1, 1)`, which is what lets the two formulae
  be applied again to their own right-hand sides.
* `Real.tanh_eq_iff_eq_artanh` — `tanh x = y ↔ x = artanh y` for `y ∈ (-1, 1)`.
* `Real.artanh_neg_eq_neg_artanh` and `Real.artanh_abs` — `artanh (-x) = -artanh x` and
  `artanh |x| = |artanh x|`, both for *every* real `x`, the values outside `(-1, 1)` being
  handled by Mathlib's `Real.artanh_eq_zero_iff`.

### The calculus

* `Real.hasDerivAt_artanh` — `Real.artanh` has derivative `(1 - x ^ 2)⁻¹` at each `x` of
  `(-1, 1)`, with `Real.deriv_artanh`, `Real.differentiableAt_artanh`,
  `Real.differentiableOn_artanh`, `Real.contDiffAt_artanh`, `Real.continuousAt_artanh` and
  `Real.continuousOn_artanh` as companions, and `HasDerivAt.artanh` as the chain-rule form.
* `TauCeti.tendsto_artanh_nhdsLT_one` — the limit at the right endpoint from below.
* `Real.tendsto_artanh_div_nhdsNE_zero` — `artanh t / t` tends to `1` as `t` tends to
  `0` through nonzero values: the derivative at the origin, read as a limit of slopes. This is
  what turns a closed-form hyperbolic distance into an infinitesimal one.
* `Real.isBigO_artanh_sub_sum_range` — the Taylor polynomials at the origin,
  `artanh x = ∑_{i < n} x ^ (2 i + 1) / (2 i + 1) + O(x ^ (2 n + 1))`.
* `Real.integral_one_sub_sq_inv_eq_artanh` — `artanh` is the primitive of the density
  `(1 - t ^ 2)⁻¹`: `∫ t in (0)..r, (1 - t ^ 2)⁻¹ = artanh r` for `r ∈ (-1, 1)`.
* `Real.self_le_artanh` and `Real.artanh_le_self_div_one_sub_sq` — the two-sided comparison
  `x ≤ artanh x ≤ x / (1 - x ^ 2)` on `[0, 1)`, obtained by bounding that integrand between
  its values at the two endpoints.
* `Real.add_pow_three_div_three_le_artanh` and `Real.self_lt_artanh` — the cubic lower bound
  `x + x ^ 3 / 3 ≤ artanh x` on `[0, 1)`, and the strict form `x < artanh x` of the lower bound
  on `(0, 1)` that it gives.
* `Real.strictConvexOn_artanh` and `Real.strictMonoOn_artanh_div` — `Real.artanh` is strictly
  convex on `[0, 1)`, so its slope `artanh x / x` from the origin is strictly increasing on
  `(0, 1)`.
* `Real.tanh_le_self` — the inverse form `tanh x ≤ x` of the lower bound, for `0 ≤ x`; and
  `Real.tanh_sq_lt_sq`, the strict form `tanh² x < x²` for `x ≠ 0`.
* `Real.strictAntiOn_tanh_div` — the slope `tanh x / x` is strictly decreasing on `(0, ∞)`, and
  `Real.tanh_mul_sq_lt` — so `tanh² (c x) < c² tanh² x` for `|c| > 1` and `x ≠ 0`.
* `Real.one_sub_mul_exp_le_one_add_mul_exp_neg` — the same bound written with exponentials,
  `(1 - u) e^u ≤ (1 + u) e^{-u}` for `0 ≤ u`.
* `Real.one_add_mul_exp_neg_le_exp_mul_one_sub_mul_exp` — a converse up to a cubic factor,
  `(1 + u) e^{-u} ≤ e^{(8 / 3) u³} (1 - u) e^u` for `0 ≤ u ≤ 1 / 2`.

The motivation is the hyperbolic (Poincaré) metric on the unit disc. Tau Ceti's
`TauCeti.hyperbolicDist` is `Real.artanh` of the pseudo-hyperbolic expression, so the additive
law below is what makes it satisfy the triangle inequality
(`TauCeti.hyperbolicDist_triangle`, in `Conformal/Hyperbolic/Triangle.lean`) and what measures
hyperbolic arclength along a Euclidean diameter
(`TauCeti.hyperbolicDist_mul_ofReal_of_norm_eq_one`, in `Conformal/Poincare/Geodesic.lean`),
while its infinitesimal form — proved in
`TauCeti/Analysis/Complex/Conformal/Hyperbolic/Density.lean` — is the derivative of
`Real.artanh` at the origin transported along that expression. Nothing here is
complex-analytic, so it is all stated for `Real.artanh` alone, at the natural generality of a
real special function, rather than being buried in the disc files.
-/

public section

namespace TauCeti

open Set

open scoped Topology

/-! ### The additive law -/

/-- **`Real.artanh` is odd**, at every real number: `artanh (-x) = -artanh x`.

No hypothesis is needed. On `(-1, 1)` this is the logarithmic formula
`Real.artanh_eq_half_log` read through `Real.log_inv`, and outside it both sides vanish by
`Real.artanh_eq_zero_iff` — the junk value forced by the defining formula
`artanh x = log √((1 + x) / (1 - x))`, whose argument is there nonpositive, or, at `x = 1`, the
value `2 / 0 = 0` of Lean's division convention.

The name `Real.artanh_neg`, which the Mathlib convention for oddness would suggest (compare
`Real.arsinh_neg`, `Real.arctan_neg`), is taken in Mathlib by the sign lemma
`artanh x < 0`; the `_eq_` form follows the precedent of `Real.log_neg_eq_log`, whose name is
displaced by `Real.log_neg` for the same reason. -/
@[simp]
theorem _root_.Real.artanh_neg_eq_neg_artanh (x : ℝ) : Real.artanh (-x) = -Real.artanh x := by
  rcases lt_or_ge |x| 1 with hx | hx
  · have hx' : x ∈ Ioo (-1 : ℝ) 1 := mem_Ioo.mpr (abs_lt.mp hx)
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx'.1]
    have h2 : (0 : ℝ) < 1 - x := by linarith [hx'.2]
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
      Real.artanh_eq_half_log (Ioo_subset_Icc_self hx'), ← sub_eq_add_neg, sub_neg_eq_add,
      ← inv_div (1 + x) (1 - x), Real.log_inv]
    ring
  · have hzero : ∀ y : ℝ, 1 ≤ |y| → Real.artanh y = 0 := fun y hy => by
      rcases le_abs.mp hy with h | h
      · exact Real.artanh_eq_zero_iff.mpr (Or.inr (Or.inr h))
      · exact Real.artanh_eq_zero_iff.mpr (Or.inl (by linarith))
    rw [hzero x hx, hzero (-x) (by rwa [abs_neg]), neg_zero]

/-- **The absolute value passes through `Real.artanh`**, at every real number:
`artanh |x| = |artanh x|`. Both sides are `artanh` of the larger of `x` and `-x`, by oddness and
the sign lemmas `Real.artanh_nonneg`, `Real.artanh_nonpos`.

Not a `simp` lemma: neither side is a normal form for the other, and rewriting in either
direction merely moves the absolute value across `Real.artanh`. -/
theorem _root_.Real.artanh_abs (x : ℝ) : Real.artanh |x| = |Real.artanh x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.artanh_nonneg hx)]
  · rw [abs_of_neg hx, Real.artanh_neg_eq_neg_artanh,
      abs_of_nonpos (Real.artanh_nonpos hx.le)]

/-- **`Real.tanh` and `Real.artanh` are inverse on `(-1, 1)`**, stated as an equivalence of
equations: `tanh x = y` exactly when `x = artanh y`, for `y ∈ (-1, 1)`. -/
theorem _root_.Real.tanh_eq_iff_eq_artanh {x y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Real.tanh x = y ↔ x = Real.artanh y :=
  ⟨fun h ↦ by rw [← h, Real.artanh_tanh], fun h ↦ by rw [h, Real.tanh_artanh hy]⟩

/-- The `Real.tanh` of a sum of two inverse hyperbolic tangents is the Möbius sum of their
arguments. This is `Real.tanh_add` with `Real.tanh_artanh` substituted twice, and is the single
computation behind both the addition formula and the closure of Möbius addition below; kept
private, as each of those two is the form a consumer wants. -/
private lemma tanh_artanh_add {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    Real.tanh (Real.artanh a + Real.artanh b) = (a + b) / (1 + a * b) := by
  rw [Real.tanh_add, Real.tanh_artanh ha, Real.tanh_artanh hb]

/-- **Addition formula for the inverse hyperbolic tangent.** For `a, b ∈ (-1, 1)`,
`artanh a + artanh b = artanh ((a + b) / (1 + a * b))`: `Real.artanh` carries the Möbius
addition of `(-1, 1)` — the one-dimensional relativistic velocity addition — to the addition of
`ℝ`.

Both hypotheses are needed: outside `(-1, 1)` the left-hand side is a junk value while the
right-hand side need not be. The proof applies `Real.artanh_tanh` to the sum, whose `Real.tanh`
is computed by `Real.tanh_add`. -/
theorem _root_.Real.artanh_add {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh a + Real.artanh b = Real.artanh ((a + b) / (1 + a * b)) := by
  rw [← tanh_artanh_add ha hb, Real.artanh_tanh]

/-- **Möbius addition preserves the interval `(-1, 1)`**: for `a, b ∈ (-1, 1)` the Möbius sum
`(a + b) / (1 + a * b)` again lies in `(-1, 1)`, so that `Real.artanh_add` may be applied to it.

Elementary as the statement is, it is `Real.tanh_add` read backwards: the Möbius sum is
`tanh (artanh a + artanh b)`, and `Real.tanh` takes its values in `(-1, 1)`. -/
theorem _root_.Real.add_div_one_add_mul_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) : (a + b) / (1 + a * b) ∈ Ioo (-1 : ℝ) 1 := by
  rw [← tanh_artanh_add ha hb]
  exact mem_Ioo.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- **Subtraction formula for the inverse hyperbolic tangent.** For `a, b ∈ (-1, 1)`,
`artanh a - artanh b = artanh ((a - b) / (1 - a * b))`: the addition formula
`Real.artanh_add` with `b` negated, `Real.artanh` being odd. -/
theorem _root_.Real.artanh_sub {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh a - Real.artanh b = Real.artanh ((a - b) / (1 - a * b)) := by
  have hb' : -b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h := Real.artanh_add ha hb'
  rw [Real.artanh_neg_eq_neg_artanh] at h
  rw [sub_eq_add_neg a b, sub_eq_add_neg 1 (a * b), ← mul_neg, ← h]
  ring

/-- **Möbius subtraction preserves the interval `(-1, 1)`**: for `a, b ∈ (-1, 1)` the Möbius
difference `(a - b) / (1 - a * b)` again lies in `(-1, 1)`.

This is the closure statement that `Real.artanh_sub` needs, exactly as
`Real.add_div_one_add_mul_mem_Ioo` is the one that `Real.artanh_add` needs: without it a
consumer of the subtraction formula could not feed its right-hand side back into the
interval-only `Real.artanh` API. It is the addition statement at `-b`. -/
theorem _root_.Real.sub_div_one_sub_mul_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) : (a - b) / (1 - a * b) ∈ Ioo (-1 : ℝ) 1 := by
  have hb' : -b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h := Real.add_div_one_add_mul_mem_Ioo ha hb'
  rwa [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-! ### Differentiability -/

/-- **The derivative of the inverse hyperbolic tangent.** On the interval `(-1, 1)` where
`Real.artanh` inverts `Real.tanh`, it has derivative `(1 - x ^ 2)⁻¹`.

Mathlib records no differentiability statement for `Real.artanh`; this is proved from the
logarithmic formula `Real.artanh_eq_half_log`, which holds on all of `(-1, 1)` and hence on a
neighbourhood of each of its points. -/
theorem _root_.Real.hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have hx₁ : (-1 : ℝ) < x := hx.1
  have hx₂ : x < 1 := hx.2
  have hsub : (1 : ℝ) - x ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  have hadd : (1 : ℝ) + x ≠ 0 := by intro h; linarith [add_eq_zero_iff_eq_neg.mp h]
  have hpos : (0 : ℝ) < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hquot : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) x := hnum.div hden hsub
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
    hquot.log hpos.ne'
  have hfactor : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hval : 1 / 2 * ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x)))
      = (1 - x ^ 2)⁻¹ := by
    rw [hfactor]
    field_simp
    ring
  have hhalf : HasDerivAt (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (1 - x ^ 2)⁻¹ x := hval ▸ hlog.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- `Real.artanh` is differentiable at each point of `(-1, 1)`. -/
theorem _root_.Real.differentiableAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ Real.artanh x :=
  (Real.hasDerivAt_artanh hx).differentiableAt

/-- The derivative of `Real.artanh` on `(-1, 1)`, in `deriv` form. -/
theorem _root_.Real.deriv_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv Real.artanh x = (1 - x ^ 2)⁻¹ :=
  (Real.hasDerivAt_artanh hx).deriv

/-- `Real.artanh` is differentiable on `(-1, 1)`. -/
theorem _root_.Real.differentiableOn_artanh :
    DifferentiableOn ℝ Real.artanh (Ioo (-1 : ℝ) 1) := fun _ hx =>
  (Real.differentiableAt_artanh hx).differentiableWithinAt

/-- `Real.artanh` is analytic, in particular `C^n` for every `n`, at each point of `(-1, 1)`. -/
theorem _root_.Real.contDiffAt_artanh {n : WithTop ℕ∞} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ n Real.artanh x := by
  have hsub : 1 - x ≠ 0 := by linarith [hx.2]
  have hpos : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) hsub
  have h : ContDiffAt ℝ n (fun y : ℝ ↦ 1 / 2 * Real.log ((1 + y) / (1 - y))) x :=
    contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).div
      (contDiffAt_const.sub contDiffAt_id) hsub).log hpos)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- `Real.artanh` is continuous at each point of `(-1, 1)`. -/
theorem _root_.Real.continuousAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt Real.artanh x :=
  (Real.differentiableAt_artanh hx).continuousAt

/-- `Real.artanh` is continuous on the interval `(-1, 1)` on which it inverts `Real.tanh`. -/
theorem _root_.Real.continuousOn_artanh : ContinuousOn Real.artanh (Ioo (-1 : ℝ) 1) := fun _ hx =>
  (Real.continuousAt_artanh hx).continuousWithinAt

/-- The chain rule for `Real.artanh`: composing with a function that is differentiable at `x`
and takes a value in `(-1, 1)` there multiplies the derivative by `(1 - f x ^ 2)⁻¹`. -/
theorem _root_.HasDerivAt.artanh {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => Real.artanh (f y)) ((1 - f x ^ 2)⁻¹ * f') x :=
  (Real.hasDerivAt_artanh hx).comp x hf

/-! ### The derivative at the origin, as a limit of slopes -/

open Filter Real in
/-- The inverse hyperbolic tangent tends to infinity from inside its real domain. -/
theorem tendsto_artanh_nhdsLT_one : Tendsto artanh (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ioo_mem_nhdsLT (tanh_lt_one b)] with x hx
  exact (artanh_tanh b).symm.le.trans
    (artanh_le_artanh (neg_one_lt_tanh b) hx.2 hx.1.le)

/-- **The infinitesimal form of `Real.artanh` at the origin.** Since `artanh 0 = 0` and the
derivative of `Real.artanh` at `0` is `1`, the quotient `artanh t / t` tends to `1` as `t`
tends to `0` through nonzero values.

This is the one-variable input to the infinitesimal Poincaré density: on the unit disc the
hyperbolic distance is `Real.artanh` of the pseudo-hyperbolic expression, and near the diagonal
the latter is small, so this limit converts the closed form into a density. -/
theorem _root_.Real.tendsto_artanh_div_nhdsNE_zero :
    Filter.Tendsto (fun t : ℝ => Real.artanh t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have h : Filter.Tendsto (slope Real.artanh 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.hasDerivAt_artanh (x := (0 : ℝ)) (by norm_num)).tendsto_slope
  refine Filter.Tendsto.congr (fun t => ?_) h
  rw [slope_def_field, Real.artanh_zero, sub_zero, sub_zero]

/-- The Taylor polynomials of `artanh` at the origin:
`artanh x = ∑_{i < n} x ^ (2 i + 1) / (2 i + 1) + O(x ^ (2 n + 1))` as `x → 0`. -/
theorem _root_.Real.isBigO_artanh_sub_sum_range (n : ℕ) :
    (fun x : ℝ ↦ Real.artanh x - ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1))
      =O[𝓝 0] fun x ↦ x ^ (2 * n + 1) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num) one_half_pos] with x hx
  have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  rw [Real.artanh_eq_half_log ⟨by linarith [hx.1], by linarith [hx.2]⟩, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine (Real.sum_range_sub_log_div_le
    (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) n).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg x) (2 * n + 1)]

/-! ### `Real.artanh` as the primitive of the Poincaré density -/

/-- On any closed interval inside `(-1, 1)` the Poincaré density `(1 - t ^ 2)⁻¹` is
continuous, since its denominator does not vanish there. -/
private lemma continuousOn_one_sub_sq_inv {s : Set ℝ} (hs : s ⊆ Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun t : ℝ => (1 - t ^ 2)⁻¹) s := by
  refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
  obtain ⟨ht₁, ht₂⟩ := hs ht
  have : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
  exact this.ne'

/-- **`Real.artanh` is the primitive of `(1 - t ^ 2)⁻¹`.** For `r` in `(-1, 1)`,
`∫ t in (0)..r, (1 - t ^ 2)⁻¹ = artanh r`.

On the unit disc this says that the hyperbolic distance from the origin out to a point at
Euclidean radius `r` is the length of that radius measured in the Poincaré density
`|dz| / (1 - |z| ^ 2)`. -/
theorem _root_.Real.integral_one_sub_sq_inv_eq_artanh {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (∫ t in (0 : ℝ)..r, (1 - t ^ 2)⁻¹) = Real.artanh r := by
  have hsub : uIcc (0 : ℝ) r ⊆ Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (by norm_num) hr
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.artanh) (f' := fun t : ℝ => (1 - t ^ 2)⁻¹)
    (fun t ht => Real.hasDerivAt_artanh (hsub ht))
    (continuousOn_one_sub_sq_inv hsub).intervalIntegrable
  rw [hFTC, Real.artanh_zero, sub_zero]

/-- **The elementary lower bound `x ≤ artanh x` on `[0, 1)`**: the Poincaré density
`(1 - t ^ 2)⁻¹` is at least `1`, so the hyperbolic distance dominates the Euclidean one. -/
theorem _root_.Real.self_le_artanh {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) : x ≤ Real.artanh x := by
  have hmem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hx₁⟩
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem
  rw [← Real.integral_one_sub_sq_inv_eq_artanh hmem]
  calc x = ∫ _t in (0 : ℝ)..x, (1 : ℝ) := by simp
    _ ≤ ∫ t in (0 : ℝ)..x, (1 - t ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
          (continuousOn_one_sub_sq_inv hsub).intervalIntegrable fun t ht => ?_
        have ht₂ : t < 1 := lt_of_le_of_lt ht.2 hx₁
        have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1]
        exact (one_le_inv₀ hpos).2 (by nlinarith [ht.1])

/-- **The cubic lower bound `x + x ^ 3 / 3 ≤ artanh x` on `[0, 1)`**: the first two terms of the
power series of `Real.artanh` (`Real.sum_range_le_artanh`). -/
theorem _root_.Real.add_pow_three_div_three_le_artanh {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    x + x ^ 3 / 3 ≤ Real.artanh x := by
  have h := Real.sum_range_le_artanh hx hx₁ 2
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- **The strict lower bound `x < artanh x` on `(0, 1)`**, from the cubic lower bound
`Real.add_pow_three_div_three_le_artanh`. -/
theorem _root_.Real.self_lt_artanh {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) : x < Real.artanh x := by
  linarith [Real.add_pow_three_div_three_le_artanh hx.le hx₁, pow_pos hx 3]

/-- **`Real.artanh` is strictly convex on `[0, 1)`**: its derivative `(1 - x ^ 2)⁻¹` is strictly
increasing there. -/
theorem _root_.Real.strictConvexOn_artanh : StrictConvexOn ℝ (Ico 0 1) Real.artanh := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 1)
    (Real.continuousOn_artanh.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) ?_
  rw [interior_Ico]
  intro x hx y hy hxy
  rw [Real.deriv_artanh ⟨by linarith [hx.1], hx.2⟩, Real.deriv_artanh ⟨by linarith [hy.1], hy.2⟩]
  exact (inv_lt_inv₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])).2
    (by nlinarith [hx.1])

/-- **The slope `artanh x / x` is strictly increasing on `(0, 1)`**, by the strict convexity of
`Real.artanh` on `[0, 1)` and `artanh 0 = 0`. -/
theorem _root_.Real.strictMonoOn_artanh_div :
    StrictMonoOn (fun x ↦ Real.artanh x / x) (Ioo 0 1) := by
  intro x hx y hy hxy
  simpa [Real.artanh_zero] using Real.strictConvexOn_artanh.secant_strict_mono
    (a := 0) ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hx.1.ne' hy.1.ne' hxy

/-- **The hyperbolic tangent lies below the identity on `[0, ∞)`.** This is
`Real.self_le_artanh` evaluated at `tanh x`, which lies in `[0, 1)`. -/
theorem _root_.Real.tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  simpa only [Real.artanh_tanh] using
    Real.self_le_artanh (Real.tanh_nonneg_iff.2 hx) (Real.tanh_lt_one x)

/-- **The slope `tanh x / x` is strictly decreasing on `(0, ∞)`**: it is the inverse of the slope
of `Real.artanh` at `tanh x`, which increases by `Real.strictMonoOn_artanh_div`. -/
theorem _root_.Real.strictAntiOn_tanh_div :
    StrictAntiOn (fun x ↦ Real.tanh x / x) (Ioi 0) := by
  intro x hx y hy hxy
  have hx₀ := Real.tanh_pos_iff.2 hx
  have hy₀ := Real.tanh_pos_iff.2 hy
  have h := Real.strictMonoOn_artanh_div ⟨hx₀, Real.tanh_lt_one x⟩ ⟨hy₀, Real.tanh_lt_one y⟩
    (Real.tanh_strictMono hxy)
  simp only [Real.artanh_tanh] at h
  simpa only [inv_div] using inv_strictAnti₀ (div_pos hx hx₀) h

/-- For `|c| > 1` and `x ≠ 0`, `tanh (c x)² < c² tanh² x`: this is `Real.strictAntiOn_tanh_div`
at the points `|x| < |c| |x|`. -/
theorem _root_.Real.tanh_mul_sq_lt {c x : ℝ} (hc : 1 < |c|) (hx : x ≠ 0) :
    Real.tanh (c * x) ^ 2 < c ^ 2 * Real.tanh x ^ 2 := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have hc₀ : 0 < |c| := one_pos.trans hc
  have h := Real.strictAntiOn_tanh_div hx' (mul_pos hc₀ hx') (lt_mul_of_one_lt_left hx' hc)
  rw [div_lt_div_iff₀ (mul_pos hc₀ hx') hx', ← mul_assoc, mul_lt_mul_iff_left₀ hx'] at h
  have hsq (y : ℝ) : Real.tanh y ^ 2 = Real.tanh |y| ^ 2 := by rw [← Real.abs_tanh, sq_abs]
  calc Real.tanh (c * x) ^ 2
    _ = Real.tanh (|c| * |x|) ^ 2 := by rw [hsq, abs_mul]
    _ < (Real.tanh |x| * |c|) ^ 2 :=
      pow_lt_pow_left₀ h (Real.tanh_nonneg_iff.2 (by positivity)) two_ne_zero
    _ = c ^ 2 * Real.tanh x ^ 2 := by rw [mul_pow, mul_comm, sq_abs, ← hsq]

/-- The strict bound `tanh² x < x²` for `x ≠ 0`. -/
theorem _root_.Real.tanh_sq_lt_sq {x : ℝ} (hx : x ≠ 0) : Real.tanh x ^ 2 < x ^ 2 := by
  have hx₀ := Real.tanh_pos_iff.2 (abs_pos.2 hx)
  have h := Real.self_lt_artanh hx₀ (Real.tanh_lt_one _)
  rw [Real.artanh_tanh] at h
  rw [← sq_abs (Real.tanh x), Real.abs_tanh, ← sq_abs x]
  exact pow_lt_pow_left₀ h hx₀.le two_ne_zero

/-- For `0 ≤ u`, `(1 - u) e^u ≤ (1 + u) e^{-u}`: this is `sinh u ≤ u cosh u`, that is
`Real.tanh_le_self`. -/
theorem _root_.Real.one_sub_mul_exp_le_one_add_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    (1 - u) * Real.exp u ≤ (1 + u) * Real.exp (-u) := by
  have h := Real.tanh_le_self hu
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u), Real.sinh_eq,
    Real.cosh_eq] at h
  linarith

/-- For `0 ≤ u ≤ 1 / 2`, `(1 + u) e^{-u} ≤ e^{(8 / 3) u³} (1 - u) e^u`: a converse of
`Real.one_sub_mul_exp_le_one_add_mul_exp_neg` up to the factor `e^{(8 / 3) u³}`, from the bound
`log ((1 + u) / (1 - u)) ≤ 2 u + (8 / 3) u³` (`Real.log_div_le_sum_range_add`). -/
theorem _root_.Real.one_add_mul_exp_neg_le_exp_mul_one_sub_mul_exp {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) :
    (1 + u) * Real.exp (-u) ≤ Real.exp (8 / 3 * u ^ 3) * ((1 - u) * Real.exp u) := by
  have h := Real.log_div_le_sum_range_add hu0 (by linarith) 1
  norm_num at h
  have hpos : 0 < 1 - u := by linarith
  have h3 : u ^ 3 / (1 - u ^ 2) ≤ 4 / 3 * u ^ 3 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (pow_nonneg hu0 3) (show 0 ≤ 1 / 4 - u ^ 2 by nlinarith)]
  have hexp : (1 + u) / (1 - u) ≤ Real.exp (2 * u + 8 / 3 * u ^ 3) := by
    rw [← Real.exp_log (div_pos (by linarith) hpos)]
    exact Real.exp_le_exp.2 (by linarith)
  rw [div_le_iff₀ hpos] at hexp
  have h1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (2 * u + 8 / 3 * u ^ 3) =
      Real.exp (8 / 3 * u ^ 3) * Real.exp u * Real.exp u := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc (1 + u) * Real.exp (-u) ≤ Real.exp (2 * u + 8 / 3 * u ^ 3) * (1 - u) * Real.exp (-u) := by
        gcongr
    _ = Real.exp (8 / 3 * u ^ 3) * ((1 - u) * Real.exp u) := by
        rw [h2]; linear_combination (Real.exp (8 / 3 * u ^ 3) * (1 - u) * Real.exp u) * h1

/-- **The elementary upper bound `artanh x ≤ x / (1 - x ^ 2)` on `[0, 1)`**: the Poincaré
density `(1 - t ^ 2)⁻¹` is increasing, so on `[0, x]` it is at most its value at `x`. -/
theorem _root_.Real.artanh_le_self_div_one_sub_sq {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    Real.artanh x ≤ x / (1 - x ^ 2) := by
  have hmem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hx₁⟩
  have hxpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem
  rw [← Real.integral_one_sub_sq_inv_eq_artanh hmem]
  calc (∫ t in (0 : ℝ)..x, (1 - t ^ 2)⁻¹) ≤ ∫ _t in (0 : ℝ)..x, (1 - x ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hx
          (continuousOn_one_sub_sq_inv hsub).intervalIntegrable intervalIntegrable_const
          fun t ht => ?_
        exact inv_anti₀ hxpos (by nlinarith [ht.1, ht.2])
    _ = x / (1 - x ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]

end TauCeti
