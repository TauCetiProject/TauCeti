/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.PolyakLojasiewicz

/-!
# Gradient descent for strongly convex smooth functions

Let `f` be a differentiable, `μ`-strongly convex function on a real Hilbert space with
`K`-Lipschitz gradient. For `0 ≤ η` and `η * (μ + K) ≤ 2`, the gradient step is Lipschitz with
constant `max (1 - η * μ) 0` (`StrongConvexOn.lipschitzWith_gradientStep`), and
`StrongConvexOn.norm_gradientDescent_sub_le` bounds the distance to any stationary point after
`k` steps by `(max (1 - η * μ) 0) ^ k` times the initial distance. For `0 < μ ≤ K` and
`η = 2 / (μ + K)`, the factor per step is `(K - μ) / (K + μ)`.

For a `μ`-strongly convex, `K`-smooth `f` and every real step size `η`, the gradient step is
`max |1 - η * μ| |1 - η * K|`-Lipschitz (`StrongConvexOn.lipschitzWith_gradientStep_max`). For
`0 < μ ≤ K`, `0 < η` and `η * K < 2` this constant is below `1`, so the gradient step is a
contraction on the whole range of step sizes below `2 / K`
(`StrongConvexOn.contractingWith_gradientStep`); its fixed point is the minimizer.

For a `μ`-strongly convex, `K`-smooth `f` with `0 ≤ η` and `η * K ≤ 1`, a gradient step from `x`
to `y` satisfies the descent inequality
`2 * η * (f y - f u) ≤ (1 - η * μ) * ‖x - u‖ ^ 2 - ‖y - u‖ ^ 2` for every `u`
(`StrongConvexOn.mul_apply_gradientStep_sub_le`). It drives the linear rate of Nesterov's
constant-momentum scheme.

For `0 ≤ μ` and `K`-smooth `f`, `TauCeti.gradientDescent_strongConvex_rate` bounds the
squared distance to a minimizer for `0 ≤ η` and `η * (μ + K) ≤ 2`. Its factor per step is
`1 - 2 * η * μ * K / (μ + K)`. It lies in `[0, 1)` when `η`, `μ` and `K` are all positive
and equals one if any of them vanishes. `TauCeti.sq_le_pow_mul_sq_of_le_toNNReal_pow_mul` derives
this squared-distance bound from the distance bound.

Two step sizes give the rates in terms of the condition number `κ = K / μ`, which is defined
for `0 < μ ≤ K`. For `0 ≤ μ ≤ K` with `0 < K`, the step `2 / (μ + K)` gives
`TauCeti.gradientDescent_strongConvex_norm_rate`,
`‖x k - xstar‖ ≤ ((K - μ) / (K + μ)) ^ k * ‖x₀ - xstar‖`; for `0 < μ` its factor is
`(κ - 1) / (κ + 1)`. The step `1 / K` gives `StrongConvexOn.apply_gradientDescent_rate`,
`f (x k) - f xstar ≤ (1 - μ / K) ^ k * (f x₀ - f xstar)`, through the Polyak–Łojasiewicz inequality
of a strongly convex function; for `0 < μ ≤ K` its factor is `1 - 1 / κ`.

For `0 ≤ μ`, `0 ≤ η` and `η * K ≤ 1`, a single gradient step also multiplies the squared distance
between two points by at most `1 - η * μ`
(`StrongConvexOn.norm_gradientStep_sub_gradientStep_sq_le`), in particular the squared distance to
a minimizer (`StrongConvexOn.norm_gradientStep_sub_sq_le`).
This restriction on the step does not involve `μ`, and the bound is linear in the squared distance,
so it passes to expectations; it drives the rates of stochastic gradient descent. On a nontrivial
space the moduli satisfy `μ ≤ K` (`StrongConvexOn.le_of_lipschitzSmoothWith`), so such a step also
satisfies `η * μ ≤ 1`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15
  (squared-distance rate for positive modulus and step size, and the distance rate at the step
  `2 / (μ + K)`).
* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and
  proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016,
  Theorem 1 (the objective rate at the step `1 / K`).
* R. Grazzi, L. Franceschi, M. Pontil, S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, Appendix B (the contraction constant `max |1 - η * μ| |1 - η * K|`,
  stated for twice differentiable functions on `ℝᵈ`).
* A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*, COLT 2017, Lemma 1 (the one-step bound
  `StrongConvexOn.lipschitzWith_sub_smul`).
-/

public section

open scoped NNReal Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {xstar : E}

/-- **The gradient step is Lipschitz.** For a differentiable, `μ`-strongly convex function with
`K`-Lipschitz gradient, `0 ≤ η` and `η * (μ + K) ≤ 2`, the gradient step with step size `η` is
`(1 - η * μ)`-Lipschitz, where `(1 - η * μ).toNNReal` is `max (1 - η * μ) 0`. The modulus `μ` may
be any real number. -/
theorem _root_.StrongConvexOn.lipschitzWith_gradientStep
    (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) :
    LipschitzWith (1 - η * μ).toNNReal (gradientStep f η) := by
  rw [funext (gradientStep_def f η)]
  refine hs.lipschitzWith_sub_smul (fun x ↦ ?_) hL hη hηK
  rw [hasFDerivAt_iff_hasGradientAt, InnerProductSpace.toDual_symm_innerSL]
  exact (hf x).hasGradientAt

/-- **The gradient step is Lipschitz, every step size.** For a `μ`-strongly convex, `K`-smooth
function and every real `η`, the gradient step with step size `η` is
`max |1 - η * μ| |1 - η * K|`-Lipschitz. The modulus `μ` may be any real number. -/
theorem _root_.StrongConvexOn.lipschitzWith_gradientStep_max (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (η : ℝ) :
    LipschitzWith (max |1 - η * μ| |1 - η * K|).toNNReal (gradientStep f η) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg _)),
      gradientStep_def, gradientStep_def]
    refine hs.norm_sub_smul_sub_le_max (fun x ↦ ?_) hf.lipschitzWith_gradient η x y
    rw [hasFDerivAt_iff_hasGradientAt, InnerProductSpace.toDual_symm_innerSL]
    exact (hf.differentiable x).hasGradientAt

/-- **The gradient step is a contraction.** For a `μ`-strongly convex, `K`-smooth function with
`0 < μ ≤ K`, and `0 < η` with `η * K < 2`, the gradient step with step size `η` is a contraction
with constant `max |1 - η * μ| |1 - η * K|`. The constant cannot be improved: for
`x ↦ (μ * x₁ ^ 2 + K * x₂ ^ 2) / 2` on `ℝ²` the gradient step is linear with eigenvalues
`1 - η * μ` and `1 - η * K`. -/
theorem _root_.StrongConvexOn.contractingWith_gradientStep (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hμ : 0 < μ) (hμK : μ ≤ K) (hη : 0 < η) (hηK : η * K < 2) :
    ContractingWith (max |1 - η * μ| |1 - η * K|).toNNReal (gradientStep f η) := by
  have hημ : 0 < η * μ := mul_pos hη hμ
  have hημK : η * μ ≤ η * K := mul_le_mul_of_nonneg_left hμK hη.le
  refine ⟨?_, hs.lipschitzWith_gradientStep_max hf η⟩
  rw [Real.toNNReal_lt_one]
  exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **The descent inequality for a strongly convex function.** Let `f` be globally `K`-smooth and
`μ`-strongly convex on a set `s` containing `x` and `u`. For `0 ≤ η` with `η * K ≤ 1`, a gradient
step from `x` satisfies
`2 * η * (f (gradientStep f η x) - f u) ≤ (1 - η * μ) * ‖x - u‖ ^ 2 - ‖gradientStep f η x - u‖ ^ 2`,
even if `gradientStep f η x` lies outside `s`. The modulus `μ` may be any real number; for `μ = 0`
this is `ConvexOn.mul_apply_gradientStep_sub_le`. -/
theorem _root_.StrongConvexOn.mul_apply_gradientStep_sub_le {s : Set E}
    (hs : StrongConvexOn s μ f) (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 1)
    {x u : E} (hx : x ∈ s) (hu : u ∈ s) :
    2 * η * (f (gradientStep f η x) - f u) ≤
      (1 - η * μ) * ‖x - u‖ ^ 2 - ‖gradientStep f η x - u‖ ^ 2 := by
  have htan := hs.add_add_le_of_hasFDerivWithinAt hx hu
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left, ← neg_sub x u, inner_neg_right, norm_neg] at htan
  have hsq := norm_add_smul_sub_sq x (∇ f x) u (-η)
  rw [neg_smul, ← sub_eq_add_neg, ← gradientStep_def] at hsq
  linear_combination 2 * η * hf.apply_gradientStep_le hη hηK x + 2 * η * htan + hsq

/-- For a differentiable, `μ`-strongly convex function with `K`-Lipschitz gradient, gradient descent
with `0 ≤ η` and `η * (μ + K) ≤ 2` multiplies the distance to any stationary point `xstar`
by at most `(max (1 - η * μ) 0) ^ k` in `k` steps. The modulus `μ` may be any real number. -/
theorem _root_.StrongConvexOn.norm_gradientDescent_sub_le
    (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hz : ∇ f xstar = 0) (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖gradientDescent f η x₀ k - xstar‖ ≤
      ((1 - η * μ).toNNReal : ℝ) ^ k * ‖x₀ - xstar‖ := by
  have hstep := hs.lipschitzWith_gradientStep hf hL hη hηK
  have hfix : gradientStep f η xstar = xstar := by
    rw [gradientStep_def, hz, smul_zero, sub_zero]
  simpa only [gradientDescent_def, Function.iterate_fixed hfix, NNReal.coe_pow] using
    lipschitzWith_iff_norm_sub_le.mp (hstep.iterate k) x₀ xstar

/-- **Squaring a contraction bound.** For `0 ≤ μ`, `0 ≤ η` and `η * (μ + K) ≤ 2`, a bound
`a ≤ (max (1 - η * μ) 0) ^ k * b` with `0 ≤ a` gives the squared bound
`a ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * b ^ 2`. This converts the distance rate of a
`max (1 - η * μ) 0`-Lipschitz step into the squared-distance rate. -/
theorem sq_le_pow_mul_sq_of_le_toNNReal_pow_mul {a b : ℝ} {k : ℕ} (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (hηK : η * (μ + K) ≤ 2) (ha : 0 ≤ a) (h : a ≤ ((1 - η * μ).toNNReal : ℝ) ^ k * b) :
    a ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * b ^ 2 := by
  -- For μ > 0 the difference of the factors is ημ²(2 - η(μ + K)) / (μ + K).
  have hfactor : (1 - η * μ) ^ 2 ≤ 1 - 2 * η * μ * K / (μ + K) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · simp
    field_simp
    linear_combination η * μ ^ 2 * hηK
  refine (pow_le_pow_left₀ ha h 2).trans ?_
  rw [mul_pow, pow_right_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ k) (sq_nonneg _)
  refine le_trans ?_ hfactor
  rw [sq_le_sq, NNReal.abs_eq]
  exact Real.coe_toNNReal_le _

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ` and minimizer `xstar`,
gradient descent with `0 ≤ η` and `η * (μ + K) ≤ 2` bounds the squared distance to `xstar`
by `(1 - 2 * η * μ * K / (μ + K)) ^ k` times the initial squared distance after `k` steps. -/
theorem gradientDescent_strongConvex_rate
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖gradientDescent f η x₀ k - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 := by
  have hz := ((isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  exact sq_le_pow_mul_sq_of_le_toNNReal_pow_mul hμ hη hηK (norm_nonneg _)
    (hs.norm_gradientDescent_sub_le hf.differentiable hf.lipschitzWith_gradient hz hη hηK x₀ k)

/-- **The rate of gradient descent with step `2 / (μ + K)`.** For a `μ`-strongly convex,
`K`-smooth function with `0 ≤ μ ≤ K`, `0 < K` and minimizer `xstar`, gradient descent with step
`2 / (μ + K)` satisfies `‖x k - xstar‖ ≤ ((K - μ) / (K + μ)) ^ k * ‖x₀ - xstar‖`. When `0 < μ`, in
terms of the condition number `κ = K / μ` the factor is `(κ - 1) / (κ + 1)`. -/
theorem gradientDescent_strongConvex_norm_rate
    (hμ : 0 ≤ μ) (hμK : μ ≤ K) (hK : 0 < K) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (x₀ : E) (k : ℕ) :
    ‖gradientDescent f (2 / (μ + K)) x₀ k - xstar‖ ≤
      ((K - μ) / (K + μ)) ^ k * ‖x₀ - xstar‖ := by
  have hpos : 0 < μ + K := by positivity
  have h := gradientDescent_strongConvex_rate (η := 2 / (μ + K)) hμ hs hf hmin (by positivity)
    (div_mul_cancel₀ _ hpos.ne').le x₀ k
  -- At this step the factor of the squared-distance rate is a square.
  have hq : 1 - 2 * (2 / (μ + K)) * μ * K / (μ + K) = ((K - μ) / (K + μ)) ^ 2 := by
    field_simp
    ring
  rw [hq, pow_right_comm, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg (div_nonneg (by linarith) (by positivity)) k) (norm_nonneg _))
    two_ne_zero).1 h

/-- **The objective rate of gradient descent with step `1 / K`.** For a `μ`-strongly convex,
`K`-smooth function with minimizer `xstar`, gradient descent with step `1 / K` satisfies
`f (x k) - f xstar ≤ (1 - μ / K) ^ k * (f x₀ - f xstar)`. The modulus `μ` may be any real number.
When `0 < μ ≤ K`, in terms of the condition number `κ = K / μ` the factor is `1 - 1 / κ`, which
lies in `[0, 1)`, so the rate is linear. -/
theorem _root_.StrongConvexOn.apply_gradientDescent_rate (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (x₀ : E) (k : ℕ) :
    f (gradientDescent f (1 / K) x₀ k) - f xstar ≤ (1 - μ / K) ^ k * (f x₀ - f xstar) := by
  have hbdd : BddBelow (Set.range f) := ⟨f xstar, Set.forall_mem_range.2 hmin⟩
  have hinf : ⨅ y, f y = f xstar := le_antisymm (ciInf_le hbdd xstar) (le_ciInf hmin)
  -- A nonpositive modulus satisfies the Polyak–Łojasiewicz inequality trivially.
  have hpl : PolyakLojasiewicz μ f := by
    rcases lt_or_ge 0 μ with hμ | hμ
    · exact hs.polyakLojasiewicz hμ hf.differentiable
    · exact .of_nonpos hμ hbdd
  simpa only [hinf] using gradientDescent_polyakLojasiewicz_rate hf hpl x₀ k

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ`, a gradient step with `0 ≤ η` and
`η * K ≤ 1` multiplies the squared distance between any two points by at most `1 - η * μ`:
`‖gradientStep f η x - gradientStep f η y‖ ^ 2 ≤ (1 - η * μ) * ‖x - y‖ ^ 2`. -/
theorem _root_.StrongConvexOn.norm_gradientStep_sub_gradientStep_sq_le
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x y : E) :
    ‖gradientStep f η x - gradientStep f η y‖ ^ 2 ≤ (1 - η * μ) * ‖x - y‖ ^ 2 := by
  -- Strong monotonicity and cocoercivity of the gradient.
  have hmono := hs.le_inner_gradient_sub_of_differentiableAt (Set.mem_univ x)
    (Set.mem_univ y) (hf.differentiable x) (hf.differentiable y)
  have hco := (strongConvexOn_zero.mp (hs.mono hμ)).norm_gradient_sub_sq_le_mul_inner hf x y
  have hI : 0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := (mul_nonneg hμ (sq_nonneg _)).trans hmono
  have heq : gradientStep f η x - gradientStep f η y = x + (-η) • (∇ f x - ∇ f y) - y := by
    rw [gradientStep_def, gradientStep_def, neg_smul, smul_sub]
    abel
  rw [heq, norm_add_smul_sub_sq]
  nlinarith [mul_le_mul_of_nonneg_left hco (sq_nonneg η), mul_le_mul_of_nonneg_left hmono hη,
    mul_nonneg (mul_nonneg hη hI) (sub_nonneg.2 hηK)]

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ` and minimizer `xstar`, a gradient
step with `0 ≤ η` and `η * K ≤ 1` multiplies the squared distance to `xstar` by at most
`1 - η * μ`: `‖gradientStep f η x - xstar‖ ^ 2 ≤ (1 - η * μ) * ‖x - xstar‖ ^ 2`. -/
theorem _root_.StrongConvexOn.norm_gradientStep_sub_sq_le
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x : E) :
    ‖gradientStep f η x - xstar‖ ^ 2 ≤ (1 - η * μ) * ‖x - xstar‖ ^ 2 := by
  have hz := ((isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  have hfix : gradientStep f η xstar = xstar := by
    rw [gradientStep_def, hz, smul_zero, sub_zero]
  simpa only [hfix] using hs.norm_gradientStep_sub_gradientStep_sq_le hμ hf hη hηK x xstar

end TauCeti
