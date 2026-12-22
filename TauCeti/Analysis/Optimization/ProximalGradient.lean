/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# Proximal gradient descent

Let `f : E → ℝ` be a `K`-smooth function on a real Hilbert space and `g : E → EReal` a closed
proper convex function, and write `F x = f x + g x` (an extended real). Proximal gradient descent
(forward–backward splitting) with step size `η > 0` takes an explicit gradient step on `f` and an
implicit (proximal) step on `g`:

`proxGradientStep f g η x = prox g η (x - η • ∇ f x)`.

With `g = 0` it is gradient descent (`TauCeti.proxGradientStep_zero`), and with `g` the indicator
of a closed convex set it is projected gradient descent.

Everything rests on one inequality. With `p = proxGradientStep f g η y`, the proximal inequality
`TauCeti.apply_prox_add_le` for `g`, the quadratic upper bound of `f` and the tangent bound of a
convex `f` combine, for `η * K ≤ 1` and every `u` in the effective domain of `g`, to

`2 * η * (F p - F u) ≤ ‖y - u‖ ^ 2 - ‖p - u‖ ^ 2`

(`ConvexOn.mul_apply_proxGradientStep_sub_le`, stated with real values). It is the descent
inequality consumed by FISTA (`TauCeti.fista_rate_of_descent`). Its case `u = y`, which needs no
convexity of `f`, shows that `F` does not increase along the iterates for `η * K ≤ 2`, and
summing it gives the `O(1 / k)` rate

`F x_k ≤ F u + ‖x₀ - u‖ ^ 2 / (2 * η * k)`.

The fixed points of the proximal gradient step are the minimizers of `F`. For `μ`-strongly
convex `f` the gradient step is a contraction and `prox g η` is nonexpansive, which gives the
linear rate `‖x_k - x⋆‖ ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - x⋆‖ ^ 2` for every
`η * (μ + K) ≤ 2`, a range of step sizes wider than `η * K ≤ 1`.

## Main definitions

* `TauCeti.proxGradientStep`: one step `x ↦ prox g η (x - η • ∇ f x)`.
* `TauCeti.proxGradient`: the iterates of proximal gradient descent.

## Main statements

* `ConvexOn.mul_apply_proxGradientStep_sub_le`: the fundamental inequality of a proximal gradient
  step.
* `TauCeti.LipschitzSmoothWith.apply_proxGradientStep_le`,
  `TauCeti.LipschitzSmoothWith.antitone_apply_proxGradient`: `F` does not increase.
* `TauCeti.apply_proxGradient_ne_top`: `F` is finite at every iterate after the first step.
* `TauCeti.proxGradient_rate`: the `O(1 / k)` rate.
* `TauCeti.proxGradientStep_eq_self_iff`: the fixed points are the minimizers of `F`.
* `TauCeti.proxGradient_strongConvex_rate`: the linear rate for strongly convex `f`.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), 183–202, Theorem 3.1.
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorems 10.16, 10.21 and 10.29.
-/

public section

open Finset Set
open scoped NNReal RealInnerProductSpace Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {g : E → EReal} {η μ : ℝ}

/-- One step of proximal gradient descent with step size `η`: the proximal map of `g` applied
after a gradient step on `f`, `x ↦ prox g η (x - η • ∇ f x)`. -/
noncomputable def proxGradientStep (f : E → ℝ) (g : E → EReal) (η : ℝ) (x : E) : E :=
  prox g η (gradientStep f η x)

/-- The `k`-th iterate of proximal gradient descent on `f + g` with step size `η`, started
at `x₀`. -/
noncomputable def proxGradient (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) (k : ℕ) : E :=
  (proxGradientStep f g η)^[k] x₀

theorem proxGradientStep_def (f : E → ℝ) (g : E → EReal) (η : ℝ) (x : E) :
    proxGradientStep f g η x = prox g η (x - η • ∇ f x) := by
  rw [proxGradientStep, gradientStep_def]

theorem proxGradient_def (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) (k : ℕ) :
    proxGradient f g η x₀ k = (proxGradientStep f g η)^[k] x₀ :=
  (rfl)

@[simp]
theorem proxGradient_zero (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) :
    proxGradient f g η x₀ 0 = x₀ :=
  (rfl)

@[simp]
theorem proxGradient_succ (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) (k : ℕ) :
    proxGradient f g η x₀ (k + 1) = proxGradientStep f g η (proxGradient f g η x₀ k) := by
  rw [proxGradient_def, proxGradient_def, Function.iterate_succ_apply']

/-- For `g = 0` and `0 ≤ η`, the proximal gradient step is the gradient step. -/
@[simp]
theorem proxGradientStep_zero (f : E → ℝ) (hη : 0 ≤ η) :
    proxGradientStep f 0 η = gradientStep f η :=
  funext fun x ↦ by rw [proxGradientStep_def, prox_zero hη, gradientStep_def]

/-- For `g = 0` and `0 ≤ η`, proximal gradient descent is gradient descent. -/
@[simp]
theorem proxGradient_zero_eq_gradientDescent (f : E → ℝ) (hη : 0 ≤ η) (x₀ : E) :
    proxGradient f 0 η x₀ = gradientDescent f η x₀ :=
  funext fun k ↦ by rw [proxGradient_def, gradientDescent_def, proxGradientStep_zero f hη]

/-- A closed proper convex function is finite at every value of the proximal gradient step. -/
theorem apply_proxGradientStep_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    g (proxGradientStep f g η x) ≠ ⊤ :=
  apply_prox_ne_top hg hη _

omit [CompleteSpace E] in
/-- Where `g` is finite, `f + g` is the real number `f x + (g x).toReal`. -/
private theorem coe_add_toReal (hg : ClosedProperConvex g) {x : E} (hx : g x ≠ ⊤) :
    ((f x + (g x).toReal : ℝ) : EReal) = (f x : EReal) + g x := by
  rw [EReal.coe_add, EReal.coe_toReal hx (hg.ne_bot x)]

/-- The proximal gradient step, compared with a point `u` where `g` is finite, before any
assumption on `f`: with `p = proxGradientStep f g η y`, the proximal inequality for `g` gives
`2 * η * (F p - F u)` at most `‖y - u‖ ^ 2 - ‖p - u‖ ^ 2 - ‖p - y‖ ^ 2` plus `2 * η` times the
excess of `f p` over its tangent at `y`, plus `2 * η` times the excess of the tangent of `f` at
`y` over `f u`. -/
private theorem mul_apply_proxGradientStep_sub_le_add (hg : ClosedProperConvex g) (hη : 0 < η)
    (y : E) {u : E} (hu : g u ≠ ⊤) :
    2 * η * (f (proxGradientStep f g η y) + (g (proxGradientStep f g η y)).toReal -
        (f u + (g u).toReal)) ≤
      ‖y - u‖ ^ 2 - ‖proxGradientStep f g η y - u‖ ^ 2 - ‖proxGradientStep f g η y - y‖ ^ 2 +
        2 * η * (f (proxGradientStep f g η y) - f y - ⟪∇ f y, proxGradientStep f g η y - y⟫) +
        2 * η * (f y + ⟪∇ f y, u - y⟫ - f u) := by
  set p := proxGradientStep f g η y
  have hprox := apply_prox_add_le hg hη (y - η • ∇ f y) u
  rw [← proxGradientStep_def] at hprox
  rw [← EReal.coe_toReal (apply_proxGradientStep_ne_top hg hη y) (hg.ne_bot _),
    ← EReal.coe_toReal hu (hg.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hprox
  -- Expand the squared distances to the gradient step `y - η • ∇ f y`.
  rw [norm_sub_rev p (y - η • ∇ f y), norm_sub_rev u (y - η • ∇ f y), norm_sub_rev u p,
    sub_eq_add_neg y, ← neg_smul, norm_add_smul_sub_sq, norm_add_smul_sub_sq,
    norm_sub_rev y p] at hprox
  simp only [inner_sub_right] at hprox ⊢
  field_simp at hprox
  nlinarith [hprox]

/-- **The fundamental inequality of proximal gradient descent.** Let `f` be `K`-smooth and convex
on a set `s` containing `y` and `u`, let `g` be closed proper convex and finite at `u`, and let
`0 < η` with `η * K ≤ 1`. Then `p = proxGradientStep f g η y` satisfies
`2 * η * (F p - F u) ≤ ‖y - u‖ ^ 2 - ‖p - u‖ ^ 2` for `F = f + g`, written with the real values
`f x + (g x).toReal`; `g p` is finite (`TauCeti.apply_proxGradientStep_ne_top`). -/
theorem _root_.ConvexOn.mul_apply_proxGradientStep_sub_le {s : Set E} (hc : ConvexOn ℝ s f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) (hη : 0 < η)
    (hηK : η * K ≤ 1) {y u : E} (hy : y ∈ s) (hu : u ∈ s) (hgu : g u ≠ ⊤) :
    2 * η * (f (proxGradientStep f g η y) + (g (proxGradientStep f g η y)).toReal -
        (f u + (g u).toReal)) ≤
      ‖y - u‖ ^ 2 - ‖proxGradientStep f g η y - u‖ ^ 2 := by
  have h := mul_apply_proxGradientStep_sub_le_add (f := f) hg hη y hgu
  have htan := hc.add_le_of_hasFDerivWithinAt hy hu
    (hf.differentiable y).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at htan
  have hup := hf.le_add_inner_gradient_add y (proxGradientStep f g η y)
  have hK : η * K * ‖proxGradientStep f g η y - y‖ ^ 2 ≤ ‖proxGradientStep f g η y - y‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hηK
  nlinarith

/-- **Sufficient decrease of a proximal gradient step.** For `K`-smooth `f`, closed proper convex
`g` and `0 < η` with `η * K ≤ 2`, the proximal gradient step does not increase `f + g`. No
convexity of `f` is needed. -/
theorem LipschitzSmoothWith.apply_proxGradientStep_le (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 2) (y : E) :
    (f (proxGradientStep f g η y) : EReal) + g (proxGradientStep f g η y) ≤ f y + g y := by
  by_cases hgy : g y = ⊤
  · simp [hgy]
  have h := mul_apply_proxGradientStep_sub_le_add (f := f) hg hη y hgy
  have hup := hf.le_add_inner_gradient_add y (proxGradientStep f g η y)
  have hK : η * K * ‖proxGradientStep f g η y - y‖ ^ 2 ≤ 2 * ‖proxGradientStep f g η y - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hηK (sq_nonneg _)
  rw [← coe_add_toReal hg hgy, ← coe_add_toReal hg (apply_proxGradientStep_ne_top hg hη y),
    EReal.coe_le_coe_iff]
  simp only [sub_self, inner_zero_right, norm_zero, mul_zero, add_zero] at h
  have hup' := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 2 * η)
  nlinarith

/-- For `K`-smooth `f`, closed proper convex `g` and `0 < η` with `η * K ≤ 2`, the values of
`f + g` along proximal gradient descent are nonincreasing. -/
theorem LipschitzSmoothWith.antitone_apply_proxGradient (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 2) (x₀ : E) :
    Antitone fun k ↦ (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [proxGradient_succ] using hf.apply_proxGradientStep_le hg hη hηK _

/-- After the first step, `f + g` is finite along proximal gradient descent, whatever the value
of `g` at the starting point. -/
theorem apply_proxGradient_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) ≠ ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [proxGradient_succ, ← coe_add_toReal hg (apply_proxGradientStep_ne_top hg hη _)]
  exact EReal.coe_ne_top _

/-- **The `O(1 / k)` rate of proximal gradient descent.** Let `f` be `K`-smooth, `g` closed proper
convex, and `0 < η` with `η * K ≤ 1`. If `f` is convex on a set containing `u` and every iterate
of index `i < k`, then for `k ≥ 1` the `k`-th iterate satisfies
`F x_k ≤ F u + ‖x₀ - u‖ ^ 2 / (2 * η * k)` for `F = f + g`. Taking `s = Set.univ` and `u` a
minimizer of `F` bounds the suboptimality. -/
theorem proxGradient_rate (hf : LipschitzSmoothWith ℝ K f) {s : Set E} (hc : ConvexOn ℝ s f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1) {x₀ u : E} {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ i < k, proxGradient f g η x₀ i ∈ s) (hu : u ∈ s) :
    (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) ≤
      (f u : EReal) + g u + ((‖x₀ - u‖ ^ 2 / (2 * η * k) : ℝ) : EReal) := by
  by_cases hgu : g u = ⊤
  · simp [hgu]
  set x := proxGradient f g η x₀
  set F : E → ℝ := fun z ↦ f z + (g z).toReal
  have hfin {j : ℕ} (hj : 1 ≤ j) : g (x j) ≠ ⊤ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simpa only [x, proxGradient_succ] using apply_proxGradientStep_ne_top hg hη _
  have hanti := hf.antitone_apply_proxGradient hg hη (hηK.trans one_le_two) x₀
  have hstep (i : ℕ) (hi : i ∈ range k) :
      2 * η * (F (x k) - F u) ≤ ‖x i - u‖ ^ 2 - ‖x (i + 1) - u‖ ^ 2 := by
    have hik := mem_range.mp hi
    -- The values of `f + g` do not increase from `x (i + 1)` to `x k`, both finite.
    have hlast : F (x k) ≤ F (x (i + 1)) := by
      have h : (f (x k) : EReal) + g (x k) ≤ f (x (i + 1)) + g (x (i + 1)) :=
        hanti (Nat.succ_le_of_lt hik)
      simp only [F]
      rwa [← coe_add_toReal hg (hfin hk), ← coe_add_toReal hg (hfin le_add_self),
        EReal.coe_le_coe_iff] at h
    grw [hlast]
    simpa only [x, proxGradient_succ] using
      hc.mul_apply_proxGradientStep_sub_le hf hg hη hηK (hx i hik) hu hgu
  have hsum := (range k).card_nsmul_le_sum _ _ hstep
  simp only [card_range, nsmul_eq_mul, sum_range_sub', x, proxGradient_zero] at hsum
  have hreal : F (x k) ≤ F u + ‖x₀ - u‖ ^ 2 / (2 * η * k) := by
    rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
    linear_combination hsum + sq_nonneg ‖proxGradient f g η x₀ k - u‖
  rw [← coe_add_toReal hg (hfin hk), ← coe_add_toReal hg hgu, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact hreal

/-- A minimizer of `f + g` is a fixed point of the proximal gradient step, for `K`-smooth `f`,
closed proper convex `g` and every `0 < η`. No convexity of `f` is needed. -/
theorem proxGradientStep_eq_self_of_forall_le (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) {x : E}
    (hmin : ∀ u, (f x : EReal) + g x ≤ f u + g u) :
    proxGradientStep f g η x = x := by
  -- At the step `η' = 1 / (K + 1)`, sufficient decrease against minimality forces a fixed point.
  set η' : ℝ := 1 / (K + 1)
  have hη' : 0 < η' := by positivity
  have hη'K : η' * K ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  obtain ⟨v, hv⟩ := hg.exists_ne_top
  have hgx : g x ≠ ⊤ := by
    intro h
    have := hmin v
    rw [h, EReal.coe_add_top, top_le_iff, ← coe_add_toReal hg hv] at this
    exact EReal.coe_ne_top _ this
  set p := proxGradientStep f g η' x
  have h := mul_apply_proxGradientStep_sub_le_add (f := f) hg hη' x hgx
  have hup := hf.le_add_inner_gradient_add x p
  have hge : f x + (g x).toReal ≤ f p + (g p).toReal := by
    have := hmin p
    rwa [← coe_add_toReal hg hgx, ← coe_add_toReal hg (apply_proxGradientStep_ne_top hg hη' x),
      EReal.coe_le_coe_iff] at this
  simp only [sub_self, inner_zero_right, norm_zero, mul_zero, add_zero] at h
  have hup' := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 2 * η')
  have hK : η' * K * ‖p - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hη'K
  have hpx : p = x := by
    have hsq : ‖p - x‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))))
  -- So `-∇ f x` is a subgradient of `g` at `x`, which makes `x` a fixed point at every step.
  have hsub := (eq_prox_iff hg hη').1 (hpx.symm.trans (proxGradientStep_def f g η' x))
  rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη'.ne'] at hsub
  rw [proxGradientStep_def, eq_comm, eq_prox_iff hg hη, sub_sub_cancel_left, smul_neg,
    inv_smul_smul₀ hη.ne']
  exact hsub

/-- **The fixed points of the proximal gradient step are the minimizers.** For convex `K`-smooth
`f`, closed proper convex `g` and `0 < η`, `proxGradientStep f g η x = x` exactly when `x`
minimizes `f + g`. -/
theorem proxGradientStep_eq_self_iff (hf : LipschitzSmoothWith ℝ K f) (hc : ConvexOn ℝ univ f)
    (hg : ClosedProperConvex g) (hη : 0 < η) {x : E} :
    proxGradientStep f g η x = x ↔ ∀ u, (f x : EReal) + g x ≤ f u + g u := by
  refine ⟨fun hx u ↦ ?_, proxGradientStep_eq_self_of_forall_le hf hg hη⟩
  -- A fixed point makes `-∇ f x` a subgradient of `g` at `x`.
  rw [proxGradientStep_def, eq_comm, eq_prox_iff hg hη, sub_sub_cancel_left, smul_neg,
    inv_smul_smul₀ hη.ne'] at hx
  by_cases hgu : g u = ⊤
  · simp [hgu]
  have hsub := add_le_of_mem_subdifferential (innerₗ E) hx u
  have hgx := ne_top_of_mem_subdifferential _ hx
  rw [innerₗ_apply_apply, ← EReal.coe_toReal hgx (hg.ne_bot x),
    ← EReal.coe_toReal hgu (hg.ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_neg_right, real_inner_comm] at hsub
  have htan := hc.add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ u)
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at htan
  rw [← coe_add_toReal hg hgx, ← coe_add_toReal hg hgu, EReal.coe_le_coe_iff]
  linarith

/-- **The linear rate of proximal gradient descent for strongly convex `f`.** Let `f` be
`μ`-strongly convex with `0 ≤ μ` and `K`-smooth, `g` closed proper convex, and `xstar` a
minimizer of `f + g`. For `0 < η` with `η * (μ + K) ≤ 2`, the `k`-th iterate satisfies
`‖x_k - xstar‖ ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2`. -/
theorem proxGradient_strongConvex_rate (hμ : 0 ≤ μ) (hs : StrongConvexOn univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) {xstar : E}
    (hmin : ∀ u, (f xstar : EReal) + g xstar ≤ f u + g u) (hη : 0 < η)
    (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖proxGradient f g η x₀ k - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 := by
  -- The step is the nonexpansive `prox g η` after the contracting gradient step.
  have hcomp : proxGradientStep f g η = prox g η ∘ gradientStep f η :=
    funext fun x ↦ by rw [Function.comp_apply, proxGradientStep_def, gradientStep_def]
  have hstep : LipschitzWith (1 - η * μ).toNNReal (proxGradientStep f g η) := by
    simpa only [hcomp, one_mul] using (lipschitzWith_prox hg hη).comp
      (hs.lipschitzWith_gradientStep hf.differentiable hf.lipschitzWith_gradient hη.le hηK)
  have hfix := proxGradientStep_eq_self_of_forall_le hf hg hη hmin
  have hnorm : ‖proxGradient f g η x₀ k - xstar‖ ≤
      ((1 - η * μ).toNNReal : ℝ) ^ k * ‖x₀ - xstar‖ := by
    simpa only [proxGradient_def, Function.iterate_fixed hfix, NNReal.coe_pow] using
      lipschitzWith_iff_norm_sub_le.mp (hstep.iterate k) x₀ xstar
  -- For `0 < μ` the difference of the factors is `η * μ ^ 2 * (2 - η * (μ + K)) / (μ + K)`.
  have hfactor : ((1 - η * μ).toNNReal : ℝ) ^ 2 ≤ 1 - 2 * η * μ * K / (μ + K) := by
    rw [Real.coe_toNNReal']
    rcases hμ.eq_or_lt with rfl | hμ
    · simp
    rcases le_total (1 - η * μ) 0 with h | h
    · rw [max_eq_right h]
      have : 2 * η * μ * K / (μ + K) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      nlinarith
    · rw [max_eq_left h, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hηK (by positivity : 0 ≤ η * μ ^ 2)]
  calc ‖proxGradient f g η x₀ k - xstar‖ ^ 2
      ≤ (((1 - η * μ).toNNReal : ℝ) ^ k * ‖x₀ - xstar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (((1 - η * μ).toNNReal : ℝ) ^ 2) ^ k * ‖x₀ - xstar‖ ^ 2 := by ring
    _ ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hfactor k) (sq_nonneg _)

end TauCeti
