/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Optimization.GradientDescent.Convex
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
import TauCeti.Analysis.Variational.FirstVariation

/-!
# Proximal gradient descent

Let `f : E → ℝ` be a `K`-smooth function on a real Hilbert space and `g : E → EReal` a closed
proper convex function, and write `F x = f x + g x` (an extended real). Proximal gradient descent
(forward–backward splitting) with step size `η > 0` takes an explicit gradient step on `f` and an
implicit (proximal) step on `g`:

`proxGradientStep f g η x = prox g η (x - η • ∇ f x)`.

With `g = 0` it is gradient descent (`TauCeti.proxGradientStep_zero`), and with `g` the indicator
of a nonempty closed convex set it is projected gradient descent
(`TauCeti.proxGradientStep_constraintIndicator`).

The `O(1 / k)` rate rests on one inequality. With `p = proxGradientStep f g η y`, the proximal
inequality `TauCeti.apply_prox_add_le` for `g`, the quadratic upper bound of `f` and the tangent
bound of a convex `f` combine, for `η * K ≤ 1` and every `u` in the effective domain of `g`, to

`2 * η * (F p - F u) ≤ ‖y - u‖ ^ 2 - ‖p - u‖ ^ 2`

(`ConvexOn.mul_apply_proxGradientStep_sub_le`, stated with real values). It is the descent
inequality consumed by FISTA (`TauCeti.fista_rate_of_descent`).

Separately, for `η * K ≤ 2` and with no convexity of `f`, the proximal inequality at `u = y` and
the quadratic upper bound of `f` show that `F p ≤ F y`, so `F` does not increase along the
iterates. For convex `f` and `η * K ≤ 1`, summing the displayed inequality along the iterates and
using this monotonicity gives the `O(1 / k)` rate

`F x_k ≤ F u + ‖x₀ - u‖ ^ 2 / (2 * η * k)`.

The fixed points of the proximal gradient step are the points where `-∇ f x` is a subgradient of
`g`. A minimizer of `F` at which `f` is differentiable is a fixed point, and for convex `f` the
fixed points are exactly the minimizers of `F`.

For `μ`-strongly convex `f` with `0 ≤ μ` and `η * (μ + K) ≤ 2`, the gradient step is
`max (1 - η * μ) 0`-Lipschitz and `prox g η` is nonexpansive, so the proximal gradient step is
`max (1 - η * μ) 0`-Lipschitz. This gives
`‖x_k - x⋆‖ ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - x⋆‖ ^ 2`. The factor lies in `[0, 1)`
when `η`, `μ` and `K` are all positive, which is a linear rate; if `μ` or `K` vanishes it equals
one, and the bound only says that the distance to `x⋆` does not increase. When `μ ≤ K` the condition
`η * (μ + K) ≤ 2` allows every step size with `η * K ≤ 1`, and strictly more when `μ < K`.

The rate proofs adapt the gradient-descent formalizations `TauCeti.gradientDescent_convex_rate`,
`StrongConvexOn.norm_gradientDescent_sub_le` and `TauCeti.gradientDescent_strongConvex_rate`,
sharing their telescoping and squaring steps through `TauCeti.sub_le_div_of_forall_mul_sub_le_sub`
and `TauCeti.sq_le_pow_mul_sq_of_le_toNNReal_pow_mul`.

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
* `TauCeti.proxGradientStep_eq_self_iff_mem_subdifferential`: the fixed points are the points
  where `-∇ f x` is a subgradient of `g`.
* `DifferentiableAt.proxGradientStep_eq_self_of_forall_le`: a minimizer of `F` at which `f` is
  differentiable is a fixed point; `g` need only have convex epigraph and be proper.
* `DifferentiableAt.proxGradientStep_eq_self_iff`: for convex `f`, the fixed points are the
  minimizers of `F`.
* `StrongConvexOn.lipschitzWith_proxGradientStep`: for strongly convex `f`, the step is
  `max (1 - η * μ) 0`-Lipschitz.
* `TauCeti.proxGradient_strongConvex_rate`: the squared-distance rate for strongly convex `f`.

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

/-- Running proximal gradient descent for `k + n` steps is running it for `k` steps from the
`n`-th iterate. -/
theorem proxGradient_add (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) (k n : ℕ) :
    proxGradient f g η x₀ (k + n) = proxGradient f g η (proxGradient f g η x₀ n) k := by
  simp only [proxGradient_def, Function.iterate_add_apply]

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

/-- **Projected gradient descent.** For the indicator of a nonempty complete convex set `C`, in
particular a nonempty closed convex set, and `0 < η`, the proximal gradient step is the gradient
step followed by the metric projection onto `C`. -/
theorem proxGradientStep_constraintIndicator (f : E → ℝ) {C : Set E} (hne : C.Nonempty)
    (hc : IsComplete C) (hC : Convex ℝ C) (hη : 0 < η) :
    proxGradientStep f (constraintIndicator C) η = metricProj C ∘ gradientStep f η :=
  funext fun x ↦ by
    rw [proxGradientStep, prox_constraintIndicator hne hc hC hη, Function.comp_apply]

/-- A closed proper convex function is finite at every value of the proximal gradient step. -/
theorem apply_proxGradientStep_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    g (proxGradientStep f g η x) ≠ ⊤ :=
  apply_prox_ne_top hg hη _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Where `g` is finite, `f + g` is the real number `f x + (g x).toReal`. -/
private theorem coe_add_toReal (hbot : ∀ x, g x ≠ ⊥) {x : E} (hx : g x ≠ ⊤) :
    ((f x + (g x).toReal : ℝ) : EReal) = (f x : EReal) + g x := by
  rw [EReal.coe_add, EReal.coe_toReal hx (hbot x)]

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

/-- **A proximal gradient step does not increase the objective.** For `K`-smooth `f`, closed proper
convex `g` and `0 < η` with `η * K ≤ 2`, the value of `f + g` after the step is at most its value
before. No convexity of `f` is needed. -/
theorem LipschitzSmoothWith.apply_proxGradientStep_le (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 2) (y : E) :
    (f (proxGradientStep f g η y) : EReal) + g (proxGradientStep f g η y) ≤ f y + g y := by
  by_cases hgy : g y = ⊤
  · simp [hgy]
  have h := mul_apply_proxGradientStep_sub_le_add (f := f) hg hη y hgy
  have hup := hf.le_add_inner_gradient_add y (proxGradientStep f g η y)
  have hK : η * K * ‖proxGradientStep f g η y - y‖ ^ 2 ≤ 2 * ‖proxGradientStep f g η y - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hηK (sq_nonneg _)
  rw [← coe_add_toReal hg.ne_bot hgy,
    ← coe_add_toReal hg.ne_bot (apply_proxGradientStep_ne_top hg hη y), EReal.coe_le_coe_iff]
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
  rw [proxGradient_succ]
  exact EReal.add_ne_top (EReal.coe_ne_top _) (apply_proxGradientStep_ne_top hg hη _)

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
  have hfin {j : ℕ} (hj : 1 ≤ j) : g (proxGradient f g η x₀ j) ≠ ⊤ := by
    simpa using apply_proxGradient_ne_top (f := f) hg hη x₀ hj
  have hanti := hf.antitone_apply_proxGradient hg hη (hηK.trans one_le_two) x₀
  rw [← coe_add_toReal hg.ne_bot (hfin hk), ← coe_add_toReal hg.ne_bot hgu, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← sub_le_iff_le_add']
  have h := sub_le_div_of_forall_mul_sub_le_sub
    (a := fun i ↦ f (proxGradient f g η x₀ i) + (g (proxGradient f g η x₀ i)).toReal)
    (c := f u + (g u).toReal) (d := fun i ↦ ‖proxGradient f g η x₀ i - u‖ ^ 2) hη hk
    (sq_nonneg _) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · rwa [proxGradient_zero] at h
  -- The values of `f + g` do not increase from the iterate `i + 1` to the iterate `k`.
  · have h : (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) ≤
        f (proxGradient f g η x₀ (i + 1)) + g (proxGradient f g η x₀ (i + 1)) :=
      hanti (Nat.succ_le_of_lt hi)
    rwa [← coe_add_toReal hg.ne_bot (hfin hk), ← coe_add_toReal hg.ne_bot (hfin le_add_self),
      EReal.coe_le_coe_iff] at h
  · simpa only [proxGradient_succ] using
      hc.mul_apply_proxGradientStep_sub_le hf hg hη hηK (hx i hi) hu hgu

/-- The fixed points of the proximal gradient step, for closed proper convex `g` and `0 < η`, are
the points `x` where `-∇ f x` is a subgradient of `g`. No assumption on `f` is needed. -/
theorem proxGradientStep_eq_self_iff_mem_subdifferential (hg : ClosedProperConvex g) (hη : 0 < η)
    {x : E} : proxGradientStep f g η x = x ↔ -∇ f x ∈ subdifferential (innerₗ E) g x := by
  rw [proxGradientStep_def, eq_comm, eq_prox_iff hg hη, sub_sub_cancel_left, smul_neg,
    inv_smul_smul₀ hη.ne']

/-- A minimizer `x` of `f + g` is a fixed point of the proximal gradient step, for `f`
differentiable at `x`, `g` with convex epigraph that never takes the value `⊥` and is finite
somewhere, and every `0 < η`. No convexity or smoothness of `f` and no lower semicontinuity of `g`
is needed. -/
theorem _root_.DifferentiableAt.proxGradientStep_eq_self_of_forall_le {x : E}
    (hf : DifferentiableAt ℝ f x) (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hbot : ∀ u, g u ≠ ⊥) (htop : ∃ u, g u ≠ ⊤) (hη : 0 < η)
    (hmin : ∀ u, (f x : EReal) + g x ≤ f u + g u) :
    proxGradientStep f g η x = x := by
  obtain ⟨v, hv⟩ := htop
  have hgx : g x ≠ ⊤ := by
    simpa using ne_top_of_le_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hv) (hmin v)
  rw [proxGradientStep_def]
  refine prox_eq_of_mem_subdifferential hη ?_
  rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη.ne',
    mem_subdifferential_iff_forall_toReal_add_le _ hbot hgx]
  intro u hgu
  -- `(x, g x)` minimizes `(z, t) ↦ f z + t` on the convex epigraph of `g`, so the derivative of
  -- this map there is nonnegative in the direction of `(u, g u)`.
  have hmem {z : E} (hz : g z ≠ ⊤) : (z, (g z).toReal) ∈ {p : E × ℝ | g p.1 ≤ p.2} := by
    simp only [mem_ofPred_eq, EReal.coe_toReal hz (hbot z), le_refl]
  have hmin' : IsMinOn (fun p : E × ℝ ↦ f p.1 + p.2) {p : E × ℝ | g p.1 ≤ p.2}
      (x, (g x).toReal) := fun p hp ↦ by
    have h := (hmin p.1).trans (add_le_add_right hp _)
    rwa [← coe_add_toReal hbot hgx, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hderiv : HasFDerivAt (fun p : E × ℝ ↦ f p.1 + p.2)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E ℝ) + ContinuousLinearMap.snd ℝ E ℝ)
      (x, (g x).toReal) :=
    (hf.hasFDerivAt.comp _ hasFDerivAt_fst).add hasFDerivAt_snd
  have h := hmin'.isLocalMinOn.hasFDerivWithinAt_apply_sub_nonneg
    (hconv.starConvex (hmem hgx)) hderiv.hasFDerivWithinAt (hmem hgu)
  simp only [Prod.mk_sub_mk, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ← inner_gradient_left, ContinuousLinearMap.coe_snd'] at h
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  linarith

/-- **The fixed points of the proximal gradient step are the minimizers.** For `f` convex and
differentiable at `x`, closed proper convex `g` and `0 < η`, `proxGradientStep f g η x = x`
exactly when `x` minimizes `f + g`. -/
theorem _root_.DifferentiableAt.proxGradientStep_eq_self_iff {x : E}
    (hf : DifferentiableAt ℝ f x) (hc : ConvexOn ℝ univ f) (hg : ClosedProperConvex g)
    (hη : 0 < η) : proxGradientStep f g η x = x ↔ ∀ u, (f x : EReal) + g x ≤ f u + g u := by
  refine ⟨fun hx u ↦ ?_,
    hf.proxGradientStep_eq_self_of_forall_le hg.convex_epigraph hg.ne_bot hg.exists_ne_top hη⟩
  rw [proxGradientStep_eq_self_iff_mem_subdifferential hg hη] at hx
  by_cases hgu : g u = ⊤
  · simp [hgu]
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hx hgu
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub
  have htan := hc.inner_gradient_sub_le hf u
  rw [← coe_add_toReal hg.ne_bot (ne_top_of_mem_subdifferential _ hx),
    ← coe_add_toReal hg.ne_bot hgu, EReal.coe_le_coe_iff]
  linarith

/-- **The proximal gradient step is Lipschitz for strongly convex `f`.** For a differentiable,
`μ`-strongly convex `f` with `K`-Lipschitz gradient, closed proper convex `g`, `0 < η` and
`η * (μ + K) ≤ 2`, the proximal gradient step is `(1 - η * μ)`-Lipschitz, where
`(1 - η * μ).toNNReal` is `max (1 - η * μ) 0`. The modulus `μ` may be any real number. -/
theorem _root_.StrongConvexOn.lipschitzWith_proxGradientStep (hs : StrongConvexOn univ μ f)
    (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f)) (hg : ClosedProperConvex g)
    (hη : 0 < η) (hηK : η * (μ + K) ≤ 2) :
    LipschitzWith (1 - η * μ).toNNReal (proxGradientStep f g η) := by
  -- The step is the nonexpansive `prox g η` after the gradient step.
  have hcomp : proxGradientStep f g η = prox g η ∘ gradientStep f η := rfl
  simpa only [hcomp, one_mul] using
    (lipschitzWith_prox hg hη).comp (hs.lipschitzWith_gradientStep hf hL hη.le hηK)

/-- **The rate of proximal gradient descent for strongly convex `f`.** Let `f` be `μ`-strongly
convex with `0 ≤ μ` and `K`-smooth, `g` closed proper convex, and `xstar` a minimizer of `f + g`.
For `0 < η` with `η * (μ + K) ≤ 2`, the `k`-th iterate satisfies
`‖x_k - xstar‖ ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2`. The factor lies in
`[0, 1)` when `μ` and `K` are positive, a linear rate; if `μ` or `K` vanishes it equals one. -/
theorem proxGradient_strongConvex_rate (hμ : 0 ≤ μ) (hs : StrongConvexOn univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) {xstar : E}
    (hmin : ∀ u, (f xstar : EReal) + g xstar ≤ f u + g u) (hη : 0 < η)
    (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖proxGradient f g η x₀ k - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 := by
  have hstep := hs.lipschitzWith_proxGradientStep hf.differentiable hf.lipschitzWith_gradient hg
    hη hηK
  have hfix := (hf.differentiable xstar).proxGradientStep_eq_self_of_forall_le hg.convex_epigraph
    hg.ne_bot hg.exists_ne_top hη hmin
  refine sq_le_pow_mul_sq_of_le_toNNReal_pow_mul hμ hη.le hηK (norm_nonneg _) ?_
  simpa only [proxGradient_def, Function.iterate_fixed hfix, NNReal.coe_pow] using
    lipschitzWith_iff_norm_sub_le.mp (hstep.iterate k) x₀ xstar

end TauCeti
