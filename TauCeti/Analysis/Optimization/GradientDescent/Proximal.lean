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
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential.Sum.InnerProduct
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# Proximal gradient descent

Let `f : E → ℝ` be a `K`-smooth function on a real Hilbert space and `g : E → EReal` a closed
proper convex function, and consider the composite objective `F x = f x + g x`, valued in
`EReal`. Proximal gradient descent (forward–backward splitting) with step size `η > 0` takes a
gradient step for the smooth part and then a proximal step for the nonsmooth part:

`proxGradientStep f g η x = prox g η (x - η • ∇ f x)`.

With `g = 0` it is gradient descent (`TauCeti.proxGradient_zero_eq_gradientDescent`), and with
`g` the indicator of a nonempty closed convex set `C` it is projected gradient descent
(`TauCeti.proxGradientStep_constraintIndicator`). With `g` a multiple of the `ℓ¹` norm it is ISTA,
since the proximal map is then soft thresholding.

Each proximal point is in the effective domain of `g`, so `F` is finite along the iterates after
the first step. Combining the proximal inequality `TauCeti.apply_prox_add_le` with the quadratic
upper bound of `f`, a proximal gradient step decreases `F` for `η * K ≤ 2`, without convexity of
`f`. If moreover `f` is `μ`-strongly convex and `η * K ≤ 1`, the tangent lower bound of `f` gives
the **descent inequality** for the step `p = proxGradientStep f g η x`,

`2 * η * (F p - F u) ≤ (1 - η * μ) * ‖x - u‖ ^ 2 - ‖p - u‖ ^ 2`,

for every `x` and every `u` in the effective domain of `g` (Beck 2017, Theorem 10.16). Here `F` is
evaluated through the real function `f + (g ·).toReal`, which agrees with `F` on the effective
domain of `g`. This is the hypothesis of the abstract rates of FISTA
(`TauCeti.fista_rate_of_descent`) and of FISTA with constant momentum
(`TauCeti.fistaConstantMomentum_rate_of_descent`).

For convex `f`, the descent inequality with `μ = 0`, telescoped along the iterates, gives the
`O(1 / k)` rate `F x_k ≤ F u + ‖x₀ - u‖ ^ 2 / (2 * η * k)` for every comparison point `u`; taking a
minimizer bounds the suboptimality. For convex differentiable `f`, the minimizers of `F` are the
fixed points of the proximal gradient step. If `f` is `μ`-strongly convex with `0 ≤ μ`, then
`prox g η` is nonexpansive and the gradient step contracts, so for `0 < η` with
`η * (μ + K) ≤ 2` the squared distance to a minimizer shrinks by the factor
`1 - 2 * η * μ * K / (μ + K)` per step, the factor of gradient descent
(`TauCeti.gradientDescent_strongConvex_rate`).

## Main definitions

* `TauCeti.proxGradientStep`: one step `x ↦ prox g η (x - η • ∇ f x)` of proximal gradient descent.
* `TauCeti.proxGradient`: the iterates of proximal gradient descent.

## Main statements

* `TauCeti.LipschitzSmoothWith.coe_apply_proxGradientStep_add_le`: sufficient decrease,
  `F (proxGradientStep f g η x) ≤ F x` for `0 < η` with `η * K ≤ 2`.
* `TauCeti.LipschitzSmoothWith.antitone_coe_apply_proxGradient_add`: the values of `F` along the
  iterates are nonincreasing.
* `TauCeti.coe_apply_proxGradient_add_ne_top`: `F` is finite along the iterates after the first.
* `StrongConvexOn.mul_apply_proxGradientStep_sub_le`, `ConvexOn.mul_apply_proxGradientStep_sub_le`:
  the descent inequality.
* `TauCeti.proxGradient_rate`: the `O(1 / k)` rate on a convex `K`-smooth `f`.
* `TauCeti.proxGradientStep_eq_self_iff`: the fixed points of the step are the minimizers of `F`.
* `TauCeti.proxGradient_strongConvex_rate`: the linear rate on a strongly convex `K`-smooth `f`.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), 183–202, Theorem 3.1.
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Lemma 10.4 and Theorems 10.16,
  10.21 and 10.29.
-/

public section

open Finset
open scoped NNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {g : E → EReal}

/-! ### The iteration -/

/-- One step of proximal gradient descent with step size `η`: a gradient step for `f` followed by
the proximal map of `g`, `x ↦ prox g η (x - η • ∇ f x)`. -/
noncomputable def proxGradientStep (f : E → ℝ) (g : E → EReal) (η : ℝ) (x : E) : E :=
  prox g η (gradientStep f η x)

/-- The `k`-th iterate of proximal gradient descent on `f + g` with step size `η`, started at
`x₀`. -/
noncomputable def proxGradient (f : E → ℝ) (g : E → EReal) (η : ℝ) (x₀ : E) (k : ℕ) : E :=
  (proxGradientStep f g η)^[k] x₀

theorem proxGradientStep_def (f : E → ℝ) (g : E → EReal) (η : ℝ) (x : E) :
    proxGradientStep f g η x = prox g η (gradientStep f η x) :=
  (rfl)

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

/-- For `0 ≤ η`, the proximal gradient step for `g = 0` is the gradient step. -/
@[simp]
theorem proxGradientStep_zero_eq_gradientStep (hη : 0 ≤ η) :
    proxGradientStep f 0 η = gradientStep f η :=
  funext fun _ ↦ prox_zero hη _

/-- For `0 ≤ η`, proximal gradient descent for `g = 0` is gradient descent. -/
theorem proxGradient_zero_eq_gradientDescent (hη : 0 ≤ η) :
    proxGradient f 0 η = gradientDescent f η := by
  ext x₀ k
  rw [proxGradient_def, gradientDescent_def, proxGradientStep_zero_eq_gradientStep hη]

/-- **Projected gradient descent.** For `η > 0` and the indicator of a nonempty closed convex set
`C`, the proximal gradient step is the gradient step followed by the metric projection onto `C`. -/
theorem proxGradientStep_constraintIndicator {C : Set E} (hne : C.Nonempty) (hc : IsClosed C)
    (hC : Convex ℝ C) (hη : 0 < η) (x : E) :
    proxGradientStep f (constraintIndicator C) η x = metricProj C (gradientStep f η x) := by
  rw [proxGradientStep_def, prox_constraintIndicator hne hc.isComplete hC hη]

/-- A closed proper convex function is finite at every proximal gradient step. -/
theorem apply_proxGradientStep_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) :
    g (proxGradientStep f g η x) ≠ ⊤ :=
  apply_prox_ne_top hg hη _

/-- The objective `f + g` is finite along proximal gradient descent after the first step. -/
theorem coe_apply_proxGradient_add_ne_top (hg : ClosedProperConvex g) (hη : 0 < η) (x₀ : E)
    {k : ℕ} (hk : 1 ≤ k) :
    (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) ≠ ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [proxGradient_succ]
  exact EReal.add_ne_top (EReal.coe_ne_top _) (apply_proxGradientStep_ne_top hg hη _)

/-! ### The descent inequality -/

omit [CompleteSpace E] in
/-- Where `g` is finite, the extended-real objective `f + g` is the real number
`f x + (g x).toReal`. -/
private theorem coe_add_eq_coe_add_toReal (hg : ClosedProperConvex g) {x : E} (hx : g x ≠ ⊤) :
    (f x : EReal) + g x = ((f x + (g x).toReal : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_toReal hx (hg.ne_bot x)]

/-- The basic estimate for a proximal gradient step `p` from `x`, before using any convexity of
`f`: for every `u` in the effective domain of `g`,
`2 * η * (f p + g p) + ‖p - u‖ ^ 2 ≤ 2 * η * (f x + ⟪∇ f x, u - x⟫ + g u) + ‖x - u‖ ^ 2 +
(η * K - 1) * ‖p - x‖ ^ 2`. It combines the proximal inequality with the quadratic upper bound
of `f`. -/
private theorem mul_apply_proxGradientStep_add_le (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (x : E) {u : E} (hu : g u ≠ ⊤) :
    2 * η * (f (proxGradientStep f g η x) + (g (proxGradientStep f g η x)).toReal) +
        ‖proxGradientStep f g η x - u‖ ^ 2 ≤
      2 * η * (f x + ⟪∇ f x, u - x⟫ + (g u).toReal) + ‖x - u‖ ^ 2 +
        (η * K - 1) * ‖proxGradientStep f g η x - x‖ ^ 2 := by
  have hprox := apply_prox_add_le hg hη (gradientStep f η x) u
  rw [← proxGradientStep_def, ← EReal.coe_toReal (apply_proxGradientStep_ne_top hg hη x)
    (hg.ne_bot _), ← EReal.coe_toReal hu (hg.ne_bot u)] at hprox
  norm_cast at hprox
  have hsmooth := hf.le_add_inner_gradient_add x (proxGradientStep f g η x)
  -- Expand the distances from the gradient point `x + (-η) • ∇ f x`.
  have hpy := norm_add_smul_sub_sq x (∇ f x) (proxGradientStep f g η x) (-η)
  have huy := norm_add_smul_sub_sq x (∇ f x) u (-η)
  rw [neg_smul, ← sub_eq_add_neg, ← gradientStep_def] at hpy huy
  generalize proxGradientStep f g η x = p at *
  generalize gradientStep f η x = y at *
  have hprox' := mul_le_mul_of_nonneg_left hprox (by positivity : (0 : ℝ) ≤ 2 * η)
  rw [mul_add, mul_add, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
    norm_sub_rev p y, norm_sub_rev u y, norm_sub_rev u p] at hprox'
  have hpx : ⟪∇ f x, x - p⟫ = -⟪∇ f x, p - x⟫ := by rw [← inner_neg_right, neg_sub]
  have hux : ⟪∇ f x, x - u⟫ = -⟪∇ f x, u - x⟫ := by rw [← inner_neg_right, neg_sub]
  rw [hpx, norm_sub_rev x p] at hpy
  rw [hux] at huy
  linear_combination hprox' + 2 * η * hsmooth - hpy + huy

/-- **Sufficient decrease for a proximal gradient step.** For a `K`-smooth `f`, a closed proper
convex `g` and `0 < η` with `η * K ≤ 2`, the proximal gradient step does not increase the objective:
`f p + g p ≤ f x + g x` for `p = proxGradientStep f g η x`. No convexity of `f` is needed. -/
theorem LipschitzSmoothWith.coe_apply_proxGradientStep_add_le (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 2) (x : E) :
    (f (proxGradientStep f g η x) : EReal) + g (proxGradientStep f g η x) ≤ f x + g x := by
  by_cases hx : g x = ⊤
  · rw [hx, EReal.coe_add_top]
    exact le_top
  rw [coe_add_eq_coe_add_toReal hg hx,
    coe_add_eq_coe_add_toReal hg (apply_proxGradientStep_ne_top hg hη x), EReal.coe_le_coe_iff]
  have h := mul_apply_proxGradientStep_add_le hf hg hη x hx
  simp only [sub_self, inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * η)
  nlinarith [sq_nonneg ‖proxGradientStep f g η x - x‖]

/-- For a `K`-smooth `f`, a closed proper convex `g` and `0 < η` with `η * K ≤ 2`, the values of
the objective `f + g` along proximal gradient descent are nonincreasing. -/
theorem LipschitzSmoothWith.antitone_coe_apply_proxGradient_add (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 2) (x₀ : E) :
    Antitone fun k ↦ (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [proxGradient_succ] using hf.coe_apply_proxGradientStep_add_le hg hη hηK _

end TauCeti

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {g : E → EReal} {s : Set E}

/-- **The descent inequality for proximal gradient descent** (Beck, Theorem 10.16). Let `f` be
globally `K`-smooth and `μ`-strongly convex on a set `s` containing `x` and `u`, let `g` be closed
proper convex with `g u ≠ ⊤`, and `0 < η` with `η * K ≤ 1`. Then the proximal gradient step
`p = proxGradientStep f g η x` satisfies
`2 * η * (f p + g p - (f u + g u)) ≤ (1 - η * μ) * ‖x - u‖ ^ 2 - ‖p - u‖ ^ 2`, where `g` is
evaluated through `EReal.toReal`; both `g p` and `g u` are finite. The modulus `μ` may be any real
number. -/
theorem StrongConvexOn.mul_apply_proxGradientStep_sub_le (hs : StrongConvexOn s μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1)
    {x u : E} (hx : x ∈ s) (hu : u ∈ s) (hgu : g u ≠ ⊤) :
    2 * η * (f (proxGradientStep f g η x) + (g (proxGradientStep f g η x)).toReal -
        (f u + (g u).toReal)) ≤
      (1 - η * μ) * ‖x - u‖ ^ 2 - ‖proxGradientStep f g η x - u‖ ^ 2 := by
  have h := mul_apply_proxGradientStep_add_le hf hg hη x hgu
  have htan := hs.add_add_le_of_hasFDerivWithinAt hx hu
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at htan
  have hrest : (η * K - 1) * ‖proxGradientStep f g η x - x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [norm_sub_rev u x] at htan
  linear_combination h + 2 * η * htan + hrest

/-- **The descent inequality for proximal gradient descent on a convex function.** Let `f` be
globally `K`-smooth and convex on a set `s` containing `x` and `u`, let `g` be closed proper convex
with `g u ≠ ⊤`, and `0 < η` with `η * K ≤ 1`. Then `p = proxGradientStep f g η x` satisfies
`2 * η * (f p + g p - (f u + g u)) ≤ ‖x - u‖ ^ 2 - ‖p - u‖ ^ 2`, where `g` is evaluated through
`EReal.toReal`. -/
theorem ConvexOn.mul_apply_proxGradientStep_sub_le (hc : ConvexOn ℝ s f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1)
    {x u : E} (hx : x ∈ s) (hu : u ∈ s) (hgu : g u ≠ ⊤) :
    2 * η * (f (proxGradientStep f g η x) + (g (proxGradientStep f g η x)).toReal -
        (f u + (g u).toReal)) ≤
      ‖x - u‖ ^ 2 - ‖proxGradientStep f g η x - u‖ ^ 2 := by
  simpa using (strongConvexOn_zero.2 hc).mul_apply_proxGradientStep_sub_le hf hg hη hηK hx hu hgu

namespace TauCeti

/-! ### Rates -/

/-- **The `O(1 / k)` rate of proximal gradient descent** (Beck–Teboulle, Theorem 3.1). Let `f` be
convex and `K`-smooth, `g` closed proper convex, and `0 < η` with `η * K ≤ 1`. Then for `k ≥ 1`
and every `u`, the `k`-th iterate `x_k` of proximal gradient descent satisfies
`f x_k + g x_k ≤ f u + g u + ‖x₀ - u‖ ^ 2 / (2 * η * k)`. Taking `u` a minimizer of `f + g` bounds
the suboptimality. -/
theorem proxGradient_rate (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ u : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (f (proxGradient f g η x₀ k) : EReal) + g (proxGradient f g η x₀ k) ≤
      f u + g u + ((‖x₀ - u‖ ^ 2 / (2 * η * k) : ℝ) : EReal) := by
  by_cases hgu : g u = ⊤
  · rw [hgu, EReal.coe_add_top, EReal.top_add_coe]
    exact le_top
  have hfin (j : ℕ) (hj : 1 ≤ j) : g (proxGradient f g η x₀ j) ≠ ⊤ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [proxGradient_succ]
    exact apply_proxGradientStep_ne_top hg hη _
  -- The descent inequality at each step, against `u`.
  have hstep (i : ℕ) : 2 * η * (f (proxGradient f g η x₀ (i + 1)) +
      (g (proxGradient f g η x₀ (i + 1))).toReal - (f u + (g u).toReal)) ≤
      ‖proxGradient f g η x₀ i - u‖ ^ 2 - ‖proxGradient f g η x₀ (i + 1) - u‖ ^ 2 := by
    rw [proxGradient_succ]
    exact hc.mul_apply_proxGradientStep_sub_le hf hg hη hηK (Set.mem_univ _) (Set.mem_univ u) hgu
  -- The objective does not increase along the iterates.
  have hanti (i : ℕ) (hi : i + 1 ≤ k) : f (proxGradient f g η x₀ k) +
      (g (proxGradient f g η x₀ k)).toReal ≤ f (proxGradient f g η x₀ (i + 1)) +
      (g (proxGradient f g η x₀ (i + 1))).toReal := by
    have h := hf.antitone_coe_apply_proxGradient_add hg hη (by linarith) x₀ hi
    dsimp only at h
    rwa [coe_add_eq_coe_add_toReal hg (hfin k hk),
      coe_add_eq_coe_add_toReal hg (hfin (i + 1) le_add_self), EReal.coe_le_coe_iff] at h
  rw [coe_add_eq_coe_add_toReal hg (hfin k hk), coe_add_eq_coe_add_toReal hg hgu,
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
  have h0 : proxGradient f g η x₀ 0 = x₀ := proxGradient_zero f g η x₀
  generalize proxGradient f g η x₀ = x at hstep hanti h0 ⊢
  have hsum : ∀ i ∈ range k, 2 * η * (f (x k) + (g (x k)).toReal - (f u + (g u).toReal)) ≤
      ‖x i - u‖ ^ 2 - ‖x (i + 1) - u‖ ^ 2 := fun i hi ↦
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti i (mem_range.1 hi)) _)
      (by positivity)).trans (hstep i)
  have htel := (range k).card_nsmul_le_sum _ _ hsum
  rw [card_range, nsmul_eq_mul, sum_range_sub', h0] at htel
  linear_combination htel + sq_nonneg ‖x k - u‖

/-- **The fixed points of the proximal gradient step are the minimizers.** Let `f` be convex and
differentiable, `g` closed proper convex, and `0 < η`. Then `proxGradientStep f g η x = x` exactly
when `x` minimizes `f + g`. -/
theorem proxGradientStep_eq_self_iff (hc : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hg : ClosedProperConvex g) (hη : 0 < η) {x : E} :
    proxGradientStep f g η x = x ↔ ∀ y, (f x : EReal) + g x ≤ f y + g y := by
  -- Both sides say that `-∇ f x` is a subgradient of `g` at `x`.
  have hstep : η⁻¹ • (gradientStep f η x - x) = -∇ f x := by
    rw [gradientStep_def, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη.ne']
  rw [proxGradientStep_def, eq_comm, eq_prox_iff hg hη, hstep]
  constructor
  · intro hsub y
    have htan := (strongConvexOn_zero.2 hc).add_add_le_of_hasFDerivWithinAt (Set.mem_univ x)
      (Set.mem_univ y) (hf x).hasFDerivAt.hasFDerivWithinAt
    rw [← inner_gradient_left] at htan
    have hgx := ne_top_of_mem_subdifferential _ hsub
    have hsub' := add_le_of_mem_subdifferential (innerₗ E) hsub y
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub'
    by_cases hgy : g y = ⊤
    · rw [hgy, EReal.coe_add_top]
      exact le_top
    rw [coe_add_eq_coe_add_toReal hg hgx, coe_add_eq_coe_add_toReal hg hgy,
      EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hgx (hg.ne_bot x), ← EReal.coe_toReal hgy (hg.ne_bot y),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub'
    simp only [zero_div, zero_mul, add_zero] at htan
    linarith
  · intro hmin
    obtain ⟨z, hz⟩ := hg.exists_ne_top
    have hgx : g x ≠ ⊤ := fun h ↦ by
      have := hmin z
      rw [h, EReal.coe_add_top, top_le_iff] at this
      exact EReal.add_ne_top (EReal.coe_ne_top _) hz this
    -- `0` is a subgradient of `g + f` at its minimizer `x`; split it by the sum rule.
    have h0 : (0 : E) ∈ subdifferential (innerₗ E) (g + fun z ↦ (f z : EReal)) x := by
      rw [mem_subdifferential_iff]
      refine ⟨?_, ?_, fun y ↦ ?_⟩
      · rw [Pi.add_apply]
        exact EReal.add_ne_bot_iff.2 ⟨hg.ne_bot x, EReal.coe_ne_bot _⟩
      · rw [Pi.add_apply]
        exact EReal.add_ne_top hgx (EReal.coe_ne_top _)
      · simpa [Pi.add_apply, add_comm (g _)] using hmin y
    have hcont : ContinuousAt (fun z ↦ (f z : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp (hf x).continuousAt
    rw [subdifferential_innerₗ_add_of_continuousAt hg.convex_epigraph hc.convex_epigraph_coe hgx
      (EReal.coe_ne_top _) hcont x] at h0
    obtain ⟨b, hb, a, ha, hab⟩ := h0
    have hgrad : a = ∇ f x := by
      have h := gradient_toReal_eq_of_mem_subdifferential ha
        (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (by simpa using hf x)
      simp only [EReal.toReal_coe] at h
      exact h.symm
    rwa [← hgrad, ← eq_neg_of_add_eq_zero_left hab]

/-- **The linear rate of proximal gradient descent on a strongly convex function** (Beck,
Theorem 10.29, with the factor of gradient descent). Let `f` be `μ`-strongly convex and `K`-smooth
with `0 ≤ μ`, `g` closed proper convex, `xstar` a minimizer of `f + g`, and `0 < η` with
`η * (μ + K) ≤ 2`. Then
`‖x_k - xstar‖ ^ 2 ≤ (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2`. -/
theorem proxGradient_strongConvex_rate (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) {xstar : E}
    (hmin : ∀ y, (f xstar : EReal) + g xstar ≤ f y + g y) (hη : 0 < η)
    (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖proxGradient f g η x₀ k - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 := by
  have hfix := (proxGradientStep_eq_self_iff (strongConvexOn_zero.1 (hs.mono hμ))
    hf.differentiable hg hη).2 hmin
  -- One step: `prox g η` is nonexpansive and the gradient step contracts.
  have hone (x : E) : ‖proxGradientStep f g η x - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) * ‖x - xstar‖ ^ 2 := by
    conv_lhs => rw [← hfix]
    rw [proxGradientStep_def, proxGradientStep_def]
    refine le_trans ?_ (hs.norm_gradientStep_sub_gradientStep_sq_le_of_mul_add_le_two hμ hf hη.le
      hηK x xstar)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using (lipschitzWith_prox hg hη).norm_sub_le (gradientStep f η x)
      (gradientStep f η xstar)
  -- The factor is nonnegative, since `4 * μ * K ≤ (μ + K) ^ 2`.
  have hfactor : 0 ≤ 1 - 2 * η * μ * K / (μ + K) := by
    rcases (add_nonneg hμ K.coe_nonneg).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, sub_zero]
      exact zero_le_one
    rw [sub_nonneg, div_le_one hpos]
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hηK (mul_nonneg hμ K.coe_nonneg), sq_nonneg (μ - K)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [proxGradient_succ, pow_succ' (1 - 2 * η * μ * K / (μ + K)) k, mul_assoc]
    exact (hone _).trans (mul_le_mul_of_nonneg_left ih hfactor)

end TauCeti

end
