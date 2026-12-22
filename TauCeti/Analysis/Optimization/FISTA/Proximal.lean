/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.FISTA.Basic
public import TauCeti.Analysis.Optimization.FISTA.ConstantMomentum
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Optimization.ConvexSmooth

/-!
# FISTA with a proximal gradient step

Let `f : E → ℝ` be convex and `K`-smooth on a real Hilbert space, `g : E → EReal` closed proper
convex, and `F x = f x + g x`, an extended-real function. FISTA (Beck and Teboulle) runs the
momentum schemes of `TauCeti.fista` and `TauCeti.fistaConstantMomentum` with the proximal
gradient step `y ↦ prox g η (gradientStep f η y)`, that is
`x_k = prox g η (y_k - η • ∇f y_k)` at the extrapolated point `y_k`. With `g = 0` this is
Nesterov's accelerated gradient method, and with `g` the indicator of a closed convex set it is
the accelerated projected gradient method.

The convergence proofs of `TauCeti.fista_rate_of_descent` and
`TauCeti.fistaConstantMomentum_rate_of_descent` only use a descent inequality of the step map.
For the proximal gradient step `p = prox g η (gradientStep f η y)` of a `μ`-strongly convex,
`K`-smooth `f` with `η * K ≤ 1`, this is the **fundamental inequality** of proximal gradient
descent (Beck 2017, Theorem 10.16, there with `μ = 0`):

`2 * η * (F p - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖p - x‖ ^ 2`

for every `y` and every `x` in the effective domain of `g`, with `F` evaluated through the real
values of `g` there. It is the sum of the quadratic upper bound of `f` at `y`, the strong
convexity of `f` at `y`, and the subgradient inequality of `g` at `p` for the subgradient
`η⁻¹ • (y - η • ∇f y - p)` that characterizes the proximal point. Since `p` itself lies in the
effective domain of `g`, the two abstract rates apply with `S = {x | g x ≠ ⊤}`, and they are
stated here for `F` in `EReal`. The comparison point `u` is arbitrary: if `g u = ⊤` the bounds
are trivial, and taking `u` a minimizer of `F` bounds the suboptimality.

## Main statements

* `StrongConvexOn.mul_add_toReal_prox_gradientStep_sub_le`: the fundamental inequality of the
  proximal gradient step, for a strongly convex smooth function.
* `TauCeti.fista_rate`: the `O(1 / k ^ 2)` rate of FISTA,
  `F x_k ≤ F u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2)` for `k ≥ 1`.
* `TauCeti.fistaConstantMomentum_rate`: the accelerated linear rate of FISTA with constant
  momentum `(1 - s) / (1 + s)`, `s = √(η * μ)`, on a `μ`-strongly convex `f`:
  `F x_k ≤ F u + (1 - s) ^ k * ((F x₀).toReal - (F u).toReal + μ / 2 * ‖x₀ - u‖ ^ 2)` when
  `F x₀ ≠ ⊤`. For `0 < μ ≤ K`, `η = 1 / K` and `κ = K / μ` the factor is `1 - 1 / √κ` and the
  momentum is `(√κ - 1) / (√κ + 1)`.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), 183–202, Lemma 2.3 and Theorem 4.4.
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorems 10.16, 10.34 and 10.42.
-/

public section

open Set
open scoped NNReal Gradient RealInnerProductSpace

namespace TauCeti

/-- A bound on `F = f + g` through the real values of `g` lifts to `EReal`: if `g p ≠ ⊤` and
`f p + (g p).toReal - (f u + (g u).toReal) ≤ c` whenever `g u ≠ ⊤`, then
`F p ≤ F u + c`; when `g u = ⊤` the right side is `⊤`. -/
private theorem coe_add_le_coe_add_add_of_toReal {α : Type*} {f : α → ℝ} {g : α → EReal}
    {p u : α} {c : ℝ} (hbot : ∀ x, g x ≠ ⊥)
    (hp : g p ≠ ⊤) (h : g u ≠ ⊤ → f p + (g p).toReal - (f u + (g u).toReal) ≤ c) :
    (f p : EReal) + g p ≤ (f u : EReal) + g u + c := by
  by_cases hu : g u = ⊤
  · simp [hu]
  rw [← EReal.coe_toReal hp (hbot p), ← EReal.coe_toReal hu (hbot u)]
  norm_cast
  linarith [h hu]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {g : E → EReal}

/-! ### The fundamental inequality of the proximal gradient step -/

/-- **The fundamental inequality of the proximal gradient step** (Beck 2017, Theorem 10.16, in its
strongly convex form). Let `f` be globally `K`-smooth and `μ`-strongly convex on a set `s`
containing `y` and `x`, let `g` be closed proper convex with `g x ≠ ⊤`, and let `0 < η` with
`η * K ≤ 1`. Then the proximal gradient step `p = prox g η (gradientStep f η y)` satisfies
`2 * η * (F p - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖p - x‖ ^ 2`, where
`F = f + g` is evaluated through the real values of `g`, which are finite at `p` and `x`. The
modulus `μ` may be any real number; for `μ = 0` the function `f` need only be convex. -/
theorem _root_.StrongConvexOn.mul_add_toReal_prox_gradientStep_sub_le {s : Set E}
    (hs : StrongConvexOn s μ f) (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g)
    (hη : 0 < η) (hηK : η * K ≤ 1) {y x : E} (hy : y ∈ s) (hx : x ∈ s) (hgx : g x ≠ ⊤) :
    2 * η * (f (prox g η (gradientStep f η y)) +
        (g (prox g η (gradientStep f η y))).toReal - (f x + (g x).toReal)) ≤
      (1 - η * μ) * ‖y - x‖ ^ 2 - ‖prox g η (gradientStep f η y) - x‖ ^ 2 := by
  set z := gradientStep f η y with hz
  set p := prox g η z
  set w := ∇ f y
  have hgp := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (inv_smul_sub_prox_mem_subdifferential hg hη z) hgx
  rw [innerₗ_apply_apply, real_inner_smul_right] at hgp
  have htan := hs.add_add_le_of_hasFDerivWithinAt hy hx
    (hf.differentiable y).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left, norm_sub_rev x y] at htan
  have hup := hf.le_add_inner_gradient_add y p
  have hinv : η * (η⁻¹ * ⟪x - p, z - p⟫) = ⟪x - p, y - p⟫ - η * ⟪x - p, w⟫ := by
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul, hz, gradientStep_def, sub_right_comm,
      inner_sub_right, real_inner_smul_right]
  have hw : ⟪w, p - y⟫ - ⟪w, x - y⟫ + ⟪x - p, w⟫ = 0 := by
    rw [real_inner_comm w (x - p), ← inner_sub_right, ← inner_add_right,
      show p - y - (x - y) + (x - p) = 0 by abel, inner_zero_right]
  have hpol : 2 * ⟪x - p, y - p⟫ = ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have h := norm_sub_sq_real (x - p) (y - p)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  rw [norm_sub_rev x p, norm_sub_rev y p, norm_sub_rev x y] at hpol
  have hslack : 0 ≤ (1 - η * K) * ‖p - y‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linear_combination 2 * η * hup + 2 * η * htan + 2 * η * hgp - 2 * hinv + 2 * η * hw - hpol +
    hslack

/-! ### FISTA -/

/-- **The `O(1 / k ^ 2)` rate of FISTA** (Beck and Teboulle 2009, Theorem 4.4). Let `f` be convex
and `K`-smooth, `g` closed proper convex and `F = f + g`, and let `0 < η` with `η * K ≤ 1`. Then
for `k ≥ 1` the `k`-th iterate `x_k` of FISTA with the proximal gradient step
`prox g η ∘ gradientStep f η` satisfies `F x_k ≤ F u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2)` for
every `u`; taking `u` a minimizer of `F` bounds the suboptimality. The starting point `x₀` need
not lie in the effective domain of `g`. -/
theorem fista_rate (hc : ConvexOn ℝ univ f) (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ u : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (f (fista (prox g η ∘ gradientStep f η) x₀ k).1 : EReal) +
        g (fista (prox g η ∘ gradientStep f η) x₀ k).1 ≤
      (f u : EReal) + g u + ((2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) : ℝ) : EReal) := by
  have hs : StrongConvexOn univ 0 f := strongConvexOn_zero.2 hc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine coe_add_le_coe_add_add_of_toReal hg.ne_bot ?_ fun hu ↦ ?_
  · rw [fista_succ_fst]
    exact apply_prox_ne_top hg hη _
  refine fista_rate_of_descent (F := fun x ↦ f x + (g x).toReal) (S := {x | g x ≠ ⊤}) hη
    (fun y x hx ↦ ?_) (fun _ ↦ apply_prox_ne_top hg hη _) hu x₀ hk
  simpa using hs.mul_add_toReal_prox_gradientStep_sub_le hf hg hη hηK (mem_univ y)
    (mem_univ x) hx

/-! ### FISTA with constant momentum -/

/-- **The accelerated linear rate of FISTA with constant momentum** (Beck 2017, Theorem 10.42).
Let `f` be `μ`-strongly convex and `K`-smooth with `0 ≤ μ`, `g` closed proper convex and
`F = f + g`, and let `0 < η` with `η * K ≤ 1`; write `s = √(η * μ)`. If `F x₀ ≠ ⊤`, then for
every `k` the `k`-th iterate `x_k` of FISTA with the proximal gradient step
`prox g η ∘ gradientStep f η` and momentum `(1 - s) / (1 + s)` satisfies
`F x_k ≤ F u + (1 - s) ^ k * ((F x₀).toReal - (F u).toReal + μ / 2 * ‖x₀ - u‖ ^ 2)` for every
`u`; taking `u` the minimizer of `F` bounds the suboptimality. For `0 < μ`, `η = 1 / K` and
`κ = K / μ`, the factor `1 - s` is `1 - 1 / √κ` and the momentum is `(√κ - 1) / (√κ + 1)`. -/
theorem fistaConstantMomentum_rate (hs : StrongConvexOn univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g) (hμ : 0 ≤ μ) (hη : 0 < η)
    (hηK : η * K ≤ 1) {x₀ : E} (hx₀ : g x₀ ≠ ⊤) (u : E) (k : ℕ) :
    (f (fistaConstantMomentum (prox g η ∘ gradientStep f η)
          ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 : EReal) +
        g (fistaConstantMomentum (prox g η ∘ gradientStep f η)
          ((1 - √(η * μ)) / (1 + √(η * μ))) x₀ k).1 ≤
      (f u : EReal) + g u + (((1 - √(η * μ)) ^ k * (((f x₀ : EReal) + g x₀).toReal -
        ((f u : EReal) + g u).toReal + μ / 2 * ‖x₀ - u‖ ^ 2) : ℝ) : EReal) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim u x₀, Subsingleton.elim (fistaConstantMomentum _ _ x₀ k).1 x₀]
    simp
  have hημ : η * μ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hs.le_of_lipschitzSmoothWith hf nontrivial_univ) hη.le).trans hηK
  have hTS (y : E) : (prox g η ∘ gradientStep f η) y ∈ {x | g x ≠ ⊤} :=
    apply_prox_ne_top hg hη _
  refine coe_add_le_coe_add_add_of_toReal hg.ne_bot ?_ fun hu ↦ ?_
  · rcases k with _ | k
    · simpa using hx₀
    · rw [fistaConstantMomentum_succ_fst]
      exact hTS _
  have htoReal {x : E} (hx : g x ≠ ⊤) : ((f x : EReal) + g x).toReal = f x + (g x).toReal := by
    rw [← EReal.coe_toReal hx (hg.ne_bot x)]
    norm_cast
  rw [htoReal hx₀, htoReal hu]
  exact fistaConstantMomentum_rate_of_descent (F := fun x ↦ f x + (g x).toReal)
    (S := {x | g x ≠ ⊤}) hη hμ hημ
    (fun y x hx ↦ by
      simpa using hs.mul_add_toReal_prox_gradientStep_sub_le hf hg hη hηK (mem_univ y)
        (mem_univ x) hx)
    hTS hx₀ hu k

end TauCeti

end
