/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.FISTA.Basic
public import TauCeti.Analysis.Optimization.FISTA.ConstantMomentum
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.ProximalMap.GradientStep
import TauCeti.Data.EReal.Operations

/-!
# FISTA with a proximal gradient step

Let `f : E → ℝ` be convex and `K`-smooth on a real Hilbert space, `g : E → EReal` closed proper
convex, and `F x = f x + g x`, an extended-real function. Throughout, the step size `η` satisfies
`0 < η` and `η * K ≤ 1`. FISTA (Beck and Teboulle) runs the momentum schemes of `TauCeti.fista`
and `TauCeti.fistaConstantMomentum` with the proximal gradient step
`y ↦ prox g η (gradientStep f η y)`, that is `x_k = prox g η (y_k - η • ∇f y_k)` at the
extrapolated point `y_k`. With `g = 0` this is Nesterov's accelerated gradient method, and with
`g` the indicator of a closed convex set it is the accelerated projected gradient method.

The convergence proofs of `TauCeti.fista_rate_of_descent` and
`TauCeti.fistaConstantMomentum_rate_of_descent` only use a descent inequality of the step map.
For the proximal gradient step `p = prox g η (gradientStep f η y)` of a `μ`-strongly convex,
`K`-smooth `f` with `0 < η` and `η * K ≤ 1`, this is the **fundamental inequality** of proximal
gradient descent (Beck 2017, Theorem 10.16, there with `μ = 0`),
`StrongConvexOn.mul_add_toReal_prox_gradientStep_sub_le`:

`2 * η * (F p - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖p - x‖ ^ 2`

for every `y` and every `x` in the effective domain of `g`, with `F` evaluated through the real
values of `g` there. Since `p` itself lies in the effective domain of `g`, the two abstract rates
apply with `S = {x | g x ≠ ⊤}`, and they are stated here for `F` in `EReal`. The comparison point
`u` is arbitrary: if `g u = ⊤` the bounds are trivial, and taking `u` a minimizer of `F` bounds
the suboptimality.

## Main statements

* `ConvexOn.fista_rate`: the `O(1 / k ^ 2)` rate of FISTA for `0 < η`, `η * K ≤ 1`,
  `F x_k ≤ F u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2)` for `k ≥ 1`.
* `StrongConvexOn.fistaConstantMomentum_rate`: for `0 < η`, `η * K ≤ 1`, the accelerated linear
  rate of FISTA with constant momentum `(1 - s) / (1 + s)`, `s = √(η * μ)`, on a `μ`-strongly
  convex `f`:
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {g : E → EReal}

/-! ### FISTA -/

/-- **The `O(1 / k ^ 2)` rate of FISTA** (Beck and Teboulle 2009, Theorem 4.4). Let `f` be convex
and `K`-smooth, `g` closed proper convex and `F = f + g`, and let `0 < η` with `η * K ≤ 1`. Then
for `k ≥ 1` the `k`-th iterate `x_k` of FISTA with the proximal gradient step
`prox g η ∘ gradientStep f η` satisfies `F x_k ≤ F u + 2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2)` for
every `u`; taking `u` a minimizer of `F` bounds the suboptimality. The starting point `x₀` need
not lie in the effective domain of `g`. -/
theorem _root_.ConvexOn.fista_rate (hc : ConvexOn ℝ univ f) (hf : LipschitzSmoothWith ℝ K f)
    (hg : ClosedProperConvex g) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ u : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (f (fista (prox g η ∘ gradientStep f η) x₀ k).1 : EReal) +
        g (fista (prox g η ∘ gradientStep f η) x₀ k).1 ≤
      (f u : EReal) + g u + ((2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) : ℝ) : EReal) := by
  have hs : StrongConvexOn univ 0 f := strongConvexOn_zero.2 hc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine EReal.coe_add_le_coe_add_add_coe_of_toReal ?_ (hg.ne_bot u) fun hu ↦ ?_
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
theorem _root_.StrongConvexOn.fistaConstantMomentum_rate (hs : StrongConvexOn univ μ f)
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
  refine EReal.coe_add_le_coe_add_add_coe_of_toReal ?_ (hg.ne_bot u) fun hu ↦ ?_
  · rcases k with _ | k
    · simpa using hx₀
    · rw [fistaConstantMomentum_succ_fst]
      exact hTS _
  have htoReal {x : E} (hx : g x ≠ ⊤) : ((f x : EReal) + g x).toReal = f x + (g x).toReal := by
    rw [EReal.toReal_add (EReal.coe_ne_top (f x)) (EReal.coe_ne_bot _) hx (hg.ne_bot x),
      EReal.toReal_coe]
  rw [htoReal hx₀, htoReal hu]
  exact fistaConstantMomentum_rate_of_descent (F := fun x ↦ f x + (g x).toReal)
    (S := {x | g x ≠ ⊤}) hη hμ hημ
    (fun y x hx ↦ by
      simpa using hs.mul_add_toReal_prox_gradientStep_sub_le hf hg hη hηK (mem_univ y)
        (mem_univ x) hx)
    hTS hx₀ hu k

end TauCeti

end
