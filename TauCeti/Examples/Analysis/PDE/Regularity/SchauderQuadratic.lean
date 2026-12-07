/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import TauCeti.Analysis.InnerProductSpace.Laplacian.Projection
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Laplacian

/-!
# The scaled Schauder estimate on the quadratic `x₁²`

The interior Schauder estimate in scaled form (in the `TauCeti.PDE` namespace,
`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`)
bounds the `α`-Hölder constant of `D²u` on `closedBall x₀ r` by `C (r^{-2-α} M_u + K)`, where
`M_u` bounds `|u|` on `B(x₀, 2 r)` and `K` is the `α`-Hölder constant of `L u` there. This file
runs it on the simplest solution with a nonzero Hessian, `u(x) = ⟪e, x⟫²` for `‖e‖ ≤ 1`, with the
identity as principal coefficient and no lower-order terms, on the balls `B(0, 2 r)`. With
`e = e₁` this is `u = x₁²`.

In the namespace `TauCeti.Examples.SchauderQuadratic`:

* `sum_one_smul_fderiv_fderiv_add_fderiv_zero_add_zero_mul_inner_sq`: the operator with `a = 1`,
  `b = 0`, `c = 0` sends `u` to the constant `L u = Δu = 2 ‖e‖²` (`TauCeti.laplacian_inner_sq`),
  so `K = 0`.
* `abs_inner_sq_le_of_mem_ball`: `|u| ≤ 4 r²` on `B(0, 2 r)`, since `|⟪e, x⟫| < 2 r` there; this
  is `M_u = 4 r²`.
* `exists_holderOnWith_iteratedFDeriv_two_inner_sq_closedBall`: with these data the estimate bounds
  the Hölder constant of `D²u` on `closedBall 0 r` by `C r^{-2-α} 4 r² = 4 C r^{-α}`, with `C`
  depending only on the dimension and `α`.
* `holderWith_zero_iteratedFDeriv_two_inner_sq`: the exact value. The Hessian of `u` is the same at
  every point (`TauCeti.iteratedFDeriv_two_inner_sq_eq`), so it is `α`-Hölder with constant `0`,
  and the bound above is consistent.

In the sign convention `-aⁱʲ∂ᵢ∂ⱼu = f` the datum is `f = -2` for `e = e₁`, so `sup |f| = 2` and
`[f]_α = 0`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.2 (the interior Schauder estimate).
-/

public section

open InnerProductSpace Laplacian Metric Set TauCeti.PDE
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Examples.SchauderQuadratic

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For `‖e‖ ≤ 1`, the quadratic `⟪e, x⟫²` is at most `4 r²` in absolute value on the ball
`B(0, 2 r)`: this is the bound `M_u = 4 r²` of the scaled Schauder estimate. -/
theorem abs_inner_sq_le_of_mem_ball {e x : F} {r : ℝ} (he : ‖e‖ ≤ 1)
    (hx : x ∈ ball (0 : F) (2 * r)) : |⟪e, x⟫ ^ 2| ≤ 4 * r ^ 2 := by
  rw [abs_pow, show 4 * r ^ 2 = (2 * r) ^ 2 by ring]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc |⟪e, x⟫| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
    _ ≤ 1 * ‖x‖ := by gcongr
    _ ≤ 2 * r := by rw [one_mul]; exact (mem_ball_zero_iff.1 hx).le

/-- The Hessian of `⟪e, ·⟫²` is the same at every point, so it is `α`-Hölder with constant `0`:
the exact `α`-Hölder seminorm of `D²u` is `0`. -/
theorem holderWith_zero_iteratedFDeriv_two_inner_sq (e : F) (α : ℝ≥0) :
    HolderWith 0 α (iteratedFDeriv ℝ 2 fun x : F ↦ ⟪e, x⟫ ^ 2) := by
  have h : (iteratedFDeriv ℝ 2 fun x : F ↦ ⟪e, x⟫ ^ 2) =
      fun _ ↦ iteratedFDeriv ℝ 2 (fun x : F ↦ ⟪e, x⟫ ^ 2) 0 :=
    funext fun x ↦ iteratedFDeriv_two_inner_sq_eq e x 0
  rw [h]
  exact HolderWith.const

end InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The operator `L u = aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u` with `a = 1`, `b = 0` and `c = 0`, in the form
used by the scaled Schauder estimate, sends `u(x) = ⟪e, x⟫²` to the constant `Δu = 2 ‖e‖²`. -/
theorem sum_one_smul_fderiv_fderiv_add_fderiv_zero_add_zero_mul_inner_sq (e : E) :
    (fun x : E ↦ ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j •
      fderiv ℝ (fderiv ℝ fun y : E ↦ ⟪e, y⟫ ^ 2) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (fun y : E ↦ ⟪e, y⟫ ^ 2) x 0 + 0 * ⟪e, x⟫ ^ 2) =
      fun _ ↦ 2 * ‖e‖ ^ 2 := by
  have h := sum_one_smul_fderiv_fderiv_eq_laplacian (n := n) fun y : E ↦ ⟪e, y⟫ ^ 2
  funext x
  rw [map_zero, zero_mul, add_zero, add_zero, congrFun h x, laplacian_inner_sq]

/-- **The scaled Schauder estimate on `x₁²`.** Let `0 < α < 1`. There is a constant `C ≥ 0`,
depending only on `n` and `α`, such that for every `e` with `‖e‖ ≤ 1` and every `r > 0` the
`α`-Hölder constant of the Hessian of `u(x) = ⟪e, x⟫²` on `closedBall 0 r` is at most
`C r^{-2-α} 4 r²`. The constant `C` is the one of the scaled interior Schauder estimate, which the
proof applies on `B(0, 2 r)` with principal coefficient the identity, no lower-order terms,
`M_u = 4 r²` (`abs_inner_sq_le_of_mem_ball`) and `K = 0`
(`sum_one_smul_fderiv_fderiv_add_fderiv_zero_add_zero_mul_inner_sq`). The exact Hölder constant
is `0` (`holderWith_zero_iteratedFDeriv_two_inner_sq`). -/
theorem exists_holderOnWith_iteratedFDeriv_two_inner_sq_closedBall {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e : E} {r : ℝ}, ‖e‖ ≤ 1 → 0 < r →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * (4 * r ^ 2))).toNNReal α
        (iteratedFDeriv ℝ 2 fun x : E ↦ ⟪e, x⟫ ^ 2) (closedBall 0 r) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 1 1 0
  refine ⟨C, hC, fun {e r} he hr ↦ ?_⟩
  have hMu : ∀ x ∈ ball (0 : E) (2 * r), |⟪e, x⟫ ^ 2| ≤ ((4 * r ^ 2).toNNReal : ℝ) :=
    fun x hx ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact abs_inner_sq_le_of_mem_ball he hx
  have h := hest (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (x₀ := 0) (Ka := 0)
    (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0) (K := 0) hr (uniformlyEllipticOn_const_one_one _)
    (fun _ _ ↦ HolderWith.const.holderOnWith _) (by simp) (HolderWith.const.holderOnWith _)
    (by simp) (by simp) (by simp) (HolderWith.const.holderOnWith _) (by simp) (by simp)
    (by simp) (contDiff_inner_sq e).contDiffOn hMu
    (by
      rw [sum_one_smul_fderiv_fderiv_add_fderiv_zero_add_zero_mul_inner_sq]
      exact HolderWith.const.holderOnWith _)
  rwa [NNReal.coe_zero, add_zero, Real.coe_toNNReal _ (by positivity)] at h

end TauCeti.Examples.SchauderQuadratic
