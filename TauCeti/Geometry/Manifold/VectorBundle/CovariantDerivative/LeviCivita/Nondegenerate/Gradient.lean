/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The covariant derivative of a metric gradient

Let `g` be a nondegenerate metric of class `C^k`, `1 ≤ k`, and of any signature, with Levi-Civita
connection `∇`. For a function `u` which is `C²` at `x`, the bilinear form
`(v, w) ↦ g(∇_v (grad u), w)` on `T_x M`, the Hessian of `u`, is symmetric. Hence

`∇_{grad u} (grad u) = ½ grad (g(grad u, grad u))`,

where `g(grad u, grad u) = g⁻¹(du, du)`. In particular the gradient of a `C²` function with
`g⁻¹(du, du)` locally constant is a geodesic vector field.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.apply_gradient_eq_mvfderiv_sub`: the Hessian as a second derivative.
* `IsLeviCivitaConnection.apply_gradient_comm`: symmetry of the Hessian.
* `IsLeviCivitaConnection.cov_gradient_gradient`: the gradient differentiated along itself.
* `IsLeviCivitaConnection.cov_gradient_gradient_eq_zero`: the case of constant `g⁻¹(du, du)`.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3: gradients and Hessians.
-/

public section

open Bundle Filter VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {u : M → ℝ} {x : M}

/-- For a connection compatible with `g` and a function `u` which is `C²` at `x`, the covariant
derivative of `grad u` at `x` is the second derivative of `u`:
`g(∇_v (grad u), W) = v (W u) - (∇_v W) u` for a vector field `W` differentiable at `x`. -/
theorem IsMetricCompatible.apply_gradient_eq_mvfderiv_sub (h : g.IsMetricCompatible cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {W : Π y : M, TangentSpace I y}
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    g x (cov (g.gradient u) x v) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I u y (W y)) x v - mvfderiv I u x (cov W x v) := by
  have := h.mvfderiv_eq (g.mdifferentiableAt_gradient hk hu) hW v
  simp only [apply_gradient_left] at this
  rw [this, add_sub_cancel_right]

/-- **Symmetry of the Hessian** of a function which is `C²` at `x`, for the Levi-Civita connection
of a nondegenerate metric: `g(∇_v (grad u), w) = g(∇_w (grad u), v)`. -/
theorem IsLeviCivitaConnection.apply_gradient_comm (h : g.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (v w : TangentSpace I x) :
    g x (cov (g.gradient u) x v) w = g x (cov (g.gradient u) x w) v := by
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have h1 := h.isMetricCompatible.apply_gradient_eq_mvfderiv_sub hk hu hW (V x)
  have h2 := h.isMetricCompatible.apply_gradient_eq_mvfderiv_sub hk hu hV (W x)
  have h3 := mvfderiv_mlieBracket hu (by simp) hV hW
  have h4 := congrArg (mvfderiv I u x) (cov.torsion_apply hV hW)
  rw [h.torsion] at h4
  simp only [Pi.zero_apply, zero_apply, map_zero, map_sub] at h4
  rw [← hVx, ← hWx]
  linarith

/-- **The gradient differentiated along itself** is half the gradient of its square, for a function
`u` which is `C²` at the point: `∇_{grad u} (grad u) = ½ grad (g(grad u, grad u))`. -/
theorem IsLeviCivitaConnection.cov_gradient_gradient (h : g.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    cov (g.gradient u) x (g.gradient u x) =
      (1 / 2 : ℝ) • g.gradient (fun y ↦ g y (g.gradient u y) (g.gradient u y)) x := by
  rw [← gradient_const_smul, eq_gradient_iff]
  intro w
  have hG := g.mdifferentiableAt_gradient hk hu
  have hw := h.isMetricCompatible.mvfderiv_eq hG hG w
  rw [g.apply_comm x (g.gradient u x)] at hw
  rw [mvfderiv_const_smul, smul_apply, hw, h.apply_gradient_comm hk hu, smul_eq_mul]
  ring

/-- If `u` is `C²` at `x` and `g⁻¹(du, du) = g(grad u, grad u)` is constant near `x`, then
`∇_{grad u} (grad u) = 0` at `x`. -/
theorem IsLeviCivitaConnection.cov_gradient_gradient_eq_zero (h : g.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, g y (g.gradient u y) (g.gradient u y) = c) :
    cov (g.gradient u) x (g.gradient u x) = 0 := by
  rw [h.cov_gradient_gradient hk hu, g.gradient_eq_of_eventuallyEq hc, gradient_const, smul_zero]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
