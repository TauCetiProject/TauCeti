/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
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
* `IsMetricCompatible.apply_inverse_mvfderiv_eq_mvfderiv_sub`,
  `IsMetricCompatible.apply_inverse_mvfderiv_comm`: the same two statements for a strong metric on a
  Banach manifold, with `grad u` replaced by the sharp `(g y).inverse (du)` of the differential.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {u : M → ℝ} {x : M}

/-! ### Strong metrics on Banach manifolds -/

section Strong

variable [CompleteSpace E]

/-- The sharp of the differential of a function which is `C²` at `x`, for a strong metric of class
`C^k` with `1 ≤ k` on a manifold modelled on a Banach space, is differentiable at `x`. -/
theorem IsStrong.mdifferentiableAt_inverse_mvfderiv (hg : g.IsStrong) (hk : 1 ≤ k)
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    MDiffAt (T% (fun y ↦ (g y).inverse (mvfderiv I u y))) x := by
  have hu' : ContMDiffAt I 𝓘(ℝ) (1 + 1) u x := by rwa [one_add_one_eq_two]
  exact (hg.contMDiffAt_inverse_apply hk
    hu'.contMDiffAt_totalSpaceMk_mvfderiv).mdifferentiableAt one_ne_zero

/-- The Hessian of a function `u` which is `C²` at `x`, for a connection compatible with a strong
metric `g`: with `G = g^♯(du)`, `g(∇_v G, W) = v (W u) - (∇_v W) u` for a vector field `W`
differentiable at `x`. In finite dimensions `G` is `grad u`, and this is
`IsMetricCompatible.apply_gradient_eq_mvfderiv_sub`. -/
theorem IsMetricCompatible.apply_inverse_mvfderiv_eq_mvfderiv_sub (h : g.IsMetricCompatible cov)
    (hg : g.IsStrong) (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {W : Π y : M, TangentSpace I y}
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    g x (cov (fun y ↦ (g y).inverse (mvfderiv I u y)) x v) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I u y (W y)) x v - mvfderiv I u x (cov W x v) := by
  have := h.mvfderiv_eq (hg.mdifferentiableAt_inverse_mvfderiv hk hu) hW v
  simp only [hg.apply_inverse_apply] at this
  rw [this, add_sub_cancel_right]

/-- **Symmetry of the Hessian** of a function which is `C²` at `x`, for a torsion-free connection
compatible with a strong metric `g`: with `G = g^♯(du)`, `g(∇_v G, w) = g(∇_w G, v)`. -/
theorem IsMetricCompatible.apply_inverse_mvfderiv_comm (h : g.IsMetricCompatible cov)
    (ht : cov.IsTorsionFree) (hg : g.IsStrong) (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (v w : TangentSpace I x) :
    g x (cov (fun y ↦ (g y).inverse (mvfderiv I u y)) x v) w =
      g x (cov (fun y ↦ (g y).inverse (mvfderiv I u y)) x w) v := by
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have h1 := h.apply_inverse_mvfderiv_eq_mvfderiv_sub hg hk hu hW (V x)
  have h2 := h.apply_inverse_mvfderiv_eq_mvfderiv_sub hg hk hu hV (W x)
  have h3 := mvfderiv_mlieBracket hu (by simp) hV hW
  rw [← cov.isTorsionFree_iff.1 ht hV hW, map_sub] at h3
  rw [← hVx, ← hWx]
  linarith

end Strong

/-! ### Metric gradients in finite dimensions -/

variable [FiniteDimensional ℝ E]

/-- For a connection compatible with `g` and a function `u` which is `C²` at `x`, the covariant
derivative of `grad u` at `x` is the second derivative of `u`:
`g(∇_v (grad u), W) = v (W u) - (∇_v W) u` for a vector field `W` differentiable at `x`. -/
theorem IsMetricCompatible.apply_gradient_eq_mvfderiv_sub (h : g.IsMetricCompatible cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) {W : Π y : M, TangentSpace I y}
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    g x (cov (g.gradient u) x v) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I u y (W y)) x v - mvfderiv I u x (cov W x v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simpa only [g.inverse_mvfderiv] using
    h.apply_inverse_mvfderiv_eq_mvfderiv_sub g.isStrong hk hu hW v

/-- **Symmetry of the Hessian** of a function which is `C²` at `x`, for the Levi-Civita connection
of a nondegenerate metric: `g(∇_v (grad u), w) = g(∇_w (grad u), v)`. -/
theorem IsLeviCivitaConnection.apply_gradient_comm (h : g.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (v w : TangentSpace I x) :
    g x (cov (g.gradient u) x v) w = g x (cov (g.gradient u) x w) v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simpa only [g.inverse_mvfderiv] using
    h.isMetricCompatible.apply_inverse_mvfderiv_comm h.isTorsionFree g.isStrong hk hu v w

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
