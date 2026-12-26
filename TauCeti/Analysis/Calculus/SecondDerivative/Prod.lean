/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The chain rule for a function of two scalar variables along a curve

For a function `f` of two variables in the base field `𝕜`, its first derivative at `(a, b)` in the
coordinate directions `(1, 0)` and `(0, 1)` is the derivative of the slice `u ↦ f (u, b)`,
respectively `v ↦ f (a, v)`, and likewise for the diagonal entries of its second derivative when
`f` is `C²`. Along a curve `σ ↦ (x σ, y σ)` this gives the chain rules

`(f (x, y))′ = x′ ∂₁f + y′ ∂₂f`,
`(f (x, y))′′ = x′ ^ 2 ∂₁₁f + x′ y′ (∂₁₂f + ∂₂₁f) + y′ ^ 2 ∂₂₂f + x′′ ∂₁f + y′′ ∂₂f`,

with `∂₁f`, `∂₂f`, `∂₁₁f`, `∂₂₂f` the derivatives of the two slices through `(x, y)` and `∂₁₂f`,
`∂₂₁f` the mixed entries `D²f (1, 0) (0, 1)`, `D²f (0, 1) (1, 0)` of the second derivative. No
symmetry of the second derivative is used, so the field `𝕜` is arbitrary.

## Main results

* `ContDiffAt.differentiableAt_deriv`: the derivative of a `C²` function of one variable is
  differentiable.
* `TauCeti.fderiv_apply_one_zero`, `TauCeti.fderiv_apply_zero_one`: the coordinate first
  derivatives are the derivatives of the slices.
* `TauCeti.fderiv_fderiv_apply_one_zero_one_zero`, `TauCeti.fderiv_fderiv_apply_zero_one_zero_one`:
  the diagonal second derivatives are the second derivatives of the slices.
* `DifferentiableAt.deriv_comp_prodMk`: the first-order chain rule along `σ ↦ (x σ, y σ)`.
* `ContDiffAt.deriv_deriv_comp_prodMk`: the second-order chain rule along `σ ↦ (x σ, y σ)`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : 𝕜 × 𝕜 → G} {x y : 𝕜 → 𝕜} {a b t : 𝕜}

/-- The derivative of a function of one variable that is `Cⁿ` at `t`, `n ≥ 2`, is differentiable
at `t`. -/
theorem _root_.ContDiffAt.differentiableAt_deriv {n : WithTop ℕ∞} {g : 𝕜 → G}
    (hg : ContDiffAt 𝕜 n g t) (hn : 2 ≤ n) : DifferentiableAt 𝕜 (deriv g) t := by
  have h := ((hg.fderiv_right (m := 1) hn).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : 𝕜))
  simpa only [fderiv_apply_one_eq_deriv] using h

/-- The derivative of `f` at `(a, b)` in the direction `(1, 0)` is the derivative of the slice
`u ↦ f (u, b)` at `a`. -/
theorem fderiv_apply_one_zero (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 f (a, b) (1, 0) = deriv (fun u ↦ f (u, b)) a :=
  (hf.hasFDerivAt.comp_hasDerivAt a
    (HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a b))).deriv.symm

/-- The derivative of `f` at `(a, b)` in the direction `(0, 1)` is the derivative of the slice
`v ↦ f (a, v)` at `b`. -/
theorem fderiv_apply_zero_one (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 f (a, b) (0, 1) = deriv (fun v ↦ f (a, v)) b :=
  (hf.hasFDerivAt.comp_hasDerivAt b
    (HasDerivAt.prodMk (hasDerivAt_const b a) (hasDerivAt_id b))).deriv.symm

/-- The second derivative of a `C²` map `f` at `(a, b)` on `((1, 0), (1, 0))` is the second
derivative of the slice `u ↦ f (u, b)` at `a`. -/
theorem fderiv_fderiv_apply_one_zero_one_zero (hf : ContDiffAt 𝕜 2 f (a, b)) :
    fderiv 𝕜 (fderiv 𝕜 f) (a, b) (1, 0) (1, 0) = deriv (deriv fun u ↦ f (u, b)) a := by
  have h := iteratedDeriv_two_comp (γ := fun u : 𝕜 ↦ (u, b)) (t := a) hf (by fun_prop)
  have hd : deriv (fun u : 𝕜 ↦ (u, b)) = fun _ ↦ (1, 0) :=
    funext fun u ↦ (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u b)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd,
    deriv_const', map_zero, add_zero] at h
  exact h.symm

/-- The second derivative of a `C²` map `f` at `(a, b)` on `((0, 1), (0, 1))` is the second
derivative of the slice `v ↦ f (a, v)` at `b`. -/
theorem fderiv_fderiv_apply_zero_one_zero_one (hf : ContDiffAt 𝕜 2 f (a, b)) :
    fderiv 𝕜 (fderiv 𝕜 f) (a, b) (0, 1) (0, 1) = deriv (deriv fun v ↦ f (a, v)) b := by
  rw [← fderiv_fderiv_slice_right_apply hf, fderiv_fderiv_apply_one_one]

/-- **The chain rule along a curve in `𝕜 × 𝕜`.** The derivative of `σ ↦ f (x σ, y σ)` is
`x′ ∂₁f + y′ ∂₂f`, with the partial derivatives those of the slices through `(x t, y t)`. -/
theorem _root_.DifferentiableAt.deriv_comp_prodMk (hf : DifferentiableAt 𝕜 f (x t, y t))
    (hx : DifferentiableAt 𝕜 x t) (hy : DifferentiableAt 𝕜 y t) :
    deriv (fun σ ↦ f (x σ, y σ)) t =
      deriv x t • deriv (fun u ↦ f (u, y t)) (x t) +
        deriv y t • deriv (fun v ↦ f (x t, v)) (y t) := by
  have hv : ((deriv x t, deriv y t) : 𝕜 × 𝕜) = deriv x t • (1, 0) + deriv y t • (0, 1) := by
    ext <;> simp
  have h : HasDerivAt (fun σ ↦ f (x σ, y σ)) (fderiv 𝕜 f (x t, y t) (deriv x t, deriv y t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hx.hasDerivAt hy.hasDerivAt)
  rw [h.deriv, hv, map_add, map_smul, map_smul, fderiv_apply_one_zero hf, fderiv_apply_zero_one hf]

/-- **The second-order chain rule along a curve in `𝕜 × 𝕜`.** For `f` that is `C²` at
`(x t, y t)` and `x`, `y` that are `C²` at `t`, the second derivative of `σ ↦ f (x σ, y σ)` is
`x′ ^ 2 ∂₁₁f + x′ y′ (∂₁₂f + ∂₂₁f) + y′ ^ 2 ∂₂₂f + x′′ ∂₁f + y′′ ∂₂f`, with the partial
derivatives `∂₁f`, `∂₂f`, `∂₁₁f`, `∂₂₂f` those of the slices through `(x t, y t)` and `∂₁₂f`,
`∂₂₁f` the mixed entries `D²f (1, 0) (0, 1)`, `D²f (0, 1) (1, 0)` of the second derivative. (Over
`ℝ` or `ℂ` the two mixed entries agree, by `ContDiffAt.isSymmSndFDerivAt`.) -/
theorem _root_.ContDiffAt.deriv_deriv_comp_prodMk (hf : ContDiffAt 𝕜 2 f (x t, y t))
    (hx : ContDiffAt 𝕜 2 x t) (hy : ContDiffAt 𝕜 2 y t) :
    deriv (deriv fun σ ↦ f (x σ, y σ)) t =
      deriv x t ^ 2 • deriv (deriv fun u ↦ f (u, y t)) (x t) +
        (deriv x t * deriv y t) • (fderiv 𝕜 (fderiv 𝕜 f) (x t, y t) (1, 0) (0, 1) +
          fderiv 𝕜 (fderiv 𝕜 f) (x t, y t) (0, 1) (1, 0)) +
        deriv y t ^ 2 • deriv (deriv fun v ↦ f (x t, v)) (y t) +
        deriv (deriv x) t • deriv (fun u ↦ f (u, y t)) (x t) +
        deriv (deriv y) t • deriv (fun v ↦ f (x t, v)) (y t) := by
  have h := iteratedDeriv_two_comp (γ := fun σ ↦ (x σ, y σ)) hf (hx.prodMk hy)
  -- the velocity of the curve near `t`, and its derivative at `t`
  have hd : deriv (fun σ ↦ (x σ, y σ)) =ᶠ[𝓝 t] fun σ ↦ (deriv x σ, deriv y σ) := by
    filter_upwards [(hx.eventually (by simp)).and (hy.eventually (by simp))] with σ hσ
    exact (HasDerivAt.prodMk (hσ.1.differentiableAt two_ne_zero).hasDerivAt
      (hσ.2.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hdd : deriv (deriv fun σ ↦ (x σ, y σ)) t = (deriv (deriv x) t, deriv (deriv y) t) := by
    rw [hd.deriv_eq]
    exact (HasDerivAt.prodMk (hx.differentiableAt_deriv le_rfl).hasDerivAt
      (hy.differentiableAt_deriv le_rfl).hasDerivAt).deriv
  have hv (p q : 𝕜) : ((p, q) : 𝕜 × 𝕜) = p • (1, 0) + q • (0, 1) := by ext <;> simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hdd,
    show deriv (fun σ ↦ (x σ, y σ)) t = (deriv x t, deriv y t) from hd.self_of_nhds,
    hv (deriv x t), hv (deriv (deriv x) t)] at h
  simp only [Function.comp_def, map_add, map_smul, add_apply, smul_apply,
    fderiv_fderiv_apply_one_zero_one_zero hf, fderiv_fderiv_apply_zero_one_zero_one hf,
    fderiv_apply_one_zero (hf.differentiableAt two_ne_zero),
    fderiv_apply_zero_one (hf.differentiableAt two_ne_zero)] at h
  rw [h]
  module

end TauCeti
