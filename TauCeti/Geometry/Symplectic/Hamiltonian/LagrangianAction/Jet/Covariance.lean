/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Jet.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance

/-!
# Pullback of the Euler covector under a configuration map

For a `C²` configuration map `f` between real normed spaces, the Euler covector of
the image jet pulls back to the Euler expression of the pulled-back Lagrangian.
The source curve must be differentiable near the evaluation time, the image velocity
differentiable there and the image momentum jointly differentiable at the lifted point.
The image Lagrangian must be differentiable at the image position and velocity in
each nearby time slice. No inverse of `f` is needed.
`TauCeti.hasDerivAt_momentum_of_comp` accounts for the second derivatives of `f`
in the differentiated momentum.
-/

public section

open Filter Function
open scoped ContDiff Topology

namespace TauCeti.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

/-- Pulling the Euler covector of `B` back by `Df(x t)` gives the Euler expression
`∂_q A - d/dt ∂_v A` along `x` at `t`. In each nearby time slice, `A` agrees with the
tangent pullback of `B` on a neighborhood of the full position–velocity pair
`(x s, deriv x s)`, and `B s` is differentiable at `(y s, deriv y s)`. The jet matches
the derivatives of the image curve `y` through order two. The velocity of `y` is
differentiable at `t` and the momentum of `B` is jointly differentiable at
`(t, y t, deriv y t)`. -/
theorem eulerCovector_comp_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : JetAt ℝ F 2 t} (A : ℝ → E × E → ℝ) (B : ℝ → F × F → ℝ)
    (x : ℝ → E) (y : ℝ → F) (f : E → F)
    (hx : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ (deriv y) t)
    (hf : ContDiffAt ℝ 2 f (x t)) (he : y =ᶠ[𝓝 t] f ∘ x)
    (hrel : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (x s, deriv x s)]
      fun w ↦ B s (f w.1, fderiv ℝ f w.1 w.2))
    (hp : DifferentiableAt ℝ (fun z : ℝ × F × F ↦ fderiv ℝ (fun u ↦ B z.1 (z.2.1, u)) z.2.2)
      (t, y t, deriv y t))
    (hB : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (B s) (y s, deriv y s))
    (hj : ∀ i : Fin 3, j.coordinates i = iteratedFDeriv ℝ i.val y t) :
    (j.eulerCovector B).comp (fderiv ℝ f (x t)) =
      fderiv ℝ (fun z ↦ A t (z, deriv x t)) (x t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ A r (x r, u)) (deriv x r)) t := by
  have hdy : DifferentiableAt ℝ y t :=
    ((hf.differentiableAt two_ne_zero).comp t hx.self_of_nhds).congr_of_eventuallyEq he
  have hd := he.deriv.trans ((hf.of_le one_le_two).eventually_deriv_comp_eq_fderiv hx)
  have hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (B s)
      (f (x s), fderiv ℝ f (x s) (deriv x s)) := by
    filter_upwards [he, hd, hB] with s hs hds hBs
    rw [Function.comp_apply] at hs
    rw [← hds, ← hs]
    exact hBs
  have hm := j.hasDerivAt_momentum_of_coordinates hdy hy hp hj
  have hvel : (fun s ↦ fderiv ℝ (fun u ↦ B s (f (x s), u)) (fderiv ℝ f (x s) (deriv x s)))
      =ᶠ[𝓝 t] fun s ↦ fderiv ℝ (fun u ↦ B s (y s, u)) (deriv y s) := by
    filter_upwards [he, hd] with s hs hds
    rw [hs, hds, Function.comp_apply]
  have ht := (hasDerivAt_momentum_of_comp (v := deriv x) (L := A) (L' := B)
    hx.self_of_nhds.hasDerivAt hf hrel hdiff (hm.congr_of_eventuallyEq hvel)).deriv
  -- Subtract the image force from the momentum derivative to isolate the Euler covector.
  have ht₀ : y t = f (x t) := he.eq_of_nhds
  rw [← hd.eq_of_nhds, ← ht₀] at ht
  rw [ht]
  simp only [ContinuousLinearMap.sub_comp]
  abel

end TauCeti.JetAt
