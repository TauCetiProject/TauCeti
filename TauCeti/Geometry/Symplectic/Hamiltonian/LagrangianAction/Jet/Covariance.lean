/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Jet.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Pullback of the Euler covector under a configuration map

For a `C²` map `f` between real normed spaces the Euler covector of the image curve
pulls back to the Euler expression of the pulled-back Lagrangian. The relation between
the Lagrangians need only hold locally along the lifted curve. No inverse of `f` is
needed. The momentum transformation law `TauCeti.hasDerivAt_momentum_of_comp` accounts
for the second derivatives of `f` in the differentiated momentum.
-/

public section

open Filter Function
open scoped ContDiff Topology

namespace TauCeti.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

/-- Pull back the second-jet Euler covector of `B` along `f`. When `A` agrees with the
tangent pullback of `B` near the velocity of `x` at each nearby time, the result is
the Euler expression of `A` along `x`. Only the image curve `y` needs a smooth jet. -/
theorem eulerCovector_comp_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → E × E → ℝ) (B : ℝ → F × F → ℝ) (x : ℝ → E) (y : ℝ → F) (f : E → F)
    (hx : ContDiffAt ℝ 1 x t) (hy : ContDiffAt ℝ ∞ y t)
    (hf : ContDiffAt ℝ 2 f (x t)) (he : y =ᶠ[𝓝 t] f ∘ x)
    (hrel : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (x s, deriv x s)]
      fun w ↦ B s (f w.1, fderiv ℝ f w.1 w.2))
    (hB : ContDiffAt ℝ 2 (uncurry B) (t, y t, deriv y t)) :
    ((JetAt.mk (r := 2) y hy).eulerCovector B).comp (fderiv ℝ f (x t)) =
      fderiv ℝ (fun z ↦ A t (z, deriv x t)) (x t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ A r (x r, u)) (deriv x r)) t := by
  have hy₂ : ContDiffAt ℝ 2 y t := hy.of_le (by simp)
  have hc : ContinuousAt (fun s ↦ (s, y s, deriv y s)) t :=
    continuousAt_id.prodMk (hy.continuousAt.prodMk (hy.continuousAt_deriv (by simp)))
  have hx' := hx.eventually_differentiableAt le_rfl
  have hf' := hx.continuousAt.eventually (hf.eventually_differentiableAt one_le_two)
  have hd : deriv y =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (x s) (deriv x s) := by
    filter_upwards [he.deriv, hx', hf'] with s hs hxs hfs
    exact hs.trans (hfs.hasFDerivAt.comp_hasDerivAt s hxs.hasDerivAt).deriv
  have hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (B s)
      (f (x s), fderiv ℝ f (x s) (deriv x s)) := by
    filter_upwards [he, hd, hc.eventually (hB.eventually_differentiableAt one_le_two)]
      with s hs hds hBs
    rw [Function.comp_apply] at hs
    rw [← hds, ← hs]
    exact hBs.comp (f := fun w : F × F ↦ (s, w)) _ (by fun_prop)
  set P := deriv (fun r ↦ fderiv ℝ (fun u ↦ B r (y r, u)) (deriv y r)) t with hP
  have hm : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ B s (f (x s), u)) (fderiv ℝ f (x s) (deriv x s))) P t := by
    refine ((contDiffAt_momentum hy₂ hB).differentiableAt one_ne_zero).hasDerivAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [he, hd] with s hs hds
    rw [Function.comp_apply] at hs
    rw [hs, hds]
  have ht := (hasDerivAt_momentum_of_comp (v := deriv x) (L := A) (L' := B)
    hx'.self_of_nhds.hasDerivAt hf hrel hdiff hm).deriv
  have ht₀ : y t = f (x t) := he.eq_of_nhds
  have ht₁ : deriv y t = fderiv ℝ f (x t) (deriv x t) := hd.eq_of_nhds
  rw [JetAt.eulerCovector_mk hB hy, ← hP]
  -- The Hessian terms from the force and the differentiated momentum cancel.
  rw [ht, ht₀, ht₁]
  rw [sub_add_cancel_left, ← neg_sub P, ContinuousLinearMap.neg_comp]

end TauCeti.JetAt
