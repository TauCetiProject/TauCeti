/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.InnerProductSpace.FejerMonotone
import TauCeti.Analysis.InnerProductSpace.KrasnoselskiiMann
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Normed.Module.WeakSpace.FiniteDimensional
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# Convergence of the iterates of gradient descent on convex functions

Let `f` be a convex `K`-smooth function on a real Hilbert space that has a minimizer. For
`0 < η` with `η * K < 2`, the iterates of gradient descent with step size `η` converge weakly to a
minimizer of `f`, and in finite dimension they converge. The limit depends on the starting point
when the minimizer is not unique. This is convergence of the points themselves; the rate at which
the objective values converge is `TauCeti.gradientDescent_convex_rate`.

For `0 ≤ η` with `η * K ≤ 2` the gradient step is nonexpansive, so the distance of the iterates to
each minimizer is nonincreasing: the iterates are Fejér monotone with respect to the minimizers.
When `0 < η` and `η * K < 2` the gradients along the iterates tend to `0`, and demiclosedness of
nonexpansive maps shows that every weak cluster point is a minimizer. The bound `η * K < 2` is
sharp: for `f x = K / 2 * ‖x‖ ^ 2` with `0 < K` and `η = 2 / K` the gradient step is `x ↦ -x`.

Weak convergence of `x` to `z` is convergence of `toWeakSpace ℝ E ∘ x` to `toWeakSpace ℝ E z` in
Mathlib's weak topology `WeakSpace ℝ E`.

## Main statements

* `ConvexOn.lipschitzWith_gradientStep`: the gradient step of a convex `K`-smooth function is
  nonexpansive for `0 ≤ η` with `η * K ≤ 2`.
* `ConvexOn.antitone_norm_gradientDescent_sub`: the distance of the iterates to a minimizer is
  nonincreasing.
* `TauCeti.tendsto_toWeakSpace_gradientDescent_of_convex`: the iterates converge weakly to a
  minimizer.
* `TauCeti.tendsto_gradientDescent_of_convex`: in finite dimension, the iterates converge to a
  minimizer.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 5.5, p. 92 (weak convergence
  of Fejér monotone sequences).
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.14
  (the distance to a minimizer decreases along gradient descent).
-/

public section

open Filter Set Topology TauCeti
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η : ℝ}

/-- **The gradient step of a convex smooth function is nonexpansive.** For a convex `K`-smooth
function, `0 ≤ η` and `η * K ≤ 2`, the map `gradientStep f η` is `1`-Lipschitz. -/
theorem ConvexOn.lipschitzWith_gradientStep (hc : ConvexOn ℝ univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) :
    LipschitzWith 1 (gradientStep f η) := by
  simpa using (strongConvexOn_zero.2 hc).lipschitzWith_gradientStep hf.differentiable
    (lipschitzWith_of_norm_sub_sq_le_mul_inner_sub (hc.norm_gradient_sub_sq_le_mul_inner hf))
    hη (by simpa using hηK)

/-- **Fejér monotonicity of gradient descent.** For a convex `K`-smooth function with a minimizer
`xstar`, `0 ≤ η` and `η * K ≤ 2`, the distance of the iterates of gradient descent to `xstar` is
nonincreasing. -/
theorem ConvexOn.antitone_norm_gradientDescent_sub (hc : ConvexOn ℝ univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) {xstar : E}
    (hmin : ∀ y, f xstar ≤ f y) (x₀ : E) :
    Antitone fun k ↦ ‖gradientDescent f η x₀ k - xstar‖ := by
  have hz := (hc.gradient_eq_zero_iff_isMinOn (hf.differentiable xstar)).2 (isMinOn_univ_iff.2 hmin)
  have hfix : gradientStep f η xstar = xstar := by rw [gradientStep_def, hz, smul_zero, sub_zero]
  refine antitone_nat_of_succ_le fun k ↦ ?_
  simpa [hfix] using
    (hc.lipschitzWith_gradientStep hf hη hηK).norm_sub_le (gradientDescent f η x₀ k) xstar

namespace TauCeti

/-- **Weak convergence of gradient descent.** For a convex `K`-smooth function on a real Hilbert
space that has a minimizer, `0 < η` and `η * K < 2`, the iterates of gradient descent converge
weakly to a minimizer. -/
theorem tendsto_toWeakSpace_gradientDescent_of_convex (hf : LipschitzSmoothWith ℝ K f)
    (hc : ConvexOn ℝ univ f) (hex : ∃ xstar, ∀ y, f xstar ≤ f y) (hη : 0 < η) (hηK : η * K < 2)
    (x₀ : E) :
    ∃ xstar, (∀ y, f xstar ≤ f y) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (gradientDescent f η x₀ k)) atTop
        (𝓝 (toWeakSpace ℝ E xstar)) := by
  obtain ⟨p, hp⟩ := hex
  -- The displacements `-(η • ∇ f (x k))` of the gradient step tend to zero.
  have hres : Tendsto (fun k ↦ gradientStep f η (gradientDescent f η x₀ k) -
      gradientDescent f η x₀ k) atTop (𝓝 0) := by
    simpa [gradientStep_def] using
      ((tendsto_gradient_gradientDescent hf hp hη hηK x₀).const_smul η).neg
  refine exists_weakTendsto_of_fejer (C := {z | ∀ y, f z ≤ f y}) ⟨p, hp⟩
    (fun c hc' k ↦ hc.antitone_norm_gradientDescent_sub hf hη.le hηK.le hc' x₀ k.le_succ)
    fun φ z hφ hz ↦ ?_
  -- By demiclosedness, a weak cluster point is fixed by the gradient step, so it is stationary.
  have hfix : gradientStep f η z = z :=
    (hc.lipschitzWith_gradientStep hf hη.le hηK.le).lipschitzOnWith
      |>.apply_eq_self_of_tendsto_toWeakSpace (fun k ↦ mem_univ _) (mem_univ z)
        (hres.comp hφ.tendsto_atTop) hz
  exact isMinOn_univ_iff.1 <| (hc.gradient_eq_zero_iff_isMinOn (hf.differentiable z)).1 <|
    (gradientStep_eq_self_iff hη.ne').1 hfix

/-- **Convergence of gradient descent in finite dimension.** For a convex `K`-smooth function on a
finite-dimensional real inner product space that has a minimizer, `0 < η` and `η * K < 2`, the
iterates of gradient descent converge to a minimizer. -/
theorem tendsto_gradientDescent_of_convex [FiniteDimensional ℝ E]
    (hf : LipschitzSmoothWith ℝ K f) (hc : ConvexOn ℝ univ f)
    (hex : ∃ xstar, ∀ y, f xstar ≤ f y) (hη : 0 < η) (hηK : η * K < 2) (x₀ : E) :
    ∃ xstar, (∀ y, f xstar ≤ f y) ∧ Tendsto (gradientDescent f η x₀) atTop (𝓝 xstar) := by
  obtain ⟨z, hz, hlim⟩ := tendsto_toWeakSpace_gradientDescent_of_convex hf hc hex hη hηK x₀
  refine ⟨z, hz, (toWeakSpaceContinuousLinearEquiv ℝ E).toHomeomorph.isInducing.tendsto_nhds_iff.2
    ?_⟩
  simpa [Function.comp_def] using hlim

end TauCeti

end
