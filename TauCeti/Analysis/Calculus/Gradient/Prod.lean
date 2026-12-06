/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Gradients of functions of one factor of a Euclidean product

On the Euclidean product `WithLp 2 (E × F)` of two inner product spaces, a function
`y ↦ f y.fst` of the first factor alone has gradient `(∇f(y.fst), 0)`, and a function
`y ↦ g y.snd` of the second factor alone has gradient `(0, ∇g(y.snd))`.

## Main statements

* `HasGradientAt.comp_fst`, `TauCeti.gradient_comp_fst`: the gradient of `y ↦ f y.fst`.
* `HasGradientAt.comp_snd`, `TauCeti.gradient_comp_snd`: the gradient of `y ↦ g y.snd`.
-/

public section

open InnerProductSpace
open scoped Gradient

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A function of the first factor of `WithLp 2 (E × F)` with gradient `f'` at `y.fst` has
gradient `(f', 0)` at `y`. -/
theorem _root_.HasGradientAt.comp_fst {f : E → 𝕜} {f' : E} {y : WithLp 2 (E × F)}
    (hf : HasGradientAt f f' y.fst) :
    HasGradientAt (fun y : WithLp 2 (E × F) ↦ f y.fst) (WithLp.toLp 2 (f', 0)) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.comp y (WithLp.fstL 2 𝕜 E F).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [WithLp.prod_inner_apply]

/-- A function of the second factor of `WithLp 2 (E × F)` with gradient `g'` at `y.snd` has
gradient `(0, g')` at `y`. -/
theorem _root_.HasGradientAt.comp_snd {g : F → 𝕜} {g' : F} {y : WithLp 2 (E × F)}
    (hg : HasGradientAt g g' y.snd) :
    HasGradientAt (fun y : WithLp 2 (E × F) ↦ g y.snd) (WithLp.toLp 2 (0, g')) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp y (WithLp.sndL 2 𝕜 E F).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [WithLp.prod_inner_apply]

/-- The gradient of a function of the first factor of `WithLp 2 (E × F)` is
`(∇f(y.fst), 0)`. -/
theorem gradient_comp_fst (f : E → 𝕜) (y : WithLp 2 (E × F)) :
    ∇ (fun y : WithLp 2 (E × F) ↦ f y.fst) y = WithLp.toLp 2 (∇ f y.fst, 0) := by
  by_cases hf : DifferentiableAt 𝕜 f y.fst
  · exact hf.hasGradientAt.comp_fst.gradient
  · -- `f` is the composite of `y ↦ f y.fst` with `x ↦ (x, y.snd)`.
    have hfy : ¬DifferentiableAt 𝕜 (fun y : WithLp 2 (E × F) ↦ f y.fst) y := fun h ↦ hf <| by
      have hin : DifferentiableAt 𝕜 (fun x : E ↦ WithLp.toLp 2 (x, y.snd)) y.fst := by
        simpa [Function.comp_def] using
          (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.differentiableAt.comp
            y.fst (differentiableAt_id.prodMk (differentiableAt_const y.snd))
      exact DifferentiableAt.comp (g := fun y : WithLp 2 (E × F) ↦ f y.fst) _ h hin
    rw [gradient_eq_zero_of_not_differentiableAt hfy, gradient_eq_zero_of_not_differentiableAt hf,
      Prod.mk_zero_zero, WithLp.toLp_zero]

/-- The gradient of a function of the second factor of `WithLp 2 (E × F)` is
`(0, ∇g(y.snd))`. -/
theorem gradient_comp_snd (g : F → 𝕜) (y : WithLp 2 (E × F)) :
    ∇ (fun y : WithLp 2 (E × F) ↦ g y.snd) y = WithLp.toLp 2 (0, ∇ g y.snd) := by
  by_cases hg : DifferentiableAt 𝕜 g y.snd
  · exact hg.hasGradientAt.comp_snd.gradient
  · -- `g` is the composite of `y ↦ g y.snd` with `x ↦ (y.fst, x)`.
    have hgy : ¬DifferentiableAt 𝕜 (fun y : WithLp 2 (E × F) ↦ g y.snd) y := fun h ↦ hg <| by
      have hin : DifferentiableAt 𝕜 (fun x : F ↦ WithLp.toLp 2 (y.fst, x)) y.snd := by
        simpa [Function.comp_def] using
          (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.differentiableAt.comp
            y.snd ((differentiableAt_const y.fst).prodMk differentiableAt_id)
      exact DifferentiableAt.comp (g := fun y : WithLp 2 (E × F) ↦ g y.snd) _ h hin
    rw [gradient_eq_zero_of_not_differentiableAt hgy, gradient_eq_zero_of_not_differentiableAt hg,
      Prod.mk_zero_zero, WithLp.toLp_zero]

end TauCeti
