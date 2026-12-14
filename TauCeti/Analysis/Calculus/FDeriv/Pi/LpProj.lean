/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Derivatives of functions of one coordinate of a finite `L^p` product

A function `f` on a factor `E i` of a finite `L^p` product, precomposed with the coordinate
projection `PiLp.proj p E i`, has a derivative of the same operator norm as `f`. The derivative
of `f ∘ PiLp.proj p E i` at `x` is `(fderiv f (x i)).comp (PiLp.proj p E i)`; the projection has
norm at most one, and the inclusion `PiLp.single p i` preserves norms, so neither side bounds
the other strictly. When `f` is not differentiable at `x i`, neither is `f ∘ PiLp.proj p E i` at
`x`, since `f` is its restriction to the affine coordinate slice through `x` obtained by varying
the `i`-th coordinate, and both derivatives are zero. This lifts the derivative energy of a test
function on a factor to the product unchanged.

## Main results

* `PiLp.norm_fderiv_comp_proj`: `‖fderiv 𝕜 (f ∘ PiLp.proj p E i) x‖ = ‖fderiv 𝕜 f (x i)‖`.
-/

public section

open scoped ENNReal

namespace PiLp

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Precomposing a function on a factor `E i` of a finite `L^p` product with the coordinate
projection `PiLp.proj p E i` preserves the norm of its derivative at every point. -/
theorem norm_fderiv_comp_proj (i : ι) (f : E i → F) (x : PiLp p E) :
    ‖fderiv 𝕜 (fun y : PiLp p E ↦ f ((PiLp.proj p E i : PiLp p E →L[𝕜] E i) y)) x‖ =
      ‖fderiv 𝕜 f (x i)‖ := by
  classical
  set q := (PiLp.proj p E i : PiLp p E →L[𝕜] E i)
  by_cases hf : ¬DifferentiableAt 𝕜 f (x i)
  · -- `f` is `f ∘ q` on the coordinate slice `y ↦ toLp (update x i y)`, which contains `x`.
    have hg : ¬DifferentiableAt 𝕜 (fun y ↦ f (q y)) x := by
      intro hg
      have hg' : DifferentiableAt 𝕜 (fun y ↦ f (q y))
          (WithLp.toLp p (Function.update (WithLp.ofLp x) i (x i))) := by
        simpa using hg
      have hu := ((PiLp.hasFDerivAt_toLp (𝕜 := 𝕜) p _).comp (x i)
        (hasFDerivAt_update (𝕜 := 𝕜) (WithLp.ofLp x) (x i))).differentiableAt
      refine hf ((hg'.comp (x i) hu).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_))
      simp [q]
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg,
      norm_zero, norm_zero]
  rw [not_not] at hf
  have hderiv : fderiv 𝕜 (fun y : PiLp p E ↦ f (q y)) x = (fderiv 𝕜 f (x i)).comp q := by
    simpa only [Function.comp_def] using (hf.hasFDerivAt.comp x q.hasFDerivAt).fderiv
  rw [hderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    exact ((fderiv 𝕜 f (x i)).le_opNorm (q y)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hle := ((fderiv 𝕜 f (x i)).comp q).le_opNorm (PiLp.single p i y)
    simpa only [ContinuousLinearMap.comp_apply, q, PiLp.proj_apply,
      PiLp.ofLp_single, Pi.single_eq_same, PiLp.norm_single] using hle

end PiLp
