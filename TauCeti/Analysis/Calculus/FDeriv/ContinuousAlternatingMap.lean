/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Derivatives of continuous alternating maps

## Applied to vectors, one of which vanishes

Let `f : E → F [⋀^ι]→L[𝕜] G` and `g : ι → E → F` be differentiable at `x`. Mathlib's
`fderiv_continuousAlternatingMap_apply_apply` expands the derivative of
`z ↦ f z (g · z)` at `x` by the Leibniz rule into one term differentiating `f` and one term for
each `g i`. If `g i₀ x = 0`, every term which still evaluates an alternating map on the vector
`g i₀ x` vanishes, and only the term differentiating `g i₀` survives
(`TauCeti.fderiv_continuousAlternatingMap_apply_apply_of_eq_zero`).

This is how, for a two-form `σ` and vector fields `X`, `Y` with `X x = 0`, the derivative of
`σ(X, Y)` at `x` is `σ_x(DX, Y)`: it computes the Hessian of a function at a critical point through
its Hamiltonian vector field.

## Pulled back along a varying map

For a family `y ↦ (f y).compContinuousLinearMap (g y)` pulled back along a varying map, the norm
of its derivative is bounded by those of `f`, `g` and their derivatives
(`TauCeti.norm_fderiv_continuousAlternatingMapCompContinuousLinearMap_le`), using the bound
`ContinuousAlternatingMap.norm_fderivCompContinuousLinearMap_le` on the derivative of
`g ↦ f.compContinuousLinearMap g`.
-/

public section

open Function

namespace TauCeti

variable {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [Finite ι] [DecidableEq ι]

/-- **Leibniz rule at a zero of one of the vectors.** If `g i₀` vanishes at `x`, the derivative at
`x` of `z ↦ f z (g · z)` only differentiates `g i₀`. -/
theorem fderiv_continuousAlternatingMap_apply_apply_of_eq_zero {f : E → F [⋀^ι]→L[𝕜] G}
    {g : ι → E → F} {x : E} {i₀ : ι} (hf : DifferentiableAt 𝕜 f x)
    (hg : ∀ i, DifferentiableAt 𝕜 (g i) x) (h₀ : g i₀ x = 0) (w : E) :
    fderiv 𝕜 (fun z ↦ f z (g · z)) x w = f x (update (g · x) i₀ (fderiv 𝕜 (g i₀) x w)) := by
  have := Fintype.ofFinite ι
  rw [fderiv_continuousAlternatingMap_apply_apply hf hg, (fderiv 𝕜 f x w).map_coord_zero i₀ h₀,
    zero_add, Finset.sum_eq_single i₀ (fun i _ hi ↦ (f x).map_coord_zero i₀ (by simp [hi.symm, h₀]))
    (by simp)]

end TauCeti

namespace ContinuousAlternatingMap

variable {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [Fintype ι] [DecidableEq ι]

/-- **The derivative of pulling back along a linear map.** The derivative
`f.fderivCompContinuousLinearMap g` of `g ↦ f.compContinuousLinearMap g` at `g` has norm at most
`k ‖g‖ ^ (k - 1) ‖f‖`, where `k` is the number of arguments. -/
theorem norm_fderivCompContinuousLinearMap_le (f : F [⋀^ι]→L[𝕜] G) (g : E →L[𝕜] F) :
    ‖f.fderivCompContinuousLinearMap g‖ ≤
      Fintype.card ι * ‖g‖ ^ (Fintype.card ι - 1) * ‖f‖ := by
  -- The bound built into Mathlib's `fderivCompContinuousLinearMapCLM`. Cache the instances of its
  -- codomain, which are not found under its operator norm.
  let : NormedAddCommGroup ((E →L[𝕜] F) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  let : NormedSpace 𝕜 ((E →L[𝕜] F) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  rw [← fderivCompContinuousLinearMapCLM_apply]
  refine ((fderivCompContinuousLinearMapCLM G g).le_opNorm f).trans ?_
  gcongr
  unfold fderivCompContinuousLinearMapCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end ContinuousAlternatingMap

namespace TauCeti

variable {𝕜 ι E F G X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [Fintype ι] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **The derivative of a pulled-back family of alternating maps.** If `f` and `g` are
differentiable at `x`, the derivative at `x` of `y ↦ (f y).compContinuousLinearMap (g y)`, the
pullback of `f y` along `g y`, has norm at most
`‖g x‖ ^ k ‖Df x‖ + k ‖g x‖ ^ (k - 1) ‖f x‖ ‖Dg x‖`, where `k` is the number of arguments. -/
theorem norm_fderiv_continuousAlternatingMapCompContinuousLinearMap_le
    {f : X → F [⋀^ι]→L[𝕜] G} {g : X → E →L[𝕜] F} {x : X} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    ‖fderiv 𝕜 (fun y ↦ (f y).compContinuousLinearMap (g y)) x‖ ≤
      ‖g x‖ ^ Fintype.card ι * ‖fderiv 𝕜 f x‖ +
        Fintype.card ι * ‖g x‖ ^ (Fintype.card ι - 1) * ‖f x‖ * ‖fderiv 𝕜 g x‖ := by
  classical
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hf hg]
  refine (norm_add_le (E := X →L[𝕜] E [⋀^ι]→L[𝕜] G) _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      simpa [mul_comm] using ContinuousAlternatingMap.norm_compContinuousLinearMap_le φ (g x)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ContinuousAlternatingMap.norm_fderivCompContinuousLinearMap_le (f x) (g x)

end TauCeti
