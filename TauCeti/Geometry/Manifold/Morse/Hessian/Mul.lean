/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Analysis.Calculus.SecondDerivative.Mul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Critical Hessians of products at second-order zeros

Let `g` be a `C²` function on a manifold without boundary which vanishes at `x` together with its
differential, and let `φ` be any `C²` function. Multiplying `g` by `φ` multiplies its critical
Hessian at `x` by `φ x` and keeps `x` a critical point: in the product rule

`d²(φ g) = φ d²g + dφ ⊗ dg + dg ⊗ dφ + g d²φ`

every term but the first vanishes at `x` (`TauCeti.fderiv_fderiv_sum_mul_of_eq_zero`, read in a
chart). For a finite sum `∑ₖ φₖ gₖ` of such products the critical Hessian at `x` is therefore
`∑ₖ φₖ(x) Hess gₖ(x)` (`TauCeti.criticalHessian_sum_mul_of_eq_zero`). This is how Hessians
prescribed in local trivializations are glued by a partition of unity: the partition functions
enter only through their values at `x`. That `x` stays a critical point needs only first
derivatives (`TauCeti.mvfderiv_sum_mul_of_eq_zero`).

## Main results

* `TauCeti.mvfderiv_sum_mul_of_eq_zero`: `x` is a critical point of `∑ₖ φₖ gₖ`.
* `TauCeti.criticalHessian_sum_mul_of_eq_zero`: its critical Hessian is `∑ₖ φₖ(x) Hess gₖ(x)`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (s : Finset ι)
  {φ g : ι → M → ℝ} {x : M}

/-- **A finite sum of products with first-order zeros has a critical point.** If every `g k` is
differentiable at `x` and vanishes there together with its differential, and every `φ k` is
differentiable at `x`, then the differential of `∑ₖ φₖ gₖ` vanishes at `x`. -/
theorem mvfderiv_sum_mul_of_eq_zero (hφ : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ) (φ k) x)
    (hg : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ) (g k) x) (hg0 : ∀ k ∈ s, g k x = 0)
    (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    mvfderiv I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x = 0 := by
  rw [mvfderiv_fun_sum (f := fun k y ↦ φ k y * g k y) fun k hk ↦ (hφ k hk).mul (hg k hk)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mvfderiv_fun_mul (hφ k hk) (hg k hk), hg0 k hk, hdg k hk]
  simp

/-- **The critical Hessian of a finite sum of products with second-order zeros.** If every `g k`
is `C²` at `x` and vanishes there together with its differential, and every `φ k` is `C²` at `x`,
then the critical Hessian of `∑ₖ φₖ gₖ` at `x` is `∑ₖ φₖ(x) Hess gₖ(x)`: the derivatives of the
factors `φₖ` do not contribute. -/
theorem criticalHessian_sum_mul_of_eq_zero [I.Boundaryless]
    (hφ : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (φ k) x) (hg : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (g k) x)
    (hg0 : ∀ k ∈ s, g k x = 0) (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    criticalHessian I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x =
      ∑ k ∈ s, φ k x • criticalHessian I (g k) x := by
  have h := fderiv_fderiv_sum_mul_of_eq_zero s
    (fun k hk ↦ (hφ k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ (hg k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ by simpa using hg0 k hk)
    fun k hk ↦ by rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; exact hdg k hk
  rw [criticalHessian_def]
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [criticalHessian_def, Function.comp_apply, extChartAt_to_inv]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

end TauCeti
