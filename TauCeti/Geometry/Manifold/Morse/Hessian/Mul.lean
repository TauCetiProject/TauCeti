/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Critical Hessians of products at second-order zeros

Let `g` be a `C²` function on a manifold without boundary which vanishes at `x` together with its
differential, and let `φ` be any `C²` function. Multiplying `g` by `φ` multiplies its critical
Hessian at `x` by `φ x` and keeps `x` a critical point: in the product rule

`d²(φ g) = φ d²g + dφ ⊗ dg + dg ⊗ dφ + g d²φ`

every term but the first vanishes at `x` (`TauCeti.fderiv_fderiv_mul_apply`, read in a
chart). For a finite sum `∑ₖ φₖ gₖ` of such products the critical Hessian at `x` is therefore
`∑ₖ φₖ(x) Hess gₖ(x)` (`TauCeti.criticalHessian_sum_mul_of_eq_zero`). This is how Hessians
prescribed in local trivializations are glued by a partition of unity: the partition functions
enter only through their values at `x`.

## Main results

* `TauCeti.mvfderiv_sum_mul_of_eq_zero`: `x` is a critical point of `∑ₖ φₖ gₖ`.
* `TauCeti.criticalHessian_sum_mul_of_eq_zero`: its critical Hessian is `∑ₖ φₖ(x) Hess gₖ(x)`.
-/

public section

open Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The product rule at a common second-order zero, in a normed space.** If every `g k` is `C²`
at `a` and vanishes there together with its derivative, and every `φ k` is `C²` at `a`, then
`∑ₖ φₖ gₖ` has derivative `0` at `a` and second derivative `∑ₖ φₖ(a) D²gₖ(a)`. -/
private theorem fderiv_sum_mul_of_eq_zero {ι : Type*} (s : Finset ι) {φ g : ι → E → ℝ} {a : E}
    (hφ : ∀ k ∈ s, ContDiffAt ℝ 2 (φ k) a) (hg : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) a)
    (hg0 : ∀ k ∈ s, g k a = 0) (hdg : ∀ k ∈ s, fderiv ℝ (g k) a = 0) :
    fderiv ℝ (fun y ↦ ∑ k ∈ s, φ k y * g k y) a = 0 ∧
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, φ k y * g k y)) a =
        ∑ k ∈ s, φ k a • fderiv ℝ (fderiv ℝ (g k)) a := by
  have hφd (k : ι) (hk : k ∈ s) := (hφ k hk).differentiableAt (by simp)
  have hgd (k : ι) (hk : k ∈ s) := (hg k hk).differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · rw [fderiv_fun_sum fun k hk ↦ (hφd k hk).fun_mul (hgd k hk)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [fderiv_fun_mul (hφd k hk) (hgd k hk), hg0 k hk, hdg k hk]
    simp
  · have hfun : (fun y ↦ ∑ k ∈ s, φ k y * g k y) = ∑ k ∈ s, φ k * g k := by
      ext y
      simp
    rw [hfun, fderiv_fderiv_sum (u := fun k ↦ φ k * g k) fun k hk ↦ (hφ k hk).mul (hg k hk)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    ext v w
    rw [fderiv_fderiv_mul_apply (hφ k hk) (hg k hk), hg0 k hk, hdg k hk]
    simp

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (s : Finset ι) {φ g : ι → M → ℝ} {x : M}

/-- **A finite sum of products with second-order zeros has a critical point.** If every `g k` is
`C²` at `x` and vanishes there together with its differential, and every `φ k` is `C²` at `x`,
then the differential of `∑ₖ φₖ gₖ` vanishes at `x`. -/
theorem mvfderiv_sum_mul_of_eq_zero (hφ : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (φ k) x)
    (hg : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (g k) x) (hg0 : ∀ k ∈ s, g k x = 0)
    (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    mvfderiv I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x = 0 := by
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  exact (fderiv_sum_mul_of_eq_zero s (fun k hk ↦ (hφ k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ (hg k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ by simpa using hg0 k hk)
    fun k hk ↦ by rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; exact hdg k hk).1

/-- **The critical Hessian of a finite sum of products with second-order zeros.** If every `g k`
is `C²` at `x` and vanishes there together with its differential, and every `φ k` is `C²` at `x`,
then the critical Hessian of `∑ₖ φₖ gₖ` at `x` is `∑ₖ φₖ(x) Hess gₖ(x)`: the derivatives of the
factors `φₖ` do not contribute. -/
theorem criticalHessian_sum_mul_of_eq_zero (hφ : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (φ k) x)
    (hg : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (g k) x) (hg0 : ∀ k ∈ s, g k x = 0)
    (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    criticalHessian I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x =
      ∑ k ∈ s, φ k x • criticalHessian I (g k) x := by
  have h := (fderiv_sum_mul_of_eq_zero s (fun k hk ↦ (hφ k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ (hg k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ by simpa using hg0 k hk)
    fun k hk ↦ by rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; exact hdg k hk).2
  rw [criticalHessian_def]
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [criticalHessian_def, Function.comp_apply, extChartAt_to_inv]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

end TauCeti
