/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Iterated derivatives of a composition with a homothety

Precomposing a `C^k` function with the homothety `x ↦ c • (x - x₀) + x₀` of ratio `c` about `x₀`
multiplies its `k`-th iterated derivative by `c ^ k`, evaluated at the image point
(`TauCeti.iteratedFDeriv_comp_homothety`). This combines Mathlib's formulas for a translation,
`iteratedFDeriv_comp_sub'` and `iteratedFDeriv_comp_add_right'`, with the one for a scalar
dilation, `iteratedFDeriv_comp_const_smul`. Homotheties of ratio close to `1` about an interior
point shrink a compactly supported function into a smaller support while changing its
derivatives only slightly.

For a dilation about the origin, `TauCeti.norm_iteratedFDeriv_le_of_eq_rpow_smul_comp_smul`
rescales a bound by a power of `1 + ‖x‖`: if `f(x) = u ^ ℓ g(u⁻¹ x)`, then a bound
`C (1 + ‖y‖) ^ (ℓ - k)` on the `k`-th derivative of `g` at `y = u⁻¹ x` gives the bound
`C (‖x‖ + u) ^ (ℓ - k)` on that of `f` at `x`, with the same constant for every `u > 0`.
-/

public section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `k`-th iterated derivative of `f` precomposed with the homothety of ratio `c` about `x₀` is
`c ^ k` times the `k`-th iterated derivative of `f` at the image point. -/
theorem iteratedFDeriv_comp_homothety {f : E → F} {k : ℕ} (hf : ContDiff 𝕜 k f) (x₀ : E) (c : 𝕜) :
    iteratedFDeriv 𝕜 k (f ∘ AffineMap.homothety x₀ c) =
      fun x ↦ c ^ k • iteratedFDeriv 𝕜 k f (AffineMap.homothety x₀ c x) := by
  have h : f ∘ AffineMap.homothety x₀ c = fun x ↦ (fun z ↦ f (c • z + x₀)) (x - x₀) := by
    funext x
    simp [AffineMap.homothety_apply]
  rw [h, iteratedFDeriv_comp_sub' (f := fun z ↦ f (c • z + x₀)),
    iteratedFDeriv_comp_const_smul (f := fun y ↦ f (y + x₀)) c
      (hf.comp (contDiff_id.add contDiff_const)), iteratedFDeriv_comp_add_right']
  simp [AffineMap.homothety_apply]

/-- **Rescaling a derivative bound.** If `f(x) = u ^ ℓ g(u⁻¹ x)` with `u > 0`, and the `k`-th
derivative of `g` at `u⁻¹ x` is bounded by `C (1 + ‖u⁻¹ x‖) ^ (ℓ - k)`, then the `k`-th derivative
of `f` at `x` is bounded by `C (‖x‖ + u) ^ (ℓ - k)`. No smoothness of `g` is needed. -/
theorem norm_iteratedFDeriv_le_of_eq_rpow_smul_comp_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {k : ℕ} {C u ℓ : ℝ}
    (hu : 0 < u) (hfg : ∀ x, f x = u ^ ℓ • g (u⁻¹ • x)) {x : E}
    (hC : ‖iteratedFDeriv ℝ k g (u⁻¹ • x)‖ ≤ C * (1 + ‖u⁻¹ • x‖) ^ (ℓ - k)) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (‖x‖ + u) ^ (ℓ - k) := by
  have hpow : u ^ ℓ * u⁻¹ ^ k = u ^ (ℓ - k) := by
    rw [Real.rpow_sub_natCast hu.ne', inv_pow, div_eq_mul_inv]
  have hnorm : u * (1 + ‖u⁻¹ • x‖) = ‖x‖ + u := by
    rw [norm_smul_of_nonneg (by positivity)]
    field_simp
    ring
  rw [funext hfg, iteratedFDeriv_fun_const_smul_apply, iteratedFDeriv_comp_const_smul_apply,
    smul_smul, hpow, norm_smul, Real.norm_of_nonneg (by positivity), ← hnorm,
    Real.mul_rpow hu.le (by positivity), mul_left_comm]
  gcongr

end TauCeti
