/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Analytic.Wronskian
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Wronskian criterion for the normalized derivative on the upper half-plane

The normalized derivative `D = (2πi)⁻¹ d/dτ` of `Derivative.normalizedDerivOfComplex` acts on
functions `ℍ → ℂ` through their extension `F ∘ ofComplex` to `ℂ`. Its iterates are the rescaled
ordinary derivatives `D^[j] F = (2πi)^{-j} (F ∘ ofComplex)^{(j)}` on `ℍ`, so the determinant
`det (D^[j] F_i)` is `(2πi)^{-s(s-1)/2}` times the ordinary Wronskian of the extensions.

Since the upper half-plane is a connected open subset of `ℂ` on which holomorphic functions are
analytic, the Wronskian criterion for analytic functions applies: a family `F : Fin s → ℍ → ℂ` of
holomorphic functions is linearly independent over `ℂ` if and only if `τ ↦ det (D^[j] F_i (τ))`
is not the zero function. The modular
Wronskian `det (∂_k^[j] F_i)` built from iterated Serre derivatives differs from this determinant
by a unit triangular change of columns, so this is the nonvanishing input for the modular
Wronskian of the components of a vector-valued modular form.

## Main results

* `TauCeti.iterate_normalizedDerivOfComplex_apply`:
  `D^[j] F τ = (2πi)^{-j} (F ∘ ofComplex)^{(j)}(τ)`.
* `TauCeti.det_iterate_normalizedDerivOfComplex`: `det (D^[j] F_i (τ))` is
  `(2πi)^{-s(s-1)/2}` times the Wronskian of the `F_i ∘ ofComplex` at `τ`.
* `TauCeti.linearIndependent_iff_det_iterate_normalizedDerivOfComplex_ne_zero`: a family of
  holomorphic functions on `ℍ` is linearly independent if and only if `det (D^[j] F_i)` is not
  identically zero.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2(a), p. 7.
-/

public section

open UpperHalfPlane Matrix Filter Topology Complex Derivative
open scoped Manifold Real

namespace TauCeti

/-- The iterates of the normalized derivative are rescaled ordinary derivatives of the extension
`F ∘ ofComplex`: `D^[j] F τ = (2πi)^{-j} (F ∘ ofComplex)^{(j)}(τ)`. No regularity of `F` is
needed. -/
theorem iterate_normalizedDerivOfComplex_apply (F : ℍ → ℂ) (j : ℕ) (τ : ℍ) :
    D^[j] F τ = (2 * π * I)⁻¹ ^ j * iteratedDeriv j (F ∘ ofComplex) τ := by
  induction j generalizing F with
  | zero => simp [ofComplex_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    -- Near `τ`, `D F ∘ ofComplex` is `(2πi)⁻¹` times the derivative of `F ∘ ofComplex`.
    have h : D F ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z ↦ (2 * π * I)⁻¹ * deriv (F ∘ ofComplex) z := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp [normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
    rw [(h.iteratedDeriv j).eq_of_nhds, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
    ring

/-- The determinant of the iterated normalized derivatives of a family `F : Fin s → ℍ → ℂ` is
`(2πi)^{-s(s-1)/2}` times the ordinary Wronskian of the extensions `F i ∘ ofComplex`. -/
theorem det_iterate_normalizedDerivOfComplex {s : ℕ} (F : Fin s → ℍ → ℂ) (τ : ℍ) :
    (of fun i j : Fin s ↦ D^[j] (F i) τ).det =
      (2 * π * I)⁻¹ ^ (s * (s - 1) / 2) * derivWronskian (fun i ↦ F i ∘ ofComplex) τ := by
  have h := det_mul_row (fun j : Fin s ↦ (2 * π * I)⁻¹ ^ (j : ℕ))
    (of fun i j : Fin s ↦ iteratedDeriv j (F i ∘ ofComplex) τ)
  simp only [of_apply] at h
  simp_rw [iterate_normalizedDerivOfComplex_apply]
  rw [h, ← derivWronskian_apply, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ i) s, Finset.sum_range_id]

/-- **Wronskian criterion on the upper half-plane.** A finite family of holomorphic functions
`F : Fin s → ℍ → ℂ` is linearly independent over `ℂ` if and only if the determinant
`τ ↦ det (D^[j] F_i (τ))` of its iterated normalized derivatives is not identically zero. -/
theorem linearIndependent_iff_det_iterate_normalizedDerivOfComplex_ne_zero {s : ℕ}
    {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) :
    LinearIndependent ℂ F ↔ (fun τ ↦ (of fun i j : Fin s ↦ D^[j] (F i) τ).det) ≠ 0 := by
  have hU : IsConnected upperHalfPlaneSet :=
    ⟨⟨I, by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  -- Linear relations among the `F i` are those among their extensions restricted to `ℍ`.
  have hli : LinearIndependent ℂ F ↔
      LinearIndependent ℂ fun i ↦ upperHalfPlaneSet.domRestrict (F i ∘ ofComplex) := by
    simp only [Fintype.linearIndependent_iff, funext_iff, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Set.domRestrict_apply, Function.comp_apply, Subtype.forall]
    refine forall_congr' fun c ↦ imp_congr_left ⟨fun h z hz ↦ ?_, fun h τ ↦ ?_⟩
    · simpa [ofComplex_apply_of_im_pos hz] using h ⟨z, hz⟩
    · simpa [ofComplex_apply] using h τ τ.im_pos
  rw [hli, linearIndependent_domRestrict_iff_exists_derivWronskian_ne_zero
    isOpen_upperHalfPlaneSet hU fun i ↦
      (UpperHalfPlane.mdifferentiable_iff.mp (hF i)).analyticOnNhd isOpen_upperHalfPlaneSet,
    Function.ne_iff]
  have hc : (2 * π * I)⁻¹ ^ (s * (s - 1) / 2) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [det_iterate_normalizedDerivOfComplex, Pi.zero_apply, ne_eq, mul_eq_zero, hc,
    false_or]
  exact ⟨fun ⟨z, hz, hW⟩ ↦ ⟨⟨z, hz⟩, hW⟩, fun ⟨τ, hW⟩ ↦ ⟨τ, τ.im_pos, hW⟩⟩

end TauCeti
