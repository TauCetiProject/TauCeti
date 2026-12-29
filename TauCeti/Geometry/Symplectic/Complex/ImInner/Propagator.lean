/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries.Path
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder

/-!
# Propagators preserving `Im ⟪·, ·⟫`

Let `F` be a finite-dimensional complex inner product space with its symplectic form
`ω₀ = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). For a continuous path `S` of real-linear maps
of `F` that are infinitesimally symplectic for `ω₀`, written in terms of the inner product as
`Im ⟪S t v, w⟫ + Im ⟪v, S t w⟫ = 0`, every map of the propagator `TauCeti.propagatorPath` of
`ζ' = S_t ζ` preserves `ω₀` (`TauCeti.imInnerSymplecticForm_propagatorPath_apply`). This is
`TauCeti.SymplecticForm.apply_propagatorPath_apply` for `ω₀`, the form in which Conley–Zehnder
indices of asymptotic loops of Cauchy–Riemann operators take it. Constant loops of imaginary scalars
satisfy the hypothesis (`TauCeti.im_inner_mul_I_smul_id_add_eq_zero`).

## Main results

* `TauCeti.im_inner_mul_I_smul_id_add_eq_zero`: multiplication by an imaginary number is
  infinitesimally symplectic for `Im ⟪·, ·⟫`.
* `TauCeti.imInnerSymplecticForm_propagatorPath_apply`: the propagator of a continuous path of
  infinitesimally symplectic maps for `Im ⟪·, ·⟫` preserves `Im ⟪·, ·⟫`.
-/

public section

namespace TauCeti

open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Multiplication by an imaginary number is infinitesimally symplectic for `Im ⟪·, ·⟫`. -/
theorem im_inner_mul_I_smul_id_add_eq_zero (r : ℝ) (v w : F) :
    (⟪(((r : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ F) v, w⟫_ℂ).im +
      (⟪v, (((r : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ F) w⟫_ℂ).im = 0 := by
  simp [inner_smul_left, inner_smul_right]

variable [FiniteDimensional ℂ F]

/-- For a continuous path `S` of real-linear maps of `F` that are infinitesimally symplectic for
`ω₀ = Im ⟪·, ·⟫`, every map of the propagator `TauCeti.propagatorPath` of `ζ' = S_t ζ` preserves
`ω₀`. This is `TauCeti.SymplecticForm.apply_propagatorPath_apply` for `ω₀`, with the hypothesis on
`S` written out in terms of the inner product. -/
theorem imInnerSymplecticForm_propagatorPath_apply {S : ℝ → F →L[ℝ] F} (hS : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : unitInterval) (v w : F) :
    imInnerSymplecticForm F (propagatorPath hS t v) (propagatorPath hS t w) =
      imInnerSymplecticForm F v w :=
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  (imInnerSymplecticForm F).apply_propagatorPath_apply hS
    (fun t v w ↦ by simpa [imInnerSymplecticForm_apply] using hSω t v w) t v w

end TauCeti
