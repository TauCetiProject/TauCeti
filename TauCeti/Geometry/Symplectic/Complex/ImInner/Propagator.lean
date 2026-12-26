/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries.Path
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic

/-!
# Propagators preserve `Im ⟪·, ·⟫`

Let `F` be a finite-dimensional complex inner product space and `S` a continuous path of real-linear
maps of `F` which are infinitesimally symplectic for `Im ⟪·, ·⟫`:
`Im ⟪S t v, w⟫ + Im ⟪v, S t w⟫ = 0`. Then the propagator of `S`, the path
`TauCeti.propagatorPath` from the identity to the return map, consists of symplectic maps for
`Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm_propagatorPath_apply`).

## Main results

* `TauCeti.imInnerSymplecticForm_propagatorPath_apply`: the propagator preserves `Im ⟪·, ·⟫`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The propagator of a continuous path of infinitesimally symplectic maps for `Im ⟪·, ·⟫`
preserves `Im ⟪·, ·⟫`. -/
theorem imInnerSymplecticForm_propagatorPath_apply {S : ℝ → F →L[ℝ] F} (hS : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : 𝕀) (v w : F) :
    imInnerSymplecticForm F (propagatorPath hS t v) (propagatorPath hS t w) =
      imInnerSymplecticForm F v w := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  rw [propagatorPath_apply]
  exact apply_dysonSeriesLeft_apply_dysonSeriesLeft hS
    (imInnerSymplecticForm F).toBilinForm.toContinuousBilinearMap
    (fun t v w ↦ by simpa [imInnerSymplecticForm_apply] using hSω t v w) t v w

end TauCeti
