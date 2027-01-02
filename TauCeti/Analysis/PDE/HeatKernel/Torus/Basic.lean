/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints

/-!
# The heat semigroup on formal Fourier series on the torus

On the torus `𝕋ᵈ = UnitAddTorus d` the Laplacian acts on the Fourier mode `eₙ(x) = e^{2πi n·x}` by
`Δ eₙ = -4π² ‖n‖² eₙ`, so the heat semigroup `e^{tΔ}` multiplies the `n`-th Fourier coefficient by
`exp(-4π² t ‖n‖²)`. This file defines `e^{tΔ}` on all formal Fourier series `c : ℤᵈ → ℂ`.

## Main declarations

* `TauCeti.UnitAddTorus.heatSemigroup`: `e^{tΔ}` on formal Fourier series.
* `TauCeti.UnitAddTorus.heatSemigroup_zero`: at time `0` it is the identity.
* `TauCeti.UnitAddTorus.heatSemigroup_heatSemigroup_apply`: the semigroup law.
-/

public section

noncomputable section

open Real
open scoped NNReal

namespace TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d]

variable (d) in
/-- The **heat semigroup** `e^{tΔ}` on formal Fourier series on the torus `𝕋ᵈ`: it multiplies the
`n`-th Fourier coefficient by `exp(-4π² t ‖n‖²)`, the eigenvalue of `e^{tΔ}` on the Fourier mode
`eₙ(x) = e^{2πi n·x}`. -/
def heatSemigroup (t : ℝ≥0) : ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ where
  toFun c n := (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

@[simp]
theorem heatSemigroup_apply (t : ℝ≥0) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    heatSemigroup d t c n = (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n :=
  (rfl)

variable (d) in
/-- At time `0` the heat semigroup is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup d 0 = LinearMap.id :=
  LinearMap.ext fun c ↦ funext fun n ↦ by simp

/-- **The semigroup law** `e^{t₂Δ} e^{t₁Δ} = e^{(t₁+t₂)Δ}` on formal Fourier series. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (c : (d → ℤ) → ℂ) :
    heatSemigroup d t₂ (heatSemigroup d t₁ c) = heatSemigroup d (t₁ + t₂) c := by
  funext n
  simp only [heatSemigroup_apply, NNReal.coe_add, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
  congr 3
  ring

end TauCeti.UnitAddTorus
