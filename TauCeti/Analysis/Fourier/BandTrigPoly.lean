/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval

/-!
# Trigonometric polynomials on a frequency band

The band `band N` consists of the `2N` integers `-N ≤ k < N`. The trigonometric polynomial
`bandTrigPoly N d x` is `∑_{k ∈ band N} d k e^{ikx}`. These definitions are shared by
trigonometric interpolation and the window method for nonequispaced Fourier sums.
-/

public section

open Complex Finset

namespace TauCeti

/-! ### The band and its trigonometric polynomials -/

/-- The band `-N ≤ k < N` of `2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of `band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band `-N ≤ k < N`. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band of width zero is empty. -/
@[simp]
theorem band_zero : band 0 = ∅ := by
  simp [band_def]

/-- The band `-N ≤ k < N` has `2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- A trigonometric polynomial `∑_{k ∈ band N} d k e^{ikx}` with coefficients `d` on the
band. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band N, d k * cexp (k * x * I)

/-- The defining formula of `bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    bandTrigPoly N d x = ∑ k ∈ band N, d k * cexp (k * x * I) :=
  (rfl)

/-- The trigonometric polynomial on the empty band vanishes. -/
@[simp]
theorem bandTrigPoly_zero_left (d : ℤ → ℂ) (x : ℝ) : bandTrigPoly 0 d x = 0 := by
  simp [bandTrigPoly_def]

end TauCeti
