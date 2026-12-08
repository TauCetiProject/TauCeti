/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval

/-!
# Finite trigonometric polynomials

`trigPoly s d` synthesizes a trigonometric polynomial from a finite set of integer frequencies.
`fourierPoly N d` uses the closed band `-N ≤ k ≤ N`, as in Bernstein's inequality, while
`bandTrigPoly N d` uses the half-open band `-N ≤ k < N`, as in trigonometric interpolation.
Neither construction depends on sampling theory.
-/

public section

open Complex Finset

namespace TauCeti

/-- The finite trigonometric polynomial with coefficients `d` at the frequencies in `s`. -/
noncomputable def trigPoly (s : Finset ℤ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, d k * exp (k * x * I)

/-- The defining sum of a finite trigonometric polynomial. -/
theorem trigPoly_def (s : Finset ℤ) (d : ℤ → ℂ) (x : ℝ) :
    trigPoly s d x = ∑ k ∈ s, d k * exp (k * x * I) := (rfl)

/-- Finite trigonometric synthesis depends only on the coefficients at its frequencies. -/
theorem trigPoly_congr (s : Finset ℤ) {d e : ℤ → ℂ} (h : ∀ k ∈ s, d k = e k) :
    trigPoly s d = trigPoly s e := by
  funext x
  simp only [trigPoly_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Every finite trigonometric polynomial is continuous. -/
@[fun_prop]
theorem continuous_trigPoly (s : Finset ℤ) (d : ℤ → ℂ) : Continuous (trigPoly s d) := by
  unfold trigPoly
  fun_prop

/-- The finite trigonometric polynomial with zero coefficients vanishes. -/
@[simp]
theorem trigPoly_zero (s : Finset ℤ) : trigPoly s 0 = 0 := by
  funext x
  simp [trigPoly_def]

/-- Finite trigonometric synthesis is additive in its coefficients. -/
theorem trigPoly_add (s : Finset ℤ) (d e : ℤ → ℂ) :
    trigPoly s (d + e) = trigPoly s d + trigPoly s e := by
  funext x
  simp [trigPoly_def, add_mul, sum_add_distrib]

/-- Finite trigonometric synthesis is homogeneous in its coefficients. -/
theorem trigPoly_smul (s : Finset ℤ) (c : ℂ) (d : ℤ → ℂ) :
    trigPoly s (c • d) = c • trigPoly s d := by
  funext x
  simp [trigPoly_def, smul_eq_mul, mul_assoc, mul_sum]

/-! ### The band and its trigonometric polynomials -/

/-- The band `-N ≤ k < N` of `2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of `band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band has `2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- The trigonometric polynomial `x ↦ ∑_{k ∈ band N} dₖ exp (ikx)` with coefficients `d` on the
band; the values of `d` off the band do not enter. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  trigPoly (band N) d x

/-- The defining formula of `bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) :
    bandTrigPoly N d = trigPoly (band N) d := (rfl)

/-- Every trigonometric polynomial on the interpolation band is continuous. -/
@[fun_prop]
theorem continuous_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) : Continuous (bandTrigPoly N d) := by
  rw [bandTrigPoly_def]
  exact continuous_trigPoly _ _

/-- The trigonometric polynomial `x ↦ ∑_{|j| ≤ N} c_j e^{ijx}`. -/
noncomputable def fourierPoly (N : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  trigPoly (Icc (-(N : ℤ)) N) c x

/-- A closed-band Fourier polynomial is finite trigonometric synthesis on that band. -/
theorem fourierPoly_eq_trigPoly (N : ℕ) (c : ℤ → ℂ) :
    fourierPoly N c = trigPoly (Icc (-(N : ℤ)) N) c := (rfl)

/-- `fourierPoly N c x` is the sum `∑_{|j| ≤ N} c_j e^{ijx}`. -/
theorem fourierPoly_def (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierPoly N c x = ∑ j ∈ Icc (-(N : ℤ)) N, c j * exp (j * x * I) := (rfl)

end TauCeti
