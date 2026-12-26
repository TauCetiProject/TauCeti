/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# The functional equation of the continued Dedekind zeta function

Let `K` be a number field of degree `n` and discriminant `d_K`, with `r₁` real and `r₂` complex
places. The completed Dedekind zeta function satisfies `Λ_K(1 - s) = Λ_K(s)`
(`TauCeti.LFunctions.completedDedekindZeta_one_sub`). By the reflection formulas for the
archimedean factors, this is the relation

`ζ_K(1 - s) = |d_K| ^ (s - 1 / 2) cos(π s / 2) ^ (r₁ + r₂) sin(π s / 2) ^ r₂ Γ_ℂ(s) ^ n ζ_K(s)`

between the values of the continued zeta function `TauCeti.LFunctions.dedekindZetaC K` itself, where
`Γ_ℂ(s) = 2 (2 π) ^ (-s) Γ(s)`. For `K = ℚ` it is Mathlib's `riemannZeta_one_sub`.

For a totally real field the trigonometric and gamma factors at `s = 2` are
`cos(π) ^ n Γ_ℂ(2) ^ n = (-1 / (2 π²)) ^ n`, so
`ζ_K(-1) = |d_K| ^ (3 / 2) (-1 / (2 π²)) ^ n ζ_K(2)`, where `ζ_K(2)` is a value of the convergent
Dirichlet series `NumberField.dedekindZeta K`. This is the form in which `ζ_K(-1)` enters the
covolume of the Hilbert modular group of `K`.

## Main results

* `TauCeti.LFunctions.dedekindZetaC_one_sub`: the functional equation relating `ζ_K(1 - s)` and
  `ζ_K(s)`.
* `TauCeti.LFunctions.dedekindZetaC_neg_one_of_isTotallyReal`: the formula for `ζ_K(-1)` when `K` is
  totally real.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, Corollary 5.11.
-/

public section

open Complex Module NumberField NumberField.InfinitePlace
open scoped Real

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- **The functional equation of the Dedekind zeta function.** Let `K` be a number field of degree
`n` and discriminant `d_K`, with `r₁` real and `r₂` complex places. If `s` is neither `1` nor a
nonpositive integer, then
`ζ_K(1 - s) = |d_K| ^ (s - 1 / 2) cos(π s / 2) ^ (r₁ + r₂) sin(π s / 2) ^ r₂ Γ_ℂ(s) ^ n ζ_K(s)`. -/
theorem dedekindZetaC_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    dedekindZetaC K (1 - s) = ((|discr K| : ℤ) : ℂ) ^ (s - 1 / 2) *
      cos (π * s / 2) ^ (nrRealPlaces K + nrComplexPlaces K) *
      sin (π * s / 2) ^ nrComplexPlaces K * Gammaℂ s ^ finrank ℚ K * dedekindZetaC K s := by
  have hs₀ : s ≠ 0 := by simpa using hs 0
  have hd : ((|discr K| : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (abs_discr_pos K).ne'
  -- `Γ_ℂ(1 - s) = Γ_ℝ(1 - s) Γ_ℝ(2 - s)`, and both factors have a reflection formula
  have hΓ : (Gammaℂ (1 - s))⁻¹ =
      Gammaℂ s ^ 2 * cos (π * s / 2) * sin (π * s / 2) * (Gammaℂ s)⁻¹ := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one (1 - s), show 1 - s + 1 = 2 - s by ring, mul_inv,
      inv_Gammaℝ_one_sub hs, inv_Gammaℝ_two_sub hs, ← Gammaℝ_mul_Gammaℝ_add_one s, mul_inv]
    ring
  rw [dedekindZetaC_eq_mul_completedDedekindZeta K (sub_ne_zero.2 hs'.symm) (by simpa using hs₀),
    dedekindZetaC_eq_mul_completedDedekindZeta K hs₀ hs', completedDedekindZeta_one_sub,
    inv_Gammaℝ_one_sub hs, hΓ, ← card_add_two_mul_card_eq_rank,
    show -(1 - s) / 2 = s - 1 / 2 + -s / 2 by ring, cpow_add _ _ hd]
  ring

/-- **The functional equation of a totally real field at `-1`.** If `K` is a totally real number
field of degree `n` and discriminant `d_K`, then the continued Dedekind zeta function satisfies
`ζ_K(-1) = |d_K| ^ (3 / 2) (-1 / (2 π²)) ^ n ζ_K(2)`. This is the case `s = 2` of
`dedekindZetaC_one_sub`. -/
theorem dedekindZetaC_neg_one_of_isTotallyReal [IsTotallyReal K] :
    dedekindZetaC K (-1) = ((|discr K| : ℤ) : ℂ) ^ (3 / 2 : ℂ) *
      (-1 / (2 * (π : ℂ) ^ 2)) ^ finrank ℚ K * dedekindZeta K 2 := by
  have h2 (n : ℕ) : (2 : ℂ) ≠ -n := by
    rw [Ne, eq_neg_iff_add_eq_zero]
    exact_mod_cast (by omega : 2 + n ≠ 0)
  have hΓ : Gammaℂ 2 = 1 / (2 * (π : ℂ) ^ 2) := by
    rw [← one_add_one_eq_two, Gammaℂ_add_one one_ne_zero, Gammaℂ_one]
    ring
  have h := dedekindZetaC_one_sub K h2 (by norm_num)
  rw [dedekindZetaC_eq_dedekindZeta K (s := 2) (by norm_num), hΓ,
    show (1 : ℂ) - 2 = -1 by norm_num, show (2 : ℂ) - 1 / 2 = 3 / 2 by norm_num] at h
  simp [h, IsTotallyReal.finrank, div_eq_mul_inv, mul_pow, neg_pow (_⁻¹ * _), mul_assoc]

end TauCeti.LFunctions
