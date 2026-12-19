/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence

/-!
# The even-function Poincaré inequality on the cube

A function invariant under flipping every bit has no odd Walsh coefficients. Its
nonconstant spectrum therefore starts at degree two, giving twice the usual
spectral gap. This applies in particular to norms of Rademacher sums.

## References

* R. Latała and K. Oleszkiewicz, On the best constant in the Khinchin–Kahane
  inequality, Studia Mathematica 109 (1994), 101–104.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An even cube function has vanishing Walsh coefficients at odd degrees. -/
theorem walshCoeff_eq_zero_of_odd_of_add_one_eq {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f (x + 1) = f x) {S : Finset ι} (hS : Odd S.card) :
    walshCoeff f S = 0 := by
  have hw : walsh S (1 : ι → ZMod 2) = -1 := by
    simpa [walsh_def, ZMod.val_one_eq_one_mod] using hS.neg_one_pow (α := ℝ)
  have he := walshCoeff_add_right f 1 S
  simp only [hf, hw, smul_eq_mul, neg_one_mul] at he
  linarith

/-- The spectral gap of an even function on the cube is at least two. -/
theorem two_mul_variance_le_totalInfluence_of_add_one_eq {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f (x + 1) = f x) :
    2 * variance f ≤ totalInfluence f := by
  apply mul_variance_le_totalInfluence 2
  intro S hpos hlt
  have hcard : S.card = 1 := by omega
  exact walshCoeff_eq_zero_of_odd_of_add_one_eq hf (by simp [hcard])

end TauCeti
