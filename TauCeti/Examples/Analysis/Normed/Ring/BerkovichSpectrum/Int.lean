/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Int

/-!
# Checks for the Berkovich spectrum of `ℤ`

Concrete values of the points of `M(ℤ)` from `TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Int`:

* on the archimedean branch, `|2| = 2 ^ t` is `2` at `t = 1` and `√2` at `t = 1 / 2`, while the
  exponent `t = 2` is not allowed, since `|1 + 1| = 4 > |1| + |1|` would break the triangle
  inequality;
* on the `2`-adic branch, the point with value `1 / 2` at `2` is the `2`-adic absolute value,
  with `|2| = 1 / 2` and `|3| = 1`;
* the endpoint of exponent `∞` of the `2`-adic branch vanishes at `6` and is `1` at `3`;
* the archimedean point `|·| ^ (1 / 2)` lies on no `2`-adic branch.
-/

public section

open unitInterval

namespace TauCeti.Spectrum.Int.Examples

/-- The parameter `1 / 2` of a branch. -/
noncomputable def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- At `t = 1` the archimedean branch is the usual absolute value, with `|2| = 2`. -/
example : archimedean 1 2 = 2 := by
  simp [Int.norm_eq_abs]

/-- At `t = 1 / 2` the archimedean branch takes the value `√2` at `2`. -/
example : archimedean half 2 = Real.sqrt 2 := by
  rw [archimedean_apply_of_ne_zero _ two_ne_zero, Real.sqrt_eq_rpow]
  norm_num [half]

/-- The exponent `t = 2` would violate the triangle inequality at `1 + 1`. -/
example :
    ¬|((1 + 1 : ℤ) : ℝ)| ^ (2 : ℝ) ≤ |((1 : ℤ) : ℝ)| ^ (2 : ℝ) + |((1 : ℤ) : ℝ)| ^ (2 : ℝ) := by
  norm_num

/-- The point of the `2`-adic branch with value `1 / 2` at `2` is the `2`-adic absolute value. -/
example (n : ℤ) : padic 2 half n = padicNorm 2 n := by
  rw [show half = padicParam 2 from Subtype.ext (by norm_num [half]), padic_padicParam_apply]

/-- The `2`-adic absolute value of `2` is `1 / 2`, and of `3` it is `1`. -/
example : padic 2 half 2 = 1 / 2 ∧ padic 2 half 3 = 1 := by
  refine ⟨by simpa [half] using padic_apply_self 2 half, padic_apply_of_not_dvd 2 half ?_⟩
  decide

/-- The endpoint of exponent `∞` of the `2`-adic branch is the reduction mod `2`. -/
example : padic 2 0 6 = 0 ∧ padic 2 0 3 = 1 := by
  rw [padic_zero_apply, padic_zero_apply]
  norm_num

/-- The archimedean point `|·| ^ (1 / 2)` is not on the `2`-adic branch. -/
example (c : I) : archimedean half ≠ padic 2 c := by
  rw [Ne, archimedean_eq_padic_iff]
  rintro ⟨h, -⟩
  have := congr(($h : ℝ))
  norm_num [half] at this

end TauCeti.Spectrum.Int.Examples
