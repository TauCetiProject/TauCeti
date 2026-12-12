/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp

/-!
# The coset theta series on the imaginary axis

At `i/s²` the coset theta series agrees with the real Gaussian mass at scale `s`.
-/

public section

open Complex
open scoped Real

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

/-- A coset theta value on the imaginary axis is the Gaussian mass at the corresponding scale. -/
theorem thetaCoset_eq_gaussianSum {s : ℝ} (hs : s ≠ 0) (u : E) :
    thetaCoset L u ⟨I / (s : ℂ) ^ 2, by
      rw [← ofReal_pow, div_ofReal_im, I_im]
      exact div_pos zero_lt_one (sq_pos_of_ne_zero hs)⟩ = (gaussianSum L s u : ℂ) := by
  rw [thetaCoset_eq_ofReal_of_re_eq_zero L u (by
    simp only [UpperHalfPlane.mk_re, ← ofReal_pow, div_ofReal_re, I_re, zero_div]), gaussianSum_def]
  simp only [UpperHalfPlane.mk_im, ← ofReal_pow, div_ofReal_im, I_im, mul_one_div]

end ZLattice
