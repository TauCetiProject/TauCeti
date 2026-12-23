/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Shifted Legendre polynomials in low degrees

The identity `shiftedLegendre 1 = 1 - 2X` distinguishes the substitution `1 - 2X` from
`2X - 1`. The product integrals alone cannot distinguish them, since reflecting `[0, 1]`
preserves the integral. We check the squared norms and orthogonality through degree three.
-/

open Polynomial

example : (jacobi (0 : ℝ) 0 1).comp (1 - 2 * X) = 1 - 2 * X := by
  simpa using (shiftedLegendre_map_eq_jacobi_comp 1).symm

example : (jacobi (0 : ℝ) 0 1).comp (2 * X - 1) = 2 * X - 1 := by
  apply Polynomial.funext
  intro x
  simp [jacobi_zero_zero_eq_shiftedLegendre_comp]

example : ∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ 2 = 1 / 3 := by
  simpa [pow_two, map_ofNat, two_add_one_eq_three] using
    integral_shiftedLegendre_mul_shiftedLegendre 1 1

example : ∫ x in (0 : ℝ)..1, (1 - 2 * x) = 0 := by
  simpa [map_ofNat] using integral_shiftedLegendre_mul_shiftedLegendre 1 0

example (m n : Fin 4) :
    ∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre m) * aeval x (shiftedLegendre n) =
      if m = n then ![1, 1 / 3, 1 / 5, 1 / 7] n else 0 := by
  simp only [integral_shiftedLegendre_mul_shiftedLegendre, Fin.val_inj]
  fin_cases n <;> norm_num
