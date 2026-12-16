/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.Data.EReal.Basic

/-!
# The extended-real fundamental solution of `-Δ` on `ℝⁿ`

This file defines the fundamental solution `Φ = TauCeti.fundamentalSolution n` of `-Δ` on
`EuclideanSpace ℝ (Fin n)` as an `EReal`-valued function in every dimension: it is `⊤` at the
origin, the Newtonian kernel `TauCeti.newtonianKernel n` elsewhere for `n ≠ 2`, and
`-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`. This is the form of `Φ` used in potential theory, for
harmonic minorants, Green functions and Newtonian potentials.

## Main definitions

* `TauCeti.fundamentalSolution n`: the fundamental solution of `-Δ`, valued in `EReal`.

## Main statements

* `TauCeti.fundamentalSolution_zero`: `Φ(0) = ⊤`.
* `TauCeti.fundamentalSolution_of_ne_zero`, `TauCeti.fundamentalSolution_two_of_ne_zero`: the
  values away from the origin.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

variable {n : ℕ}

/-- The fundamental solution of `-Δ` on `ℝⁿ`: `⊤` at the origin, `newtonianKernel n` elsewhere
for `n ≠ 2`, and `-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`. -/
def fundamentalSolution (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if x = 0 then ⊤
  else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
  else (newtonianKernel n x : EReal)

/-- Unfolding `TauCeti.fundamentalSolution`. -/
theorem fundamentalSolution_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolution n x =
      if x = 0 then ⊤
      else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
      else (newtonianKernel n x : EReal) :=
  (rfl)

/-- The fundamental solution is `⊤` at the origin. -/
@[simp]
theorem fundamentalSolution_zero (n : ℕ) : fundamentalSolution n 0 = ⊤ := by
  simp [fundamentalSolution_def]

/-- Away from the origin and outside dimension two, the fundamental solution is the Newtonian
kernel. -/
theorem fundamentalSolution_of_ne_zero (hn : n ≠ 2) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fundamentalSolution n x = newtonianKernel n x := by
  simp [fundamentalSolution_def, hx, hn]

/-- Away from the origin in the plane, the fundamental solution is `-(2π)⁻¹ log ‖x‖`. -/
theorem fundamentalSolution_two_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fundamentalSolution 2 x = ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal) := by
  simp [fundamentalSolution_def, hx]

end TauCeti
