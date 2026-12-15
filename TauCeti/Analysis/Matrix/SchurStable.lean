/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Schur stability of real matrices

A real matrix is Schur stable if all its complex eigenvalues lie in the open unit disc.
Its spectrum over `ℂ` is finite, so this is equivalent to a spectral radius below one.
By `Matrix.isSchurStable_iff_isTopologicallyNilpotent`, it is also equivalent to convergence
of the powers of the matrix to zero.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Definition C.5.2, p. 492
  (under the name *convergent*).
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real square matrix is *Schur stable* if every complex eigenvalue has modulus below one. -/
def IsSchurStable (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1

/-- The spectral condition for Schur stability. -/
theorem isSchurStable_iff :
    A.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
  Iff.rfl

/-- A real matrix is Schur stable if and only if its powers tend to zero. -/
theorem isSchurStable_iff_isTopologicallyNilpotent :
    A.IsSchurStable ↔ IsTopologicallyNilpotent A := by
  rw [isSchurStable_iff, Complex.coe_algebraMap,
    isTopologicallyNilpotent_iff_spectralRadius_map_lt_one,
    TauCeti.spectralRadius_lt_iff_of_isCompact one_pos (finite_spectrum _).isCompact]
  simp [← ofReal_norm]

/-- The powers of a Schur stable matrix tend to zero. -/
theorem IsSchurStable.isTopologicallyNilpotent (hA : A.IsSchurStable) :
    IsTopologicallyNilpotent A :=
  isSchurStable_iff_isTopologicallyNilpotent.mp hA

end Matrix
