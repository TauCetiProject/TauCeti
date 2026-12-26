/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Schur stability of real matrices

A real matrix is Schur stable if all its complex eigenvalues lie in the open unit disc.
Its spectrum over `ℂ` is finite, so this is equivalent to a spectral radius below one
(`Matrix.isSchurStable_iff_spectralRadius_lt_one`).
By `Matrix.isSchurStable_iff_isTopologicallyNilpotent`, it is also equivalent to convergence
of the powers of the matrix to zero.
Transposition preserves Schur stability (`Matrix.isSchurStable_transpose`).
The step matrix `1 - η • A` is Schur stable exactly when `‖1 - η μ‖ < 1` for every complex
eigenvalue `μ` of `A` (`Matrix.isSchurStable_one_sub_smul_iff`).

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

/-- A real matrix is Schur stable exactly when its transpose is Schur stable. -/
@[simp] theorem isSchurStable_transpose : Aᵀ.IsSchurStable ↔ A.IsSchurStable := by
  rw [isSchurStable_iff, transpose_map, spectrum_transpose, isSchurStable_iff]

/-- Every complex eigenvalue of a Schur stable matrix has norm less than one. -/
theorem IsSchurStable.norm_lt_one (hA : A.IsSchurStable) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖μ‖ < 1 :=
  hA μ hμ

/-- With no states every matrix is Schur stable: its complex spectrum is empty. -/
theorem IsSchurStable.of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) : A.IsSchurStable := by
  simp [isSchurStable_iff, spectrum.of_subsingleton]

/-- The step matrix `1 - η • A` is Schur stable exactly when `‖1 - η μ‖ < 1` for every complex
eigenvalue `μ` of `A`. -/
theorem isSchurStable_one_sub_smul_iff {η : ℝ} :
    (1 - η • A).IsSchurStable ↔
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1 := by
  cases isEmpty_or_nonempty n
  · simp [isSchurStable_iff, spectrum.of_subsingleton]
  -- the spectral mapping theorem for the polynomial `1 - η X`
  have hmap : (1 - η • A).map (algebraMap ℝ ℂ) =
      Polynomial.aeval (A.map (algebraMap ℝ ℂ)) (1 - Polynomial.C (η : ℂ) * Polynomial.X) := by
    ext i j
    simp [Matrix.one_apply, apply_ite, ← Algebra.smul_def]
  rw [isSchurStable_iff, hmap, spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  simp

/-- A real square matrix is Schur stable exactly when the spectral radius of `A`, viewed as a
complex matrix, is less than one. -/
theorem isSchurStable_iff_spectralRadius_lt_one :
    A.IsSchurStable ↔ spectralRadius ℂ (A.map ((↑) : ℝ → ℂ)) < 1 := by
  rw [isSchurStable_iff, Complex.coe_algebraMap,
    TauCeti.spectralRadius_lt_iff_of_isCompact one_pos (finite_spectrum _).isCompact]
  simp [← ofReal_norm]

/-- A real matrix is Schur stable if and only if its powers tend to zero. -/
theorem isSchurStable_iff_isTopologicallyNilpotent :
    A.IsSchurStable ↔ IsTopologicallyNilpotent A := by
  rw [isSchurStable_iff_spectralRadius_lt_one,
    isTopologicallyNilpotent_iff_spectralRadius_map_lt_one]

/-- The powers of a Schur stable matrix tend to zero. -/
theorem IsSchurStable.isTopologicallyNilpotent (hA : A.IsSchurStable) :
    IsTopologicallyNilpotent A :=
  isSchurStable_iff_isTopologicallyNilpotent.mp hA

end Matrix
