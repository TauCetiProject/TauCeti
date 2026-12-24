/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Schur stability of real matrices

A real matrix is Schur stable if all its complex eigenvalues lie in the open unit disc.
Its spectrum over `ℂ` is finite, so this is equivalent to a spectral radius below one
(`Matrix.isSchurStable_iff_spectralRadius_lt_one`).
By `Matrix.isSchurStable_iff_isTopologicallyNilpotent`, it is also equivalent to convergence
of the powers of the matrix to zero.
Transposition preserves Schur stability (`Matrix.isSchurStable_transpose`).

A Schur stable matrix `A` has `1 - A` invertible (`Matrix.IsSchurStable.isUnit_one_sub`), and in
the `L²` operator norm its powers decay geometrically
(`Matrix.IsSchurStable.exists_norm_pow_le_mul_pow`). For a real `η`, the step matrix `1 - η • A`
is Schur stable exactly when `‖1 - η μ‖ < 1` for every complex eigenvalue `μ` of `A`
(`Matrix.isSchurStable_one_sub_smul_iff`); when it is, `A` is invertible
(`Matrix.isUnit_of_isSchurStable_one_sub_smul`).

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

/-- One is not an eigenvalue of a Schur stable matrix, so `1 - A` is invertible. -/
theorem IsSchurStable.isUnit_one_sub (hA : A.IsSchurStable) : IsUnit (1 - A) := by
  have h1 : (1 : ℂ) ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := fun h ↦ by
    simpa using hA.norm_lt_one h
  rw [spectrum.notMem_iff, map_one] at h1
  rw [← isUnit_map_ofReal_iff]
  simpa [Matrix.map_sub, Complex.coe_algebraMap] using h1

/-- If the step matrix `1 - η • A` is Schur stable, then `A` is invertible: `η • A` is
`1 - (1 - η • A)`. -/
theorem isUnit_of_isSchurStable_one_sub_smul {η : ℝ} (h : (1 - η • A).IsSchurStable) :
    IsUnit A := by
  have hu := h.isUnit_one_sub
  rw [sub_sub_cancel, isUnit_iff_isUnit_det, det_smul] at hu
  exact (isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_right hu)

/-- For a real `η`, the step matrix `1 - η • A` is Schur stable exactly when `‖1 - η μ‖ < 1` for
every complex eigenvalue `μ` of `A`: the complex eigenvalues of `1 - η • A` are the numbers
`1 - η μ`. -/
theorem isSchurStable_one_sub_smul_iff {η : ℝ} :
    (1 - η • A).IsSchurStable ↔
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [isSchurStable_iff, spectrum.of_subsingleton]
  have hmap : (1 - η • A).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix n n ℂ) 1 - (η : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [isSchurStable_iff, hmap, ← spectrum.singleton_sub_eq,
    spectrum.smul_eq_smul _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  simp [Set.mem_smul_set]

open scoped Matrix.Norms.L2Operator in
/-- In the `L²` operator norm, the powers of a Schur stable matrix decay geometrically: there are
`C > 0` and `0 ≤ r < 1` with `‖A ^ k‖ ≤ C * r ^ k` for every `k`. -/
theorem IsSchurStable.exists_norm_pow_le_mul_pow (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k := by
  have hg : gelfandRadius A < 1 :=
    TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp hA.isTopologicallyNilpotent
  obtain ⟨C, hC, hb⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt A (r := (gelfandRadius A + 1) / 2) (by linarith)
  exact ⟨C, hC, _, by linarith [gelfandRadius_nonneg A], by linarith, hb⟩

end Matrix
