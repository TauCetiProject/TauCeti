/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.IsIntegral

/-!
# The trace of an integral matrix is integral

Let `A` be a commutative `R`-algebra. A square matrix `M` over `A` that is integral over `R`, in the
`R`-algebra of matrices, has a trace integral over `R`, because up to sign the trace is a
coefficient of the characteristic polynomial. If `A` is a field, each root of the characteristic
polynomial lies in the spectrum, so the spectral mapping inclusion makes it a root of any monic
polynomial over `R` killing `M`; hence the roots are integral over `R` too.

Over an integrally closed `R` with fraction field `A` this places the trace in `R`, which is how
traces of integral elements of a noncommutative finite-dimensional algebra are controlled.

## Main results

* `Matrix.aeval_eq_zero_of_isRoot_charpoly`: a polynomial over `R` killing a matrix over a field
  vanishes at the roots of its characteristic polynomial.
* `Matrix.isIntegral_of_isRoot_charpoly`: the roots of the characteristic polynomial of a matrix
  integral over `R` are integral over `R`.
* `Matrix.isIntegral_trace`: the trace of a matrix over a commutative ring which is integral over
  `R` is integral over `R`.
-/

public section

open Polynomial

namespace Matrix

variable {R k n : Type*} [CommRing R] [Field k] [Algebra R k] [Fintype n] [DecidableEq n]

/-- Every polynomial over `R` killing a matrix over a field vanishes at the roots of the
characteristic polynomial of the matrix, since these lie in its spectrum. -/
theorem aeval_eq_zero_of_isRoot_charpoly {M : Matrix n n k} {p : R[X]} (hp : aeval M p = 0) {μ : k}
    (hμ : M.charpoly.IsRoot μ) : aeval μ p = 0 := by
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hμ
  have hσ : (p.map (algebraMap R k)).eval μ ∈ spectrum k (aeval M (p.map (algebraMap R k))) :=
    spectrum.subset_polynomial_aeval M _ ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hμ, rfl⟩
  rwa [aeval_map_algebraMap, hp, spectrum.zero_eq, Set.mem_singleton_iff,
    eval_map_algebraMap] at hσ

/-- Every root of the characteristic polynomial of a matrix integral over `R` is integral over `R`.
-/
theorem isIntegral_of_isRoot_charpoly {M : Matrix n n k}
    (hM : IsIntegral R M) {μ : k} (hμ : M.charpoly.IsRoot μ) : IsIntegral R μ := by
  obtain ⟨p, hpm, hp⟩ := hM
  exact ⟨p, hpm, aeval_eq_zero_of_isRoot_charpoly hp hμ⟩

/-- **The trace of an integral matrix is integral.** If a square matrix `M` over a commutative ring
`A` is integral over `R`, then so is its trace. -/
theorem isIntegral_trace {A : Type*} [CommRing A] [Algebra R A] {M : Matrix n n A}
    (hM : IsIntegral R M) : IsIntegral R M.trace := by
  cases isEmpty_or_nonempty n
  · simpa using isIntegral_zero
  · rw [trace_eq_neg_charpoly_coeff]
    exact (M.isIntegral_charpoly_coeff hM _).neg

end Matrix
