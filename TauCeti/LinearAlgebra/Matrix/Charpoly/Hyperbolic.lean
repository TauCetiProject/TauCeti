/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Matrices with no eigenvalue on the unit circle

A square matrix `A` over a commutative ring `R` with an algebra map to `ℂ` is *hyperbolic* in the
sense of linear dynamics when none of its complex eigenvalues, the roots in `ℂ` of its
characteristic polynomial, has modulus `1`. For an integer matrix this says that the toral
endomorphism of `A` has no neutral (modulus-one) direction: every iterate has finitely many fixed
points, and their number grows like the exponential of the logarithmic Mahler measure of the
characteristic polynomial. When moreover `det A = ± 1`, the points homoclinic to `0` form a group
isomorphic to `ℤ^ι`.

Mathlib's `Matrix.IsHyperbolic` is a different notion, a `2 × 2` matrix of positive discriminant
(the hyperbolic elements of `GL(2)` acting on the upper half-plane): the swap matrix
`!![0, 1; 1, 0]` has eigenvalues `± 1` and positive discriminant. So the predicate here is called
`Matrix.IsSpectrallyHyperbolic`.

The condition depends only on the characteristic roots, so it is unchanged by passing to the image
of `A` in an intermediate algebra (`Matrix.isSpectrallyHyperbolic_map`), in particular from an
integer matrix to its real matrix (`Matrix.isSpectrallyHyperbolic_map_intCast`). The
characteristic roots of `A ^ m` are the `m`-th powers of those of `A`, so positive powers of a
hyperbolic matrix are hyperbolic (`Matrix.IsSpectrallyHyperbolic.pow`), and `1` is not an
eigenvalue of any of them: `det (1 - A ^ m) ≠ 0` for `m ≠ 0`
(`Matrix.IsSpectrallyHyperbolic.det_one_sub_pow_ne_zero`).

## Main definitions

* `Matrix.IsSpectrallyHyperbolic`: no complex characteristic root of `A` has modulus `1`.

## Main results

* `Matrix.isSpectrallyHyperbolic_iff_mulVecLin`: the condition for the linear map `A.mulVecLin`.
* `Matrix.isSpectrallyHyperbolic_map`, `Matrix.isSpectrallyHyperbolic_map_intCast`: the condition
  is invariant under base change along an intermediate algebra.
* `Matrix.IsSpectrallyHyperbolic.pow`: positive powers of a hyperbolic matrix are hyperbolic.
* `Matrix.IsSpectrallyHyperbolic.det_one_sub_pow_ne_zero`: `det (1 - A ^ m) ≠ 0` for `m ≠ 0`.
-/

public section

open Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Algebra R ℂ]

/-- A square matrix `A` over a commutative ring `R` with an algebra map `R → ℂ` is **spectrally
hyperbolic** when no complex eigenvalue of `A`, that is no root in `ℂ` of its characteristic
polynomial, has modulus `1`. An eigenvalue `0` is allowed, so a spectrally hyperbolic matrix may
be singular. This is the hyperbolicity of linear dynamics, not Mathlib's `Matrix.IsHyperbolic`
for `2 × 2` matrices of positive discriminant. -/
def IsSpectrallyHyperbolic (A : Matrix n n R) : Prop :=
  ∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1

/-- Unfolding `Matrix.IsSpectrallyHyperbolic`: no complex characteristic root of `A` has
modulus `1`. -/
theorem isSpectrallyHyperbolic_iff {A : Matrix n n R} :
    A.IsSpectrallyHyperbolic ↔ ∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1 :=
  Iff.rfl

/-- A complex eigenvalue of a spectrally hyperbolic matrix does not have modulus `1`. -/
theorem IsSpectrallyHyperbolic.norm_ne_one {A : Matrix n n R} (hA : A.IsSpectrallyHyperbolic)
    {z : ℂ} (hz : z ∈ A.charpoly.aroots ℂ) : ‖z‖ ≠ 1 :=
  hA z hz

/-- Spectral hyperbolicity of `A`, stated for the characteristic polynomial of the linear map
`A.mulVecLin`, the form taken by hyperbolicity hypotheses on linear endomorphisms. -/
theorem isSpectrallyHyperbolic_iff_mulVecLin {A : Matrix n n R} :
    A.IsSpectrallyHyperbolic ↔ ∀ z ∈ A.mulVecLin.charpoly.aroots ℂ, ‖z‖ ≠ 1 := by
  rw [isSpectrallyHyperbolic_iff, charpoly_mulVecLin]

/-- Spectral hyperbolicity is invariant under base change along an intermediate algebra `S`. -/
@[simp]
theorem isSpectrallyHyperbolic_map {S : Type*} [CommRing S] [Algebra R S] [Algebra S ℂ]
    [IsScalarTower R S ℂ] {A : Matrix n n R} :
    (A.map (algebraMap R S)).IsSpectrallyHyperbolic ↔ A.IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff, isSpectrallyHyperbolic_iff, aroots_charpoly_map]

/-- An integer matrix is spectrally hyperbolic exactly when its image in any commutative ring `S`
with an algebra map `S → ℂ`, for instance its real matrix, is. -/
@[simp]
theorem isSpectrallyHyperbolic_map_intCast {S : Type*} [CommRing S] [Algebra S ℂ]
    {A : Matrix n n ℤ} :
    (A.map (Int.cast : ℤ → S)).IsSpectrallyHyperbolic ↔ A.IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff, isSpectrallyHyperbolic_iff, aroots_charpoly_map_intCast]

/-- Positive powers of a spectrally hyperbolic matrix are spectrally hyperbolic: the eigenvalues
of `A ^ m` are the `λ ^ m`, and `‖λ ^ m‖ = ‖λ‖ ^ m ≠ 1` when `‖λ‖ ≠ 1` and `m ≠ 0`. -/
theorem IsSpectrallyHyperbolic.pow {A : Matrix n n R} (hA : A.IsSpectrallyHyperbolic) {m : ℕ}
    (hm : m ≠ 0) : (A ^ m).IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff, aroots_charpoly_pow _ (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff]
  intro z hz h
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg z) hm] at h
  exact hA.norm_ne_one hz h

/-- If `A` is spectrally hyperbolic, then `1` is not an eigenvalue of `A ^ m` for `m ≠ 0`:
`det (1 - A ^ m) ≠ 0`. -/
theorem IsSpectrallyHyperbolic.det_one_sub_pow_ne_zero {A : Matrix n n R}
    (hA : A.IsSpectrallyHyperbolic) {m : ℕ} (hm : m ≠ 0) : (1 - A ^ m).det ≠ 0 := fun h ↦ by
  -- Otherwise `1` is a characteristic root of `A ^ m`, of modulus `1`.
  refine (hA.pow hm).norm_ne_one (z := 1) ?_ norm_one
  rw [mem_aroots', ← map_one (algebraMap R ℂ), aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_charpoly, scalar_apply, diagonal_one, h, map_zero]
  exact ⟨((charpoly_monic _).map _).ne_zero, rfl⟩

end Matrix
