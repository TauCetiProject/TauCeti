/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.LinearAlgebra.Matrix.Antitriangular

/-!
# The signature of the triangular Hankel block of a polynomial

The Hankel matrix `(q_{i+j+1})_{i,j<d}` of a polynomial `q` of degree `d` is the matrix of the
Bézoutian `(q(X) - q(Y)) / (X - Y)` of `q` and `1`. It is the block that the Euclidean step adds
to a Bézout matrix. Its entries below the antidiagonal vanish and its antidiagonal entries are all
the leading coefficient of `q`, so by the inertia of antitriangular matrices
(`Matrix.signature_of_antitriangular`) its signature is `sign (lc q)` for odd `d` and `0` for even
`d`.

## Main results

* `Polynomial.signature_hankelMatrix_coeff_succ`: the signature of the Hankel matrix
  `(q_{i+j+1})_{i,j<deg q}` of a polynomial `q`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), Lemma 9.5.
-/

public section

open TauCeti

namespace Polynomial

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The signature of the Hankel matrix of a polynomial.** For `q` of degree `d`, the Hankel
matrix `(q_{i+j+1})_{i,j<d}`, the matrix of `(q(X) - q(Y)) / (X - Y)`, has signature
`sign (lc q)` when `d` is odd and `0` when `d` is even. -/
@[simp]
theorem signature_hankelMatrix_coeff_succ (q : 𝕜[X]) :
    (hankelMatrix (fun k ↦ q.coeff (k + 1)) q.natDegree).signature =
      if Even q.natDegree then 0 else (SignType.sign q.leadingCoeff : ℤ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using Matrix.signature_of_isEmpty _
  refine Matrix.signature_of_antitriangular (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    (leadingCoeff_ne_zero.2 hq)
  · rw [hankelMatrix_apply]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [hankelMatrix_apply, leadingCoeff]
    exact congrArg q.coeff hij

end Polynomial
