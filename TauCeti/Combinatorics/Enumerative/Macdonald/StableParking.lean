/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macdonald.ParkingPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Basic

/-!
# The parking symmetric function

The parking polynomials of size `n` in the alphabets `Fin m` are symmetric, homogeneous of degree
`n`, and compatible under setting the last variable to zero. They are therefore the finite-alphabet
projections of a single symmetric function of degree `n`, constructed here. It is the
combinatorial side of the shuffle theorem, whose other side is a diagonal operator applied to a
symmetric function.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.2.
* J. Haglund, M. Haiman, N. Loehr, J. B. Remmel and A. Ulyanov, *A combinatorial formula for
  the character of the diagonal coinvariants*, arXiv:math/0310424.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

/-- The parking symmetric function of size `n`: the sum of `t ^ area * q ^ dinv` times the monomial
of the word, over all Dyck paths of size `n` and their parking words, as a symmetric function of
degree `n`. -/
def parkingSymmetricFunction (n : ℕ) : stableSymmetricSubmodule Coefficients n :=
  ⟨fun m ↦ ⟨parkingPolynomial n m, mem_symmetricHomogeneousSubmodule.mpr
    ⟨parkingPolynomial_isSymmetric n m, parkingPolynomial_isHomogeneous n m⟩⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_parkingPolynomial n)⟩

/-- The projection of the parking symmetric function to `m` variables is the parking polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_parkingSymmetricFunction (n m : ℕ) :
    (stableSymmetricProj Coefficients n m (parkingSymmetricFunction n) : ParkingPoly m) =
      parkingPolynomial n m := by
  rw [parkingSymmetricFunction, stableSymmetricProj_mk]

end

end TauCeti.MacdonaldParkingFunctions
