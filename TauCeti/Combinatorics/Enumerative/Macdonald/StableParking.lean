/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macdonald.CompositionalParking
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Basic

/-!
# The parking symmetric function

The parking polynomials of size `n` in the alphabets `Fin m` are symmetric, homogeneous of degree
`n`, and compatible under setting the last variable to zero. They are therefore the finite-alphabet
projections of a single symmetric function of degree `n`, constructed here. It is the
combinatorial side of the shuffle theorem, whose other side is a diagonal operator applied to a
symmetric function.

The same holds for the compositional parking polynomial of each composition `α` of `n`, which keeps
only the Dyck paths with touch composition `α`. The resulting symmetric functions `D_α` are the
combinatorial side of the compositional shuffle theorem, and their sum over `α` is the parking
symmetric function.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.2.
* J. Haglund, M. Haiman, N. Loehr, J. B. Remmel and A. Ulyanov, *A combinatorial formula for
  the character of the diagonal coinvariants*, arXiv:math/0310424.
* J. Haglund, J. Morse and M. Zabrocki, *A compositional shuffle conjecture specifying touch points
  of the Dyck path*, arXiv:1008.0828v2.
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

/-- The compositional parking symmetric function `D_α` of a composition `α` of `n`: the sum of
`t ^ area * q ^ dinv` times the monomial of the word, over the Dyck paths with touch composition `α`
and their parking words, as a symmetric function of degree `n`. -/
def compositionalParkingSymmetricFunction {n : ℕ} (α : Composition n) :
    stableSymmetricSubmodule Coefficients n :=
  ⟨fun m ↦ ⟨compositionalParkingPolynomial α m, mem_symmetricHomogeneousSubmodule.mpr
    ⟨compositionalParkingPolynomial_isSymmetric α m,
      compositionalParkingPolynomial_isHomogeneous α m⟩⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_compositionalParkingPolynomial α)⟩

/-- The projection of a compositional parking symmetric function to `m` variables is the
compositional parking polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_compositionalParkingSymmetricFunction {n : ℕ} (α : Composition n)
    (m : ℕ) :
    (stableSymmetricProj Coefficients n m (compositionalParkingSymmetricFunction α) :
      ParkingPoly m) = compositionalParkingPolynomial α m := by
  rw [compositionalParkingSymmetricFunction, stableSymmetricProj_mk]

/-- The compositional parking symmetric functions of the compositions of `n` sum to the parking
symmetric function of size `n`. -/
@[simp]
theorem sum_compositionalParkingSymmetricFunction (n : ℕ) :
    ∑ α : Composition n, compositionalParkingSymmetricFunction α = parkingSymmetricFunction n :=
  stableSymmetricSubmodule_ext fun m ↦ Subtype.ext <| by
    simp [← sum_compositionalParkingPolynomial]

end

end TauCeti.MacdonaldParkingFunctions
