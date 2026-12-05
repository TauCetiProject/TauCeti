/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Neg
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# Sign change of parabolic Hecke sums

Changing the signs of the parameter and the weight transports a parabolic weighted sum
exactly, without a quantum-factorial denominator. In particular the row and column sums
used in integral Young polytabloids retain their respective roles.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The parameter sign change negates the weight of every parabolic sum. -/
@[simp]
theorem negEquiv_parabolicEigenSum {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)] (a : R) :
    negEquiv R q n (parabolicEigenSum (q := q) cs J a) =
      parabolicEigenSum (q := -q) cs J (-a) := by
  classical
  let := Fintype.ofFinite (cs.parabolic J)
  simp only [parabolicEigenSum_eq_sum, map_sum, map_smul, negEquiv_Tw,
    smul_smul, ← mul_pow, mul_neg_one]

end TauCeti.TypeAHeckeAlgebra
