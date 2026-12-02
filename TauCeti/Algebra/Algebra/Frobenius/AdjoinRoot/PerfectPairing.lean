/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Perfect coefficient-extraction pairings on monic polynomial quotients

For a monic polynomial `g` over any commutative ring, extracting the last coefficient
of the remainder gives a perfect trace pairing on `AdjoinRoot g`. In the power basis
and the reversed power basis its matrix is lower triangular with diagonal entries one.
This supplies the perfectness needed to reconstruct the Frobenius coalgebra, including
over the integers and over rings with zero divisors. Nondegeneracy alone would not suffice.

The trace is the existing `AdjoinRoot.lastCoeff` from
`TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic`. Its perfectness supplies the hypothesis
of the trace-to-coalgebra construction `LinearMap.frobeniusCoalgebra`. Its compatibility
with coefficient maps and base change is proved in the same basic module.
-/

public section

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Reversing the second power basis gives a unitriangular trace-pairing matrix.
In particular, its determinant is one even when the quotient has rank zero. -/
private theorem det_lastCoeff_powerBasis_reverse (hg : g.Monic) :
    (LinearMap.toMatrix₂ (powerBasisAux' hg)
      ((powerBasisAux' hg).reindex (Fin.revPerm : Equiv.Perm (Fin g.natDegree)))
      ((LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg))).det = 1 := by
  have hpow (i : Fin g.natDegree) : powerBasisAux' hg i = root g ^ (i : ℕ) :=
    (powerBasis' hg).basis_eq_pow i
  let M : Matrix (Fin g.natDegree) (Fin g.natDegree) R := LinearMap.toMatrix₂ (powerBasisAux' hg)
    ((powerBasisAux' hg).reindex (Fin.revPerm : Equiv.Perm (Fin g.natDegree)))
    ((LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg))
  have hm (i j : Fin g.natDegree) : M i j =
      lastCoeff hg (root g ^ (i : ℕ) * root g ^ (j.rev : ℕ)) := by
    simp [M, LinearMap.toMatrix₂_apply, Module.Basis.reindex_apply, hpow]
  have htri : M.IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hs : (i : ℕ) + (j.rev : ℕ) + 1 < g.natDegree := by
      rw [Fin.val_rev]
      omega
    rw [hm, ← pow_add, lastCoeff_root_pow hg (by omega), ite_eq_right (by omega)]
  have hdiag (i : Fin g.natDegree) : M i i = 1 := by
    have hs : (i : ℕ) + (i.rev : ℕ) + 1 = g.natDegree := by
      rw [Fin.val_rev]
      omega
    rw [hm, ← pow_add, lastCoeff_root_pow hg (by omega), ite_eq_left hs]
  exact (Matrix.det_of_isLowerTriangular M htri).trans (by simp [hdiag])

/-- Coefficient extraction on a monic polynomial quotient is a perfect pairing over
every commutative ring, with no field or separability hypothesis. -/
instance isPerfPair_lastCoeff (hg : g.Monic) :
    ((LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg)).IsPerfPair :=
  (powerBasisAux' hg).isPerfPair_of_isUnit_det
    ((powerBasisAux' hg).reindex (Fin.revPerm : Equiv.Perm (Fin g.natDegree))) _
    (by rw [det_lastCoeff_powerBasis_reverse]; exact isUnit_one)

end AdjoinRoot
