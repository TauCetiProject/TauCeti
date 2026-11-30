/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
public import TauCeti.RingTheory.AdjoinRoot.Basic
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
of the trace-to-coalgebra construction `LinearMap.frobeniusCoalgebra`. The trace also
commutes with coefficient maps and with the canonical base-change equivalence.
-/

public section

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Reversing the second power basis gives a unitriangular trace-pairing matrix.
In particular, its determinant is one even when the quotient has rank zero. -/
theorem det_lastCoeff_powerBasis_reverse (hg : g.Monic) :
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

/-- The last-coefficient trace commutes with every coefficient homomorphism.
No injectivity or flatness hypothesis is needed. -/
@[simp] theorem lastCoeff_map {S : Type*} [CommRing S] (f : R →+* S)
    (hg : g.Monic) (a : AdjoinRoot g) :
    lastCoeff (hg.map f) (map f g (g.map f) dvd_rfl a) = f (lastCoeff hg a) := by
  nontriviality S
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [map_mk, lastCoeff_mk, lastCoeff_mk, hg.natDegree_map f,
    ← Polynomial.map_modByMonic f hg, Polynomial.coeff_map]

open scoped TensorProduct

/-- Under the canonical base-change equivalence for polynomial quotients, the
coefficient-extraction functional is the scalar extension of the original one. -/
theorem lastCoeff_comp_algebraTensorAlgEquiv (S : Type*) [CommRing S] [Algebra R S]
    (hg : g.Monic) :
    (lastCoeff (hg.map (algebraMap R S))).comp (algebraTensorAlgEquiv S g).toLinearMap =
      Module.Dual.baseChange S (lastCoeff hg) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s a
  obtain ⟨p, rfl⟩ := mk_surjective a
  have hp := lastCoeff_map (algebraMap R S) hg (mk g p)
  simp only [map_mk, lastCoeff_mk] at hp
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul,
    algebraTensorAlgEquiv_one_tmul_mk, map_smul, lastCoeff_mk, hp]
  simp [Algebra.smul_def, mul_comm]

end AdjoinRoot
