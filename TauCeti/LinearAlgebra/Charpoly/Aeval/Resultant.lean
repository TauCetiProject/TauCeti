/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant

/-!
# Characteristic polynomials of polynomial evaluations

`LinearMap.charpoly_aeval_eq_of_charpoly_eq` uses the matrix resultant formula to show
that the characteristic polynomial of a polynomial in an endomorphism depends only on
the original characteristic polynomial.
-/

public section

open Module Polynomial

namespace LinearMap

/-- Endomorphisms `f` and `g` with the same characteristic polynomial have the same
characteristic polynomial after evaluating any polynomial `p` in them. -/
theorem charpoly_aeval_eq_of_charpoly_eq {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    {f : End R V} {g : End R W} (h : f.charpoly = g.charpoly) (p : R[X]) :
    (aeval f p).charpoly = (aeval g p).charpoly := by
  classical
  nontriviality R
  have hdim : finrank R V = finrank R W := by
    simpa only [charpoly_natDegree] using congrArg Polynomial.natDegree h
  let b := Module.finBasis R V
  let c := Module.finBasisOfFinrankEq R W hdim.symm
  have hf : toMatrix b b (aeval f p) = aeval (toMatrix b b f) p :=
    (aeval_algHom_apply (toMatrixAlgEquiv b) f p).symm
  have hg : toMatrix c c (aeval g p) = aeval (toMatrix c c g) p :=
    (aeval_algHom_apply (toMatrixAlgEquiv c) g p).symm
  rw [← charpoly_toMatrix (aeval f p) b, ← charpoly_toMatrix (aeval g p) c, hf, hg]
  rw [Matrix.charpoly_aeval_eq_resultant _ _ le_rfl,
    Matrix.charpoly_aeval_eq_resultant _ _ le_rfl, charpoly_toMatrix, charpoly_toMatrix, h]

end LinearMap
