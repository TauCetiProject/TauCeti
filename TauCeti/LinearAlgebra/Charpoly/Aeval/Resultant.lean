/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant

/-!
# Characteristic polynomials of polynomial evaluations

`LinearMap.charpoly_aeval_eq_resultant_of_basis` transports
`Matrix.charpoly_aeval_eq_resultant` along a finite basis. The basis-free formula
`LinearMap.charpoly_aeval_eq_resultant` yields `LinearMap.charpoly_aeval_eq_of_charpoly_eq`
for endomorphisms of finite free modules over the same commutative ring.
-/

public section

open Polynomial

namespace LinearMap

/-- For a finite basis `b`, the characteristic polynomial of `aeval f p` is a resultant
with degree bounds given by the size of `b` and an upper bound on `p.natDegree`. -/
theorem charpoly_aeval_eq_resultant_of_basis {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] [Fintype ι]
    (f : V →ₗ[R] V) (b : Module.Basis ι R V) (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) :
    (aeval f p).charpoly = (f.charpoly.map C).resultant (C X - p.map C) (Fintype.card ι) m := by
  classical
  have he : toMatrix b b (aeval f p) = aeval (toMatrix b b f) p :=
    (aeval_algHom_apply (toMatrixAlgEquiv b) f p).symm
  rw [← charpoly_toMatrix (aeval f p) b, he, Matrix.charpoly_aeval_eq_resultant _ _ hm,
    charpoly_toMatrix]

/-- On a finite free module over a commutative ring, the characteristic polynomial of
`aeval f p` is a resultant with degree bounds `f.charpoly.natDegree` and `m`, where
`p.natDegree ≤ m`. -/
theorem charpoly_aeval_eq_resultant {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (f : V →ₗ[R] V) (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) :
    (aeval f p).charpoly = (f.charpoly.map C).resultant (C X - p.map C) f.charpoly.natDegree m := by
  nontriviality R
  rw [f.charpoly_aeval_eq_resultant_of_basis (Module.finBasis R V) p hm,
    charpoly_natDegree, Fintype.card_fin]

/-- Endomorphisms `f` and `g` of finite free modules over the same commutative ring with
equal characteristic polynomials still have equal characteristic polynomials after
evaluating the same polynomial `p` in both. -/
theorem charpoly_aeval_eq_of_charpoly_eq {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (f : V →ₗ[R] V) {g : W →ₗ[R] W} (h : f.charpoly = g.charpoly) (p : R[X]) :
    (aeval f p).charpoly = (aeval g p).charpoly := by
  rw [f.charpoly_aeval_eq_resultant p le_rfl, g.charpoly_aeval_eq_resultant p le_rfl, h]

end LinearMap
