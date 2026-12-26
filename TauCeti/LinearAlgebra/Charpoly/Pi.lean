/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Pi

/-!
# The characteristic polynomial of a coordinatewise endomorphism

A family of endomorphisms `fᵢ` of free modules of finite rank `Mᵢ`, indexed by a finite type,
acts coordinatewise on the product `∀ i, Mᵢ` (`LinearMap.piMap`). Its characteristic polynomial is
the product of the characteristic polynomials of the `fᵢ`. In the product basis its matrix is the
block-diagonal matrix `Matrix.blockDiagonal'` of the matrices of the `fᵢ`
(`LinearMap.toMatrix_piMap`), whose characteristic polynomial is the product of those of its blocks
(`Matrix.charpoly_blockDiagonal'`). This extends Mathlib's `LinearMap.charpoly_prodMap` from two
factors to finitely many. In particular, multiplication by an element of a finite product of
algebras acts coordinatewise, so its characteristic polynomial is the product of those of
multiplication by the coordinates.

## Main results

* `LinearMap.charpoly_piMap`: the characteristic polynomial of `LinearMap.piMap f` is
  `∏ i, (f i).charpoly`.
* `LinearMap.aroots_charpoly_piMap`: its roots are those of the `(f i).charpoly` together.
* `Algebra.charpoly_lmul_pi`: the characteristic polynomial of multiplication by `x` on
  `∀ i, A i` is `∏ i, (Algebra.lmul R (A i) (x i)).charpoly`.
-/

public section

namespace LinearMap

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
  [∀ i, Module.Finite R (M i)]

/-- The characteristic polynomial of an endomorphism of a finite product of free modules of finite
rank acting coordinatewise is the product of the characteristic polynomials of its coordinates. -/
@[simp]
theorem charpoly_piMap (f : ∀ i, Module.End R (M i)) :
    (piMap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← charpoly_toMatrix _ (Pi.basis b), toMatrix_piMap b b, Matrix.charpoly_blockDiagonal']
  simp only [charpoly_toMatrix]

/-- The roots, in a domain `S`, of the characteristic polynomial of an endomorphism acting
coordinatewise on a finite product are those of the characteristic polynomials of its coordinates
together, with multiplicity. -/
theorem aroots_charpoly_piMap (S : Type*) [CommRing S] [IsDomain S] [Algebra R S]
    (f : ∀ i, Module.End R (M i)) :
    (piMap f).charpoly.aroots S = ∑ i, (f i).charpoly.aroots S := by
  rw [charpoly_piMap, Polynomial.aroots_def, Polynomial.map_prod, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((f i).charpoly_monic.map _).ne_zero)]
  -- A finite sum of multisets is by definition the `Multiset.bind` over the index set.
  rfl

end LinearMap

namespace Algebra

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Ring (A i)]
  [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]

/-- Multiplication by `x` on a finite product of algebras that are free of finite rank has as
characteristic polynomial the product of the characteristic polynomials of multiplication by the
coordinates of `x`. -/
theorem charpoly_lmul_pi (x : ∀ i, A i) :
    (lmul R (∀ i, A i) x).charpoly = ∏ i, (lmul R (A i) (x i)).charpoly := by
  rw [lmul_pi, LinearMap.charpoly_piMap]

end Algebra
