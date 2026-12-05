/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Endomorphisms preserving a full lattice

Let `L` be a full `R`-lattice in a `K`-module `V`, and let `f` be a `K`-linear endomorphism of `V`
that restricts to an endomorphism `g` of `L`. In the `K`-basis of `V` extended from an `R`-basis
`b` of `L`, the matrix of `f` is the matrix of `g` in `b`, read in `K`
(`LinearMap.toMatrix_extendOfIsFullLattice`). Hence, when `L` is free, the characteristic
polynomial of `f` is that of `g`, read in `K`
(`LinearMap.charpoly_eq_map_charpoly_of_isFullLattice`), and over a domain `K` every eigenvalue
of `f` is integral over `R`
(`Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice`). The determinant has the same
property (`LinearMap.det_eq_algebraMap_det_of_isFullLattice`, in
`TauCeti.Algebra.Module.Lattice`).

For `R = ℤ` this is how a lattice stable under an operator makes its eigenvalues algebraic
integers, as in Deligne–Serre's lattice of weight-one modular forms.

## Main results

* `LinearMap.toMatrix_extendOfIsFullLattice`: an ambient endomorphism preserving a full lattice
  has, in an extended lattice basis, the matrix of its restriction.
* `LinearMap.charpoly_eq_map_charpoly_of_isFullLattice`: it has the characteristic polynomial of
  its restriction to a free full lattice.
* `Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice`: its eigenvalues are integral over the
  coefficient ring of the lattice.
-/

public section

open Module Polynomial

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

namespace LinearMap

/-- In the ambient basis extended from a basis `b` of a full lattice `L`, a `K`-linear endomorphism
`f` of the ambient space which restricts to an endomorphism `g` of `L` has the matrix of `g` in
`b`, read in `K`. -/
theorem toMatrix_extendOfIsFullLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule R V} [L.IsFullLattice K] (b : Basis ι R L) (f : V →ₗ[K] V) (g : L →ₗ[R] L)
    (h : ∀ x : L, f x = g x) :
    toMatrix (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) f =
      (toMatrix b b g).map (algebraMap R K) := by
  ext i j
  simp [toMatrix_apply, h]

/-- A `K`-linear endomorphism `f` of the ambient space which restricts to an endomorphism `g` of a
free full lattice `L` has the characteristic polynomial of `g`, read in `K`. -/
theorem charpoly_eq_map_charpoly_of_isFullLattice {L : Submodule R V} [L.IsFullLattice K]
    [Module.Free R L] [Module.Finite R L] [Module.Free K V] [Module.Finite K V] (f : V →ₗ[K] V)
    (g : L →ₗ[R] L) (h : ∀ x : L, f x = g x) :
    f.charpoly = g.charpoly.map (algebraMap R K) := by
  classical
  let b := Module.Free.chooseBasis R L
  rw [← f.charpoly_toMatrix (b.extendOfIsFullLattice K), toMatrix_extendOfIsFullLattice b f g h,
    Matrix.charpoly_map, g.charpoly_toMatrix b]

end LinearMap

/-- **Eigenvalues of an endomorphism preserving a lattice are integral.** If a `K`-linear
endomorphism `f` of the ambient space, over a domain `K`, restricts to an endomorphism `g` of a free
full lattice `L`, then every eigenvalue of `f` is a root of the monic polynomial `g.charpoly`, so is
integral over `R`. -/
theorem Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice [IsDomain K] {L : Submodule R V}
    [L.IsFullLattice K] [Module.Free R L] {f : Module.End K V} (g : Module.End R L)
    (h : ∀ x : L, f x = g x) {μ : K} (hμ : f.HasEigenvalue μ) : IsIntegral R μ := by
  have := Submodule.IsLattice.finite K L
  have := Module.Finite.of_isFullLattice (A := K) L
  have : Module.Free K V :=
    Module.Free.of_basis ((Module.Free.chooseBasis R L).extendOfIsFullLattice K)
  refine ⟨g.charpoly, g.charpoly_monic, ?_⟩
  rw [eval₂_eq_eval_map, ← LinearMap.charpoly_eq_map_charpoly_of_isFullLattice f g h]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp hμ
