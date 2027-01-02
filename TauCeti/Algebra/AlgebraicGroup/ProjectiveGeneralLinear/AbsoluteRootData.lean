/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.RootSpace
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.RootSubgroup.RootGroups
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl

/-!
# The absolute root datum of the projective general linear group

Let `k` be a field. The absolute root datum of `PGL_{r+1}` for its diagonal torus is the diagonal
root datum of type `A_r`, whose weight lattice `ℤʳ` is the root lattice and has the simple roots as
coordinates, with its standard base. The absolute Galois group acts trivially.

The dual root datum is isomorphic to the root datum of `SL_{r+1}`, compatibly with the bases, by
`TauCeti.ProjectiveGeneralLinear.diagonalRootDatumEquivSLFlip`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.absoluteRootData`: the absolute root datum of `PGL_{r+1}`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.galoisAction_absoluteRootData`: the Galois action is trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Example 21.2.
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable (k : Type u) [Field k]

/-- **The absolute root datum of `PGL_{r+1}`** over a field, for the diagonal torus, with the
standard base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData (r : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra (r + 1) k))
      (SplitTorus.CoordinateRootIndex (Fin (r + 1))) (ULift.{u} (Fin r) →₀ ℤ)
      (ULift.{u} (Fin r) → ℤ) :=
  .ofSplit (by exact reductiveCommHopfAlgProperty_coordinateHopfAlgebra (r + 1) k)
    (splitMaximalTorus r k) (diagonalRootDatum r) (diagonalRootBase r)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ (rootGroups r k).exists_mem_weylGroup_reflection p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).torus = (splitMaximalTorus r k).definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).rootDatum = diagonalRootDatum r :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).base = diagonalRootBase r :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the diagonal torus over the algebraic closure are identified with the weight
lattice by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).characterEquiv =
      (splitMaximalTorus r k).characterEquiv
        (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra (r + 1) k)) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- **The absolute Galois group acts trivially on the based root datum of `PGL_{r+1}`.** -/
@[simp]
theorem galoisAction_absoluteRootData (r : ℕ) : (absoluteRootData k r).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData (r : ℕ) : (absoluteRootData k r).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

end TauCeti.ProjectiveGeneralLinear
