/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Character
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Determinant
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl

/-!
# The absolute root datum of the general linear group

Let `k` be a field. The absolute root datum of `GL_{n+1}` for its diagonal torus has weight lattice
`ℤ^{n+1}`, the characters of the diagonal torus, and roots `e_i - e_j` for `i ≠ j`; its base
consists of the roots `e_i - e_{i+1}`. The absolute Galois group acts trivially.

The dual root datum is isomorphic to the root datum itself, compatibly with the bases, by
`TauCeti.GeneralLinear.diagonalRootDatumEquivFlip`. The group `GL_0` is trivial, and is covered by
`TauCeti.AbsoluteRootData.ofTorus`.

## Main definitions

* `TauCeti.GeneralLinear.absoluteRootData`: the absolute root datum of `GL_{n+1}`.

## Main results

* `TauCeti.GeneralLinear.galoisAction_absoluteRootData`: the Galois action is trivial.
* `TauCeti.GeneralLinear.characterWeight_absoluteRootData_determinantGroupLike`: the weight of the
  determinant is `(1, …, 1)`.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Example 21.2.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k]

/-- **The absolute root datum of `GL_{n+1}`** over a field, for the diagonal torus, with the
standard base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData (n : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (DiagonalRootIndex.{u} (n + 1)) (ULift.{u} (Fin (n + 1)) →₀ ℤ)
      (ULift.{u} (Fin (n + 1)) → ℤ) :=
  .ofSplit (by
      rw [← finiteTypeCoordinateHopfAlgebra_eq_of]
      exact reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k (n + 1))
    (splitMaximalTorus k (n + 1)) (diagonalRootDatum (n + 1)) (diagonalRootBase n)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ (rootGroups k (n + 1)).exists_mem_weylGroup_reflection p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torus = (splitMaximalTorus k (n + 1)).definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).rootDatum = diagonalRootDatum (n + 1) :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).base = diagonalRootBase n :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the diagonal torus over the algebraic closure are identified with the weight
lattice by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).characterEquiv =
      (splitMaximalTorus k (n + 1)).characterEquiv
        (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- **The absolute Galois group acts trivially on the based root datum of `GL_{n+1}`.** -/
@[simp]
theorem galoisAction_absoluteRootData (n : ℕ) : (absoluteRootData k n).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData (n : ℕ) : (absoluteRootData k n).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

/-- **The weight of the determinant of `GL_{n+1}`** is the character `(1, …, 1)` of the diagonal
torus. -/
@[simp]
theorem characterWeight_absoluteRootData_determinantGroupLike (n : ℕ) :
    (absoluteRootData k n).characterWeight (.ofMul (determinantGroupLike k (n + 1))) =
      Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
  rw [absoluteRootData, AbsoluteRootData.characterWeight_ofSplit_eq_iff,
    splitMaximalTorus_coordinateMap, toMul_ofMul, ← BialgHom.val_mapGroupLike,
    ← SplitTorus.weightCharacter_def]
  exact diagonalTorusCoordinateMap_determinantGroupLike k (n + 1)

end TauCeti.GeneralLinear
