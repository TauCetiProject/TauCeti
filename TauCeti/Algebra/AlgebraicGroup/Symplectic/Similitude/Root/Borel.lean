/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Borel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Tangent

/-!
# The maximal torus and the root subgroups in the Borel subgroup of `GSp₂ₘ`

The Borel subgroup of `GSp₂ₘ` contains the split maximal torus, over every commutative ring.

A root subgroup of `GSp₂ₘ` lies in the Borel subgroup `TauCeti.SymplecticSimilitude.borelHopfIdeal`
exactly when its root is positive for the base `TauCeti.SymplecticSimilitude.splitBase`, and
exactly then its root vector lies in the Lie algebra of the Borel subgroup. This holds over every
nonzero commutative ring, in characteristic two as well.

The two criteria for root subgroups reduce to `Sp₂ₘ`. The root subgroups of `GSp₂ₘ` factor through
`Sp₂ₘ`, where the Borel subgroup restricts to the stabilizer of the standard complete isotropic
flag.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `borelHopfIdeal_le_splitMaximalTorus_definingIdeal`: the split maximal torus lies in the Borel
  subgroup.
* `rootSubgroupCoordinateMap_eq_zero_of_mem_borelHopfIdeal`: the root subgroups of the positive
  roots lie in the Borel subgroup.
* `rootGroups_rootVector_mem_lieSubalgebra_borelHopfIdeal_iff`: the root vectors in the Lie algebra
  of the Borel subgroup.
* `forall_mem_borelHopfIdeal_rootSubgroupCoordinateMap_eq_zero_iff`: the root subgroups in the Borel
  subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1 and §24.6.
-/

public section

open CategoryTheory
open TauCeti.ConstantFormSimilitude (kernelInclusionCoordinateMap)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

namespace TauCeti.SymplecticSimilitude

universe u

/-- **The Borel subgroup of `GSp₂ₘ` contains the split maximal torus**, as an inclusion of defining
ideals. -/
theorem borelHopfIdeal_le_splitMaximalTorus_definingIdeal (R : Type u) [CommRing R] (m : ℕ) :
    borelHopfIdeal R m ≤ (splitMaximalTorus R m).definingIdeal := fun x hx ↦ by
  rw [SplitMaximalTorus.mem_definingIdeal, splitMaximalTorus_coordinateMap,
    splitTorusCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    diagonalTorusCoordinateMap_apply_eq_zero_of_mem_borelHopfIdeal R m hx, map_zero]

variable {R : Type u} [CommRing R] {m : ℕ} (root : RootSubgroupIndex m)

/-- If the root `α` is positive, then the root subgroup of `α` lies in the Borel subgroup. -/
theorem rootSubgroupCoordinateMap_eq_zero_of_mem_borelHopfIdeal
    (hroot : (splitBase.{u} m).IsPos root) {x : coordinateHopfAlgebra R m}
    (hx : x ∈ borelHopfIdeal R m) : (rootSubgroupCoordinateMap R root).hom x = 0 := by
  rw [splitBase_isPos_iff, gspBase_isPos_iff] at hroot
  have hx' := HopfIdeal.map_le_iff.mp
    (borelHopfIdeal_map_kernelInclusionCoordinateMap R m).le hx
  rw [rootSubgroupCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  exact Symplectic.IsotropicFlag.definingHopfIdeal_toIdeal_le_ker_rootSubgroupCoordinateMap R m
    root hroot (HopfIdeal.mem_toIdeal.mpr hx')

variable [Nontrivial R]

/-- **A root vector of `GSp₂ₘ` lies in the Lie algebra of the Borel subgroup exactly when its root
is positive.** The attribute is `simp↓` so that `simp` applies this before it expands the membership
by `TauCeti.HopfIdeal.mem_lieSubalgebra_iff`. -/
@[simp↓]
theorem rootGroups_rootVector_mem_lieSubalgebra_borelHopfIdeal_iff :
    (rootGroups R m).rootVector root ∈ (borelHopfIdeal R m).lieSubalgebra ↔
      (splitBase.{u} m).IsPos root := by
  rw [rootGroups_rootVector, ← derivationCompLieHom_apply, ← LieSubalgebra.mem_comap,
    ← HopfIdeal.lieSubalgebra_map, borelHopfIdeal_map_kernelInclusionCoordinateMap,
    Symplectic.IsotropicFlag.rootVector_mem_lieSubalgebra_iff, splitBase_isPos_iff,
    gspBase_isPos_iff]

/-- **A root subgroup of `GSp₂ₘ` lies in the Borel subgroup exactly when its root is positive.** -/
theorem forall_mem_borelHopfIdeal_rootSubgroupCoordinateMap_eq_zero_iff :
    (∀ x ∈ borelHopfIdeal R m, (rootSubgroupCoordinateMap R root).hom x = 0) ↔
      (splitBase.{u} m).IsPos root := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ rootSubgroupCoordinateMap_eq_zero_of_mem_borelHopfIdeal root h⟩
  exact (rootGroups_rootVector_mem_lieSubalgebra_borelHopfIdeal_iff root).mp <|
    (rootGroups R m).rootVector_mem_lieSubalgebra_of_forall_eq_zero <| by
      rwa [rootGroups_rootHom]

end TauCeti.SymplecticSimilitude
