/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Generator
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Native identity-cube calibration examples

The square, the three-cube and the four-cube have selected coordinate one. These are the actual
relative identity classes, read through the native comparison
and `singularHomologyCubeBoundaryPairIso`. The same formula works in characteristic two,
for matrix coefficients and in a larger common universe. No coefficient-transport comparison
between different universes is asserted.

The last examples fix the sign of the generators in the lowest dimensions: the positively oriented
simplices around the origin of `ℝ¹` and `ℝ²` have coordinate `+1` for the standard orientation, and
an increasing path through `0` is the positive local orientation of `ℝ`. These are the signs of
Milnor and Stasheff, *Characteristic Classes*, Section 9.
-/

public section

noncomputable section
open CategoryTheory TauCeti unitInterval
universe u
namespace TauCeti.Examples

/-- The integral identity square is the native relative generator. -/
theorem identitySquare_eq_selectedGenerator :
    (TopPair.singularCubicalHomologyIso ℤ (cubeBoundaryPair.{0} 2) 2).inv
      (((cubeBoundaryPair.{0} 2).cubicalChainComplex ℤ).homologyπ 2
        (cubeBoundaryPairCycle ℤ 1)) =
      (singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) 2).inv (1 : ℤ) :=
  singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle ℤ 1

/-- The integral three-cube has positive selected coordinate. -/
theorem identityThreeCube_selectedCoordinate :
    (singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) 3).hom
      ((TopPair.singularCubicalHomologyIso ℤ (cubeBoundaryPair.{0} 3) 3).inv
        (((cubeBoundaryPair.{0} 3).cubicalChainComplex ℤ).homologyπ 3
          (cubeBoundaryPairCycle ℤ 2))) = (1 : ℤ) := by
  simpa using singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle ℤ 2

/-- The integral four-cube has positive selected coordinate. -/
theorem identityFourCube_selectedCoordinate :
    (singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) 4).hom
      ((TopPair.singularCubicalHomologyIso ℤ (cubeBoundaryPair.{0} 4) 4).inv
        (((cubeBoundaryPair.{0} 4).cubicalChainComplex ℤ).homologyπ 4
          (cubeBoundaryPairCycle ℤ 3))) = (1 : ℤ) := by
  simpa using singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle ℤ 3

/-- In characteristic two the actual identity square has positive coordinate. -/
theorem identitySquare_zmodTwo_selectedCoordinate :
    (singularHomologyCubeBoundaryPairIso (ModuleCat.of (ZMod 2) (ZMod 2)) 2).hom
      ((TopPair.singularCubicalHomologyIso (ZMod 2) (cubeBoundaryPair.{0} 2) 2).inv
        (((cubeBoundaryPair.{0} 2).cubicalChainComplex (ZMod 2)).homologyπ 2
          (cubeBoundaryPairCycle (ZMod 2) 1))) = (1 : ZMod 2) := by
  simpa using singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle (ZMod 2) 1

/-- Matrix coefficients test the noncommutative ring statement on the actual square class. -/
theorem identitySquare_matrix_selectedCoordinate :
    (singularHomologyCubeBoundaryPairIso
      (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)) 2).hom
      ((TopPair.singularCubicalHomologyIso (Matrix (Fin 2) (Fin 2) ℤ) (cubeBoundaryPair.{0} 2)
        2).inv
        (((cubeBoundaryPair.{0} 2).cubicalChainComplex (Matrix (Fin 2) (Fin 2) ℤ)).homologyπ 2
          (cubeBoundaryPairCycle (Matrix (Fin 2) (Fin 2) ℤ) 1))) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  simpa using
    singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle (Matrix (Fin 2) (Fin 2) ℤ) 1

/-- The actual square formula holds in any common universe, without coefficient transport. -/
theorem identitySquare_selectedCoordinate (k : Type u) [Ring k] :
    (singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) 2).hom
      ((TopPair.singularCubicalHomologyIso k (cubeBoundaryPair.{u} 2) 2).inv
        (((cubeBoundaryPair.{u} 2).cubicalChainComplex k).homologyπ 2
          (cubeBoundaryPairCycle k 1))) = (1 : k) := by
  simpa using singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle k 1

/-- The affine map `y ↦ 2 y - 1` carries the positively ordered triangulation of the cube to the
generator selected by the standard orientation of `ℝᵐ⁺¹`, with no sign in any dimension. -/
theorem coordinateCube_eq_stdGenerator (k : Type u) [Ring k] (m : ℕ) :
    TopPair.singularHomologyMap (cubeBoundaryPairToComplZero.{u} (m + 1)) (ModuleCat.of k k) (m + 1)
        (coordinateCubeClass k m) = stdULiftGenerator k m := by
  rw [← singularHomologyCubeBoundaryPairIso_inv_apply_one k m]
  exact ConcreteCategory.congr_hom
    (singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero
      (ModuleCat.of k k) m) (1 : k)

/-- Dimension one: the increasing segment around the origin of `ℝ¹` has coordinate `+1`. -/
example : TopPair.singularHomologyMap (cubeBoundaryPairToComplZero.{0} 1) (ModuleCat.of ℤ ℤ) 1
    (coordinateCubeClass ℤ 0) = stdULiftGenerator ℤ 0 :=
  coordinateCube_eq_stdGenerator ℤ 0

/-- Dimension two: the positively oriented triangles around the origin of `ℝ²` have coordinate
`+1`. -/
example : TopPair.singularHomologyMap (cubeBoundaryPairToComplZero.{0} 2) (ModuleCat.of ℤ ℤ) 2
    (coordinateCubeClass ℤ 1) = stdULiftGenerator ℤ 1 :=
  coordinateCube_eq_stdGenerator ℤ 1

/-- The increasing path `t ↦ 2 t - 1` through `0`. -/
def increasingPath : C(I, ℝ) := ⟨fun t ↦ 2 * (t : ℝ) - 1, by fun_prop⟩

/-- The local orientation of `ℝ` at `0` selected by the orientation in which `1` is positive is the
class of the increasing path through `0`. -/
theorem coe_realLocalOrientation_zero_eq_increasingPath :
    (realLocalOrientation 0).val =
      (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) increasingPath
          (Set.mem_compl_singleton_iff.2 (by norm_num [increasingPath]))
          (Set.mem_compl_singleton_iff.2 (by norm_num [increasingPath]))) _ 1).hom (ULift.up 1) :=
  coe_realLocalOrientation_eq_pathPairHom increasingPath (by simp [increasingPath])
    (by simp [increasingPath])

end TauCeti.Examples
