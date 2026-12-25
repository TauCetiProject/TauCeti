/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Base change of special linear matrices into the general linear group

For an `R`-algebra `S`, the image in `GL(n, S)` of `g ∈ SL(n, R)` is also the image of its base
change `map (algebraMap R S) g ∈ SL(n, S)` (`Matrix.SpecialLinearGroup.mapGL_map_algebraMap`).
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The scalar extension of a special linear matrix over the same ring is its general linear
image. -/
theorem mapGL_self_eq_toGL {n A : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] (g : SpecialLinearGroup n A) :
    Matrix.SpecialLinearGroup.mapGL A g = Matrix.SpecialLinearGroup.toGL g := by
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Algebra R S]

/-- The base change of `g ∈ SL(n, R)` to `SL(n, S)` has the image of `g` in `GL(n, S)`. -/
theorem mapGL_map_algebraMap (g : SpecialLinearGroup n R) :
    mapGL S (map (algebraMap R S) g) = mapGL S g := by
  ext i j
  simp [mapGL_coe_matrix]

end Matrix.SpecialLinearGroup
