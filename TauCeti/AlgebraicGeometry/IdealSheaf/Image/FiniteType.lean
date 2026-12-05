/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module.FiniteType
import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-!
# Finite generation of image ideals

The image ideal of a functional on a finite-type quasi-coherent module has finitely generated
ideals on affine opens. This supplies finite-type ideal sheaves from finite-type submodules
of the structure sheaf.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

/-- The image ideal of a functional on a finite-type quasi-coherent module has finitely
generated ideals on affine opens. -/
theorem fg_imageIdealSheaf_ideal {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]
    [M.IsFiniteType] (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.affineOpens) :
    (φ.imageIdealSheaf.ideal U).FG :=
  (φ.imageIdealSheaf.isFiniteType_sheaf_iff.mp (isFiniteType_of_epi φ.toImageIdealSheaf)) U

end AlgebraicGeometry.Scheme.Modules.Hom
